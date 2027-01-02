"""Contextual checks over arbitrary declarations and SSA bindings."""

import unittest
from copy import deepcopy

from ods_to_essence import EssenceKernel, ie_var, tc_eq_const, tc_var, term_atom, term_int


def port(name):
    return dict(name=name, rangeVar="r" + name, elemVar=name)


def declaration(name, *, alias=False, allocate=False):
    effects = [dict(kind="alloc", target=dict(kind="resultSlot", index=0))] if allocate else []
    effect = dict(effects=dict(kind="known", effects=effects), speculatability="always",
                  aliasing=[dict(resultSlot=0, operandSlot=0)] if alias else [])
    return dict(dialect="decl", name=name, operands=[] if allocate else [port("i")],
                results=[port("o")], mechanisms=dict(effect=effect))


def node(key, schema, source, result):
    return dict(id=key, schema=schema, operandVals=[[source]] if source else [], resultVals=[[result]])


def redirect_rule(schema):
    arg = dict(kind="symbol", slotKind="operand", slot=schema["operands"][0]["name"], bind="x")
    op = f"{schema['dialect']}.{schema['name']}"
    return dict(file="symbolic", name="redirect", constraints=[], supplementalPatterns=[], benefitDelta=0,
                sourcePattern=[dict(kind="op", op=op, arity=1, bind="r", args=[arg])],
                resultPatterns=[[dict(kind="directive", op="replaceWithValue", bind="", args=[arg])]])


def graph(name, nodes, inputs, outputs):
    def slots(prefix, values):
        return [dict(slot=port(f"{prefix}{i}"), vals=[v]) for i, v in enumerate(values)]

    return dict(dialect="sym", name=name,
                boundary=dict(operands=slots("a", inputs), results=slots("b", outputs), regionKind="graphRegion"),
                body=dict(id="body", kind="graphRegion", blocks=[dict(id="entry", args=inputs, nodes=nodes)]))


def grouped(name, inputs, outputs, nodes=()):
    g = graph(name, list(nodes), inputs, outputs)
    for key, values in (("operands", inputs), ("results", outputs)):
        slot = dict(name=key, rangeVar=key, variadicity="variadic")
        g["boundary"][key] = [dict(slot=slot, vals=values)]
    return g


def transfer(name, successors=0):
    sc = dict(declaration(name), results=[], successors=[
        dict(name=f"edge{i}", argRange=f"edge{i}") for i in range(successors)])
    if successors:
        sc["operands"] = [dict(name="args", rangeVar="xs", variadicity="variadic")]
    sc["mechanisms"]["placement"] = dict(returnLike=not successors, isTerminator=True)
    return sc


def nested_yield(source, result, value, nodes=()):
    parent = declaration("parent")
    parent["regions"] = [dict(name="r", kind="ssaCFG", entryArgRange="entry", yieldedRange="yield")]
    term = dict(dialect="decl", name="give", operands=[port("i")],
                mechanisms=dict(flow=dict(isRegionBranchTerminator=True), placement=dict(isTerminator=True)))
    give = dict(id="give", schema=term, operandVals=[[value]])
    child = dict(id="sub", kind="ssaCFG", blocks=[dict(id="child", nodes=[*nodes, give])])
    return dict(node("parent", parent, source, result), regions=[child])


def cfg(name, nodes, inputs, outputs):
    g = graph(name, nodes, inputs, outputs)
    g["boundary"]["regionKind"] = g["body"]["kind"] = "ssaCFG"
    return g


def two_exits(left, right):
    fork = dict(id="start", schema=transfer("fork", 2), operandVals=[["%x", "%x"]],
                successors=[dict(blockId=b, args=["%x"]) for b in ("L", "R")])
    body = cfg("choice", [fork], ["%x"], ["%l"])
    body["body"]["blocks"] += [
        dict(id="L", args=["%l"], nodes=[dict(id="left", schema=left, operandVals=[["%l"]])]),
        dict(id="R", args=["%r"], nodes=[dict(id="right", schema=right, operandVals=[["%r"]])])]
    return body


def returned_tuples(left, right):
    fork = dict(id="fork", schema=transfer("fork", 2), operandVals=[[]],
                successors=[dict(blockId=b, args=[]) for b in ("L", "R")])
    body = cfg("choice", [fork], ["%x", "%y"], left)
    ret = dict(transfer("ret"), operands=[dict(name="vs", rangeVar="vs", variadicity="variadic")])
    for label, values in (("L", left), ("R", right)):
        end = dict(id="exit" + label, schema=ret, operandVals=[values])
        body["body"]["blocks"].append(dict(id=label, args=[], nodes=[end]))
    return body


def pinned(v):
    return dict(core=[dict(kind="termSat", var=v, constraint=tc_eq_const(term_int(8)))], opaques=[])


class TestBoundary(unittest.TestCase):
    kernel = EssenceKernel()

    def derive(self, g):
        d = self.kernel.derive(g)
        self.assertTrue(d["wellFormed"], d["wfDiagnostics"])
        self.assertFalse(d["unsat"])
        return d

    def test_alias_escape_under_abstraction(self):
        def host(link):
            return graph("host", [node("new", declaration("A", allocate=True), None, "%v"),
                                  node("use", link, "%v", "%z")], [], ["%z"])

        for alias in (True, False):
            link = declaration("F", alias=alias)
            direct = self.derive(host(link))
            defs = []
            for depth in range(2):
                wrapper = graph(f"W{depth}", [node("p", link, "%x", "%y"), node("q", link, "%y", "%r")],
                                ["%x"], ["%r"])
                defs.append((wrapper, []))
                link = self.derive(wrapper)["schema"]
                outer = host(link)
                wrapped = self.derive(outer)
                self.assertEqual("%v" in wrapped["escapingVals"], alias)
                effects = wrapped["schema"]["mechanisms"]["effect"]
                self.assertEqual(effects, direct["schema"]["mechanisms"]["effect"])
                self.assertEqual(bool(effects["effects"]["effects"]), alias)
                report = self.kernel.inline(outer, defs, None)
                self.assertEqual(report["pathVerdict"], "accept", report.get("error"))

    def test_forwarding_survives_abstraction_rewrite_and_inline(self):
        direct = graph("pass", [], ["%a"], ["%a"])
        sc = self.derive(direct)["schema"]
        twice = graph("twice", [node("p", sc, "%a", "%b"), node("q", sc, "%b", "%c")], ["%a"], ["%c"])
        link = self.derive(twice)["schema"]
        self.assertEqual(link["mechanisms"]["effect"]["forwarding"], [dict(resultSlot=0, operandSlot=0)])
        read = declaration("R")
        read["mechanisms"]["effect"]["effects"]["effects"] = [
            dict(kind="read", resource="pool", target=dict(kind="operandSlot", index=0))]
        for local in (True, False):
            for outputs in (["%y"], ["%y", "%y"], []):
                with self.subTest(local=local, outputs=outputs):
                    nodes = [node("new", declaration("A", allocate=True), None, "%x")] if local else []
                    nodes += [node("use", link, "%x", "%y"), node("read", read, "%y", "%z")]
                    host = graph("host", nodes, [] if local else ["%x"], outputs)
                    effect = self.derive(host)["schema"]["mechanisms"]["effect"]
                    visible = effect["effects"]["effects"]
                    if local and not outputs:
                        self.assertEqual(visible, [])
                    else:
                        target = dict(kind="resultSlot" if local else "operandSlot", index=0)
                        self.assertIn(dict(kind="read", resource="pool", target=target), visible)
                        if local:
                            alloc = target if len(outputs) == 1 else dict(kind="global")
                            self.assertIn(dict(kind="alloc", resource="DefaultResource", target=alloc), visible)
                    rep = self.kernel.greedy_rewrite(host, [redirect_rule(link)], schemas=[link], enable_dce=False)
                    inline = self.kernel.inline(host, [(twice, []), (direct, [])], None)
                    self.assertEqual((rep["stepsApplied"], rep["pathVerdict"], inline["pathVerdict"]), (1, "accept", "accept"))
                    self.assertEqual(inline["host"], rep["host"])
                    self.assertEqual(self.derive(rep["host"])["schema"]["mechanisms"]["effect"], effect)

    def test_may_alias_and_type_equality_do_not_imply_forwarding(self):
        sc = declaration("link", alias=True)
        sc["formula"] = dict(core=[dict(kind="termEq", lhs="i", rhs="o")])
        use = node("u", sc, "%x", "%y")
        source = graph("pass", [], ["%x"], ["%x"])
        target = graph("may", [use], ["%x"], ["%y"])
        effect = self.derive(target)["schema"]["mechanisms"]["effect"]
        self.assertTrue(effect["aliasing"])
        self.assertEqual(effect["forwarding"], [])
        check = self.kernel.check_rewrite(source, target)
        self.assertIn("forwarding", [v["dimension"] for v in check["refinement"]["violations"]])
        host = graph("host", [node("new", declaration("A", allocate=True), None, "%x"), use], [], ["%y"])
        rep = self.kernel.greedy_rewrite(host, [redirect_rule(sc)], schemas=[sc], enable_dce=False)
        self.assertEqual((rep["stepsApplied"], rep["status"]), (0, "blocked"))
        sc["mechanisms"]["effect"].update(forwarding=effect["aliasing"], aliasing=[])
        self.assertEqual(self.kernel.derive(target)["wfVerdict"], "reject")

    def test_duplicate_definitions_reject_before_inlining(self):
        nodes = [node(key, declaration("F"), "%x", "%private") for key in ("first", "second")]
        body = graph("dup", nodes, ["%x"], ["%x"])
        exits = two_exits(transfer("ret"), transfer("ret"))
        right = exits["body"]["blocks"][2]
        right["args"] = right["nodes"][0]["operandVals"][0] = ["%l"]
        for g, value in ((body, "%private"), (exits, "%l")):
            with self.subTest(value=value):
                report = self.kernel.diagnose_wf(g)
                self.assertEqual(report["verdict"], "reject")
                self.assertTrue(any(d["law"] == "L1" and value in d["message"] for d in report["diagnostics"]))
                self.assertEqual(self.kernel.derive(g)["wfVerdict"], "reject")
                self.assertEqual(self.kernel.inline(g, [], None)["pathVerdict"], "reject")

        # Repeated uses of the entry argument, including an export, remain valid.
        nodes[1]["resultVals"] = [["%other"]]
        self.assertEqual(self.derive(body)["wfVerdict"], "accept")
        self.assertEqual(self.kernel.inline(body, [], None)["pathVerdict"], "accept")

    def test_inline_binding_hygiene(self):
        valid = graph("pass", [], ["%x"], ["%x"])
        self.assertTrue(self.derive(valid)["schema"]["mechanisms"]["effect"]["forwarding"])
        # Entry arguments may implement inputs. A body definition may not replace one.
        for args in ([], ["%x"]):
            d = graph("shadow", [node("def", declaration("fresh", allocate=True), None, "%x")],
                      ["%x"], ["%x"])
            d["body"]["blocks"][0]["args"] = args
            sc = self.kernel.derive(d)
            self.assertEqual(sc["wfVerdict"], "reject")
            self.assertFalse(sc["schema"]["mechanisms"]["effect"]["forwarding"])
            self.assertIn("L1", [item["law"] for item in sc["wfDiagnostics"]])
            h = graph("caller", [node("use", sc["schema"], "%a", "%b")], ["%a"], ["%b"])
            h["body"]["blocks"][0]["args"] = []
            self.assertEqual(self.kernel.inline(h, [(d, [])], None)["pathVerdict"], "reject")

        ids = ["%x", "t", "%t", "%_nt", "%y"]
        steps = [node(str(i), declaration("F"), a, b) for i, (a, b) in enumerate(zip(ids, ids[1:]))]
        body = graph("chain", steps, [ids[0]], [ids[-1]])
        schema = self.derive(body)["schema"]
        calls = [node("first", schema, "%a", "%b"), node("second", schema, "%b", "%c")]
        host = graph("caller", calls, ["%a"], ["%c"])
        report = self.kernel.inline(host, [(body, [])], None)
        self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
        nodes = report["host"]["body"]["blocks"][0]["nodes"]
        results = [n["resultVals"][0][0] for n in nodes]
        self.assertEqual(len({"%a", *results}), 9)
        self.assertEqual(results[3::4], ["%b", "%c"])
        self.assertEqual([n["operandVals"][0][0] for n in nodes], ["%a", *results[:-1]])

    def test_inline_exit_requires_the_same_witness(self):
        def checked(v):
            return dict(core=[], opaques=[dict(id="verify", termDeps=[v])])

        def expand(producer, check, *, ordinary=False):
            op = dict(declaration("producer"), formula=producer)
            if ordinary:
                op["valueAccess"] = [dict(head=["builtin", "token"], produces=False, consumes=False)]
            end = dict(id="exit", schema=dict(transfer("ret"), formula=check), operandVals=[["%y"]])
            body = cfg("wrap", [node("n", op, "%x", "%y"), end], ["%x"], ["%y"])
            call = node("call", self.derive(body)["schema"], "%a", "%b")
            return self.kernel.inline(graph("caller", [call], ["%a"], ["%b"]), [(body, [])], None)

        self.assertEqual(expand(pinned("o"), pinned("i"))["pathVerdict"], "accept")
        lost = expand(dict(core=[], opaques=[]), pinned("i"))
        self.assertEqual(lost["pathVerdict"], "reject")
        self.assertNotIn("host", lost)
        # The verifier ID alone cannot equate checks on different SSA values.
        # A matching verifier does not imply that the result can be forwarded.
        missing = expand(checked("o"), checked("i"))
        self.assertEqual(missing["pathVerdict"], "unknown")
        self.assertNotIn("host", missing)
        same = expand(checked("o"), checked("i"), ordinary=True)
        self.assertEqual(same["pathVerdict"], "unknown")
        hooks = self.derive(same["host"])["schema"]["formula"]["opaques"]
        self.assertEqual([h["id"] for h in hooks], ["verify"])
        different = expand(checked("i"), checked("i"), ordinary=True)
        self.assertEqual(different["pathVerdict"], "unknown")
        self.assertIn("verify", different["error"])
        self.assertNotIn("host", different)

    def test_inline_checks_each_removed_and_inserted_transfer(self):
        write = dict(kind="known", effects=[dict(kind="write", resource="pool", target=dict(kind="global"))])
        for where in ("single", "right", "branch"):
            for effects, expected in [(None, "accept"), (write, "reject"), (dict(kind="unknown"), "unknown")]:
                with self.subTest(where=where, effects=effects):
                    ret, branch = transfer("ret"), transfer("goto", 1)
                    changed, keep = deepcopy(ret), declaration("keep")
                    if effects:
                        # The host already has the identical summary, masking a change in either direction.
                        keep["mechanisms"]["effect"]["effects"] = effects
                        target = branch if where == "branch" else changed
                        target["mechanisms"]["effect"]["effects"] = effects
                    if where == "single":
                        end = dict(id="single", schema=changed, operandVals=[["%x"]])
                        body = cfg("pass", [end], ["%x"], ["%x"])
                    else:
                        body = two_exits(ret, changed)
                    call = node("site", self.derive(body)["schema"], "%y", "%b")
                    tail = dict(id="tail", schema=ret, operandVals=[["%b"]])
                    host = cfg("outer", [node("p", keep, "%a", "%y"), call, tail], ["%a"], ["%b"])
                    report = self.kernel.inline(host, [(body, [])], branch)
                    self.assertEqual(report["pathVerdict"], expected, report.get("error"))
                    self.assertEqual("host" in report, effects is None)
                    if effects:
                        self.assertIn("goto" if where == "branch" else where, report["error"])

    def test_exit_constraints_use_retained_cfg_evidence(self):
        ret = transfer("ret")
        right = dict(ret, formula=pinned("i"))
        for source, expected in [("entry", "accept"), ("other exit", "reject"), ("none", "reject")]:
            with self.subTest(source=source):
                left = right if source == "other exit" else ret
                body = two_exits(left, right)
                if source == "entry":
                    producer = dict(declaration("producer"), formula=pinned("o"))
                    entry = body["body"]["blocks"][0]
                    body["boundary"]["operands"][0]["vals"] = entry["args"] = ["%in"]
                    entry["nodes"].insert(0, node("n", producer, "%in", "%x"))
                call = node("site", self.derive(body)["schema"], "%a", "%b")
                tail = dict(id="tail", schema=ret, operandVals=[["%b"]])
                host = cfg("outer", [call, tail], ["%a"], ["%b"])
                report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
                self.assertEqual(report["pathVerdict"], expected, report.get("error"))
                if expected == "accept":
                    blocks = report["host"]["body"]["blocks"]
                    self.assertEqual(blocks[-1]["args"], ["%b"])
                    for b in blocks[-3:-1]:
                        self.assertEqual(b["nodes"][-1]["successors"],
                                         [dict(blockId=blocks[-1]["id"], args=b["args"])])
                else:
                    self.assertNotIn("host", report)
                    self.assertIn("right", report["error"])

    def test_cfg_inline_preserves_unresolved_successor_groups(self):
        ret = transfer("ret")
        body = two_exits(ret, ret)
        fork = body["body"]["blocks"][0]["nodes"][0]
        fork["schema"]["successors"][0]["variadicity"] = "variadic"
        call = node("site", self.derive(body)["schema"], "%a", "%b")
        tail = dict(id="tail", schema=ret, operandVals=[["%b"]])
        host = cfg("outer", [call, tail], ["%a"], ["%b"])
        report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
        self.assertEqual(report["pathVerdict"], "unknown")
        out = report["host"]
        renamed = out["body"]["blocks"][1]["nodes"][0]["id"]
        for g, owner in ((host, "site.start"), (out, renamed)):
            formula = self.derive(g)["schema"]["formula"]
            hook, = formula["opaques"]
            self.assertEqual(hook["id"], "flow.successorGroups")
            self.assertEqual(hook["rangeDeps"], [owner + ".edge0", owner + ".edge1"])
            self.assertFalse(any(c.get("range") in hook["rangeDeps"] for c in formula["core"]))

    def test_returned_types_and_grouped_providers(self):
        for a, b in ((["%x"], ["%y"]), (["%y"], ["%x"])):
            body = returned_tuples(a, b)
            body["boundary"]["inputTypes"] = [("%x", term_int(8)), ("%y", term_int(16))]
            self.assertTrue(self.kernel.derive(body)["unsat"])
        single = cfg("direct", [dict(id="end", schema=transfer("ret"), operandVals=[["%y"]])],
                     ["%x", "%y"], ["%x"])
        single["boundary"]["inputTypes"] = [("%x", term_int(8)), ("%y", term_int(16))]
        self.assertTrue(self.kernel.derive(single)["unsat"])
        for right in ([], ["%x", "%y"]):
            self.assertTrue(self.kernel.derive(returned_tuples(["%x"], right))["unsat"])

        body = returned_tuples(["%x", "%x"], ["%x", "%y"])
        body["boundary"]["results"] = grouped("pair", [], ["%x", "%x"])["boundary"]["results"]
        effect = self.derive(body)["schema"]["mechanisms"]["effect"]
        pairs = [dict(resultSlot=i, operandSlot=j) for i, j in ((0, 0), (1, 0), (1, 1))]
        self.assertEqual(effect["elements"]["aliasing"], pairs)
        self.assertEqual(effect["elements"]["forwarding"], pairs[:1])

    def test_allocation_returned_on_only_one_path(self):
        for index in (0, 1):
            rows = [["%x"], ["%x"]]
            rows[index] = ["%tmp"]
            body = returned_tuples(*rows)
            alloc = node("new", declaration("new", allocate=True), None, "%tmp")
            body["body"]["blocks"][index + 1]["nodes"].insert(0, alloc)
            d = self.derive(body)
            self.assertEqual(set(d["escapingVals"]), {"%tmp", "%x"})
            effect = d["schema"]["mechanisms"]["effect"]
            self.assertEqual(effect["forwarding"], [])
            self.assertEqual(effect["aliasing"], [dict(resultSlot=0, operandSlot=0)])
            self.assertEqual(effect["effects"]["effects"][0]["target"], dict(kind="global"))
            call = dict(id="site", schema=d["schema"], operandVals=[["%a"], ["%b"]], resultVals=[["%z"]])
            tail = dict(id="end", schema=transfer("ret"), operandVals=[["%z"]])
            host = cfg("host", [call, tail], ["%a", "%b"], ["%z"])
            report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
            self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
            self.assertEqual(self.derive(report["host"])["schema"]["mechanisms"]["effect"], effect)

    def test_cfg_splice_keeps_caller_escape_paths(self):
        def forward(key, dst, value):
            return dict(id=key, schema=transfer("goto", 1), operandVals=[[value]],
                        successors=[dict(blockId=dst, args=[value])])

        body = returned_tuples(["%x", "%x"], ["%x", "%y"])
        call = dict(id="use", schema=self.derive(body)["schema"], operandVals=[["%u"], ["%tmp"]],
                    resultVals=[["%r"], ["%s"]])
        new = node("new", declaration("new", allocate=True), None, "%tmp")
        end = dict(id="end", schema=transfer("ret"), operandVals=[["%end"]])
        for result in ("%r", "%s"):
            tail = forward("leave", "finish", result)
            host = cfg("host", [forward("begin", "mid", "%a")], ["%a"], ["%end"])
            host["body"]["blocks"] += [dict(id="mid", args=["%u"], nodes=[new, call, tail]),
                                       dict(id="finish", args=["%end"], nodes=[end])]
            before = self.derive(host)
            report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
            self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
            blocks = report["host"]["body"]["blocks"]
            self.assertEqual(blocks[-2]["nodes"][-1]["successors"], tail["successors"])
            after = self.derive(report["host"])
            self.assertEqual("%tmp" in after["escapingVals"], result == "%s")
            effect = after["schema"]["mechanisms"]["effect"]
            self.assertEqual(len(effect["effects"]["effects"]), int(result == "%s"))
            self.assertEqual(effect, before["schema"]["mechanisms"]["effect"])

    def test_cfg_dominance_at_continuation(self):
        body = returned_tuples(["%x"], ["%y"])
        # Both edges select L. The other return still branches to the continuation.
        body["body"]["blocks"][0]["nodes"][0]["successors"][1]["blockId"] = "L"
        pre = node("pre", declaration("pre"), "%arg", "%p")
        call = dict(id="use", schema=self.derive(body)["schema"], operandVals=[["%p"], ["%p"]], resultVals=[["%r"]])
        post = node("post", declaration("post"), "%r", "%q")
        loop = dict(id="again", schema=transfer("again", 2), operandVals=[["%q", "%q"]],
                    successors=[dict(blockId="mid", args=["%q"]), dict(blockId="out", args=["%q"])])
        start = dict(id="begin", schema=transfer("begin", 1), operandVals=[["%a"]],
                     successors=[dict(blockId="mid", args=["%a"])])
        wrap = nested_yield("%end", "%z", "%q")
        ret = dict(transfer("ret"), operands=[dict(name="vs", rangeVar="vs", variadicity="variadic")])
        vals = ["%p", "%r", "%z"]
        end = dict(id="end", schema=ret, operandVals=[vals])
        host = cfg("host", [start], ["%a"], vals)
        host["body"]["blocks"] += [dict(id="mid", args=["%arg"], nodes=[pre, call, post, loop]),
                                   dict(id="out", args=["%end"], nodes=[wrap, end])]
        self.derive(host)
        report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
        self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
        out = report["host"]
        self.derive(out)
        _, _, _, live, _, join, _ = out["body"]["blocks"]
        self.assertEqual(join["args"], ["%r"])

        # Bypass the continuation. The prefix still dominates, but the result
        # and the moved definition captured in the child are no longer available.
        live["nodes"][-1]["successors"][0]["blockId"] = "out"
        bad = self.kernel.derive(out)
        self.assertFalse(bad["wellFormed"])
        errors = [d for d in bad["wfDiagnostics"] if d["law"] == "L1"]
        self.assertCountEqual([d["nodeId"] for d in errors], ["give", "end"])
        for d in errors:
            self.assertIn("%q" if d["nodeId"] == "give" else "%r", d["message"])

    def test_nested_alias_through_loop_and_shared_inputs(self):
        def jump(key, targets, value):
            return dict(id=key, schema=transfer(key, len(targets)), operandVals=[[value] * len(targets)],
                        successors=[dict(blockId=b, args=[value]) for b in targets])

        # The only path from the first result to x runs through the yield and the child alias.
        link = node("link", declaration("link"), "%p", "%alias")
        wrap = nested_yield("%p", "%q", "%alias", [link])
        ret = dict(transfer("ret"), operands=[dict(name="vs", rangeVar="vs", variadicity="variadic")])
        body = grouped("loop", ["%x", "%y"], ["%v", "%y"], [jump("start", ["loop"], "%x")])
        body["boundary"]["regionKind"] = body["body"]["kind"] = "ssaCFG"
        body["body"]["blocks"] += [
            dict(id="loop", args=["%p"], nodes=[wrap, jump("again", ["loop", "out"], "%q")]),
            dict(id="out", args=["%v"], nodes=[dict(id="finish", schema=ret, operandVals=[["%v", "%y"]])])]
        inputs = ["%a", "%b"]
        for alias in (True, False):
            link["schema"] = declaration("link", alias=alias)
            schema = self.derive(body)["schema"]
            for args in (inputs, ["%a", "%a"]):
                call = dict(id="use", schema=schema, operandVals=[args], resultVals=[["%r", "%s"]])
                for i, result in enumerate(("%r", "%s")):
                    tail = dict(id="end", schema=transfer("end"), operandVals=[[result]])
                    host = grouped("host", inputs, [result], [call, tail])
                    host["boundary"]["regionKind"] = host["body"]["kind"] = "ssaCFG"
                    report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
                    self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
                    sources = [args[i]] if alias or i == 1 else []
                    for g in (host, report["host"]):
                        d = self.derive(g)
                        self.assertEqual(set(d["escapingVals"]) & set(inputs), set(sources))
                        effect = d["schema"]["mechanisms"]["effect"]
                        self.assertEqual(effect["aliasing"], [dict(resultSlot=0, operandSlot=0) for _ in sources])
                        self.assertEqual(effect["elements"]["aliasing"],
                                         [dict(resultSlot=0, operandSlot=inputs.index(v)) for v in sources])

    def test_cfg_boundary_positions_can_come_from_different_exits(self):
        for right, expected in ((["%y", "%y"], "accept"), (["%y", "%x"], "reject")):
            body = returned_tuples(["%x", "%x"], right)
            body["boundary"]["results"] = grouped("pair", [], ["%x", "%y"])["boundary"]["results"]
            call = dict(id="use", schema=self.derive(body)["schema"], operandVals=[["%a"], ["%b"]],
                        resultVals=[["%r", "%s"]])
            tail = dict(id="end", schema=transfer("end"), operandVals=[["%s"]])
            host = cfg("host", [call, tail], ["%a", "%b"], ["%s"])
            report = self.kernel.inline(host, [(body, [])], transfer("goto", 1))
            self.assertEqual(report["pathVerdict"], expected, report.get("error"))
            self.assertEqual("host" in report, expected == "accept")

    def test_join_requires_every_incoming_binding(self):
        body = two_exits(transfer("ret"), transfer("ret"))
        blocks = body["body"]["blocks"]
        for block in blocks[1:]:
            block["nodes"][0].update(schema=transfer("goto", 1),
                                     successors=[dict(blockId="join", args=block["args"])])
        blocks.append(dict(id="join", args=["%z"], nodes=[
            dict(id="end", schema=transfer("ret"), operandVals=[["%z"]])]))
        body["boundary"]["results"][0]["vals"] = ["%z"]
        edge = [dict(resultSlot=0, operandSlot=0)]
        self.assertEqual(self.derive(body)["schema"]["mechanisms"]["effect"]["forwarding"], edge)
        blocks[2]["nodes"][0]["schema"]["formula"] = dict(core=[], opaques=[dict(id="pending", rangeDeps=["xs"])])
        pending = self.derive(body)
        self.assertEqual(pending["wfVerdict"], "unknown")
        self.assertEqual(pending["schema"]["mechanisms"]["effect"]["aliasing"], edge)
        self.assertEqual(pending["schema"]["mechanisms"]["effect"]["forwarding"], [])

    def test_inline_keeps_private_verifier_arguments(self):
        op = declaration("checked")
        op["properties"] = [dict(name="field", termVar="p", required=False, defaultVal=term_int(8))]
        hook = dict(id="check", termDeps=["p", "i", "o"], intDeps=[ie_var("width")], rangeDeps=["ri", "ro"])
        op["formula"] = dict(core=[], opaques=[hook])
        first = node("first", op, "%x", "%t")
        last = node("last", op, "%t", "%y")
        last["propTerms"] = [dict(name="field", term=term_int(16))]
        body = graph("chain", [first, last], ["%x"], ["%y", "%y", "%x"])
        call = dict(id="use", schema=self.derive(body)["schema"], operandVals=[["%a"]],
                    resultVals=[["%b"], ["%c"], ["%d"]])
        host = graph("caller", [call], ["%a"], ["%d", "%c", "%b"])
        report = self.kernel.inline(host, [(body, [])], None)
        self.assertEqual(report["pathVerdict"], "unknown")
        out = report["host"]
        self.assertEqual([r["vals"] for r in out["boundary"]["results"]], [["%a"], ["%b"], ["%b"]])
        for g in (host, out):
            formula = self.derive(g)["schema"]["formula"]
            a, b = formula["opaques"]
            self.assertEqual(a["termDeps"][2], b["termDeps"][1])  # shared private SSA value
            self.assertNotEqual(a["intDeps"], b["intDeps"])
            for pred, width in ((a, 8), (b, 16)):
                prop = pred["termDeps"][0]
                scope = prop.removesuffix(".p")
                self.assertEqual(pred["id"], hook["id"])
                self.assertEqual(pred["intDeps"], [ie_var(scope + ".width")])
                self.assertEqual(pred["rangeDeps"], [scope + ".ri", scope + ".ro"])
                self.assertIn(dict(kind="termSat", var=prop, constraint=tc_eq_const(term_int(width))),
                              formula["core"])

    def test_shared_and_variadic_aliases(self):
        pair = graph("pair", [], ["%x"], ["%x", "%x"])
        shared = self.derive(pair)["schema"]
        for relation in ("aliasing", "forwarding"):
            self.assertEqual(shared["mechanisms"]["effect"][relation],
                             [dict(resultSlot=i, operandSlot=0) for i in range(2)])
        call = dict(id="p", schema=shared, operandVals=[["%a"]], resultVals=[["%b"], ["%c"]])
        host = graph("host", [call], ["%a"], ["%b", "%c"])
        expanded = self.kernel.inline(host, [(pair, [])], None)
        self.assertEqual(expanded["pathVerdict"], "accept")
        self.assertEqual([p["vals"] for p in expanded["host"]["boundary"]["results"]], [["%a"], ["%a"]])
        link = declaration("F", alias=True)
        link["operands"] = [dict(name="xs", rangeVar="xs", variadicity="variadic")]
        use = node("u", link, "%x", "%z")
        use["operandVals"] = [["%x", "%y"]]
        d = self.derive(graph("many", [use], ["%x", "%y"], ["%z"]))
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["aliasing"],
                         [dict(resultSlot=0, operandSlot=i) for i in range(2)])

    def test_grouped_inline_preserves_positions_and_types(self):
        for indices in ([1, 0, 0], [0, 1], []):
            g = grouped("select", ["%x", "%y"], [["%x", "%y"][i] for i in indices])
            schema = self.derive(g)["schema"]
            if not indices:
                legacy = deepcopy(schema)
                del legacy["mechanisms"]["effect"]["elements"]
                self.assertEqual(self.kernel.refine(schema, legacy)["verdict"], "accept")
            inputs, outputs = ["%a", "%b"], ["%u", "%v", "%w"][:len(indices)]
            use = dict(id="step", schema=schema, operandVals=[inputs], resultVals=[outputs])
            host = graph("host", [use], inputs, outputs)
            for concrete in (False, True):
                with self.subTest(indices=indices, concrete=concrete):
                    types = [term_int(8), term_int(16)]
                    if concrete:
                        host["boundary"]["inputTypes"] = list(zip(inputs, types))
                    d = self.derive(host)
                    if concrete:
                        domains = {p["slotName"]: p["domain"] for p in d["portDomains"]}
                        for j, i in enumerate(indices):
                            self.assertEqual(domains[f"b{j}"], tc_eq_const(types[i]))
                    report = self.kernel.inline(host, [(g, [])], None)
                    self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
                    self.assertEqual([r["vals"] for r in report["host"]["boundary"]["results"]],
                                     [[inputs[i]] for i in indices])
                    self.assertEqual(self.derive(report["host"])["schema"]["mechanisms"]["effect"],
                                     d["schema"]["mechanisms"]["effect"])

    def test_composed_group_bindings(self):
        fan = grouped("fan", ["%x", "%y"], ["%y", "%x", "%x"])
        sc = self.derive(fan)["schema"]
        first = dict(id="a", schema=sc, operandVals=[["%a", "%b"]], resultVals=[["%t", "%u", "%v"]])
        second = dict(id="b", schema=sc, operandVals=[["%v", "%t"]], resultVals=[["%r", "%s", "%z"]])
        # Graph regions allow the consumer to precede the producer.
        for order in ([first, second], [second, first]):
            host = graph("caller", order, ["%a", "%b"], ["%z", "%r", "%s", "%t", "%u"])
            facts = self.derive(host)["schema"]["mechanisms"]["algebraic"]
            self.assertEqual(facts["inferableResultSlots"], [0, 1, 2, 3, 4])
            self.assertFalse(facts["sameOperandsAndResultType"])
            report = self.kernel.inline(host, [(fan, [])], None)
            self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
            self.assertEqual([r["vals"] for r in report["host"]["boundary"]["results"]],
                             [["%a"], ["%b"], ["%a"], ["%b"], ["%a"]])
        loop = dict(first, operandVals=[["%a", "%t"]])
        bad = self.kernel.inline(graph("cycle", [loop], ["%a"], ["%t"]), [(fan, [])], None)
        self.assertEqual(bad["pathVerdict"], "reject")
        self.assertIn("cyclic result binding", bad["error"])

    def test_grouped_escape_across_two_abstractions(self):
        g = grouped("select", ["%x", "%y"], ["%y", "%x", "%x"])
        inputs, outputs = ["%a", "%b"], ["%u", "%v", "%w"]
        use = dict(id="step", schema=self.derive(g)["schema"], operandVals=[inputs], resultVals=[outputs])
        wrapper = grouped("wrapper", inputs, outputs, [use])
        outer = dict(use, schema=self.derive(wrapper)["schema"])
        for result in outputs:
            nodes = [node("new", declaration("A", allocate=True), None, "%a"), outer]
            for unknown in (False, True):
                if unknown:
                    nodes.append(dict(id="open", schema=dict(dialect="decl", name="unknown")))
                host = graph("host", nodes, ["%b"], [result])
                d = self.derive(host)
                self.assertEqual("%a" in d["escapingVals"], result != "%u")
                effect = d["schema"]["mechanisms"]["effect"]
                if unknown:
                    self.assertEqual(effect["effects"]["kind"], "unknown")
                else:
                    self.assertEqual(bool(effect["effects"]["effects"]), result != "%u")
                rep = self.kernel.inline(host, [(wrapper, []), (g, [])], None)
                self.assertEqual(rep["pathVerdict"], "accept", rep.get("error"))
                self.assertEqual(self.derive(rep["host"])["schema"]["mechanisms"]["effect"], effect)

    def test_element_evidence_is_conditional(self):
        g = grouped("swap", ["%x", "%y"], ["%y", "%x"])
        g["boundary"]["operands"].insert(0, dict(slot=dict(name="opt", rangeVar="opt", variadicity="optional"), vals=[]))
        schema = self.derive(g)["schema"]
        # Keep the conditional effect declaration, allow other segment lengths.
        schema.pop("formula")
        use = dict(id="step", schema=schema, resultVals=[["%u", "%v"]])
        host = graph("host", [use], ["%a", "%b"], ["%v"])
        for groups, source in (([[], ["%a", "%b"]], "%a"), ([["%a"], ["%b"]], "%b")):
            use["operandVals"] = groups
            d = self.derive(host)
            self.assertEqual(set(d["escapingVals"]), {"%v", source})
            self.assertEqual(bool(d["schema"]["mechanisms"]["effect"]["forwarding"]), source == "%a")

    def test_grouped_refinement_and_invalid_bindings(self):
        schema = self.derive(grouped("swap", ["%x", "%y"], ["%y", "%x"]))["schema"]
        effect = schema["mechanisms"]["effect"]
        coarse = deepcopy(schema)
        del coarse["mechanisms"]["effect"]["elements"]
        self.assertEqual(self.kernel.refine(coarse, schema)["verdict"], "accept")
        self.assertEqual(self.kernel.refine(schema, coarse)["verdict"], "reject")
        changed = deepcopy(schema)
        for relation in ("aliasing", "forwarding"):
            for edge in changed["mechanisms"]["effect"]["elements"][relation]:
                edge["operandSlot"] = edge["resultSlot"]
        self.assertEqual({v["dimension"] for v in self.kernel.refine(schema, changed)["violations"]},
                         {"alias", "forwarding"})
        use = dict(id="step", schema=schema, operandVals=[["%a", "%b"]], resultVals=[["%u", "%v"]])
        host = graph("host", [use], ["%a", "%b"], ["%v"])
        elements = effect["elements"]
        for bad in (dict(operands=[1, 1]), dict(aliasing=[], forwarding=[]),
                    dict(forwarding=elements["forwarding"] * 2), dict(results=[1])):
            effect["elements"] = dict(elements, **bad)
            d = self.kernel.derive(host)
            self.assertEqual(d["wfVerdict"], "reject")
            self.assertEqual(d["schema"]["mechanisms"]["effect"]["effects"]["kind"], "unknown")
            self.assertEqual(self.kernel.refine(coarse, schema)["verdict"], "reject")

    def test_aliases_through_all_cfg_exits(self):
        parent = declaration("P")
        parent["regions"] = [dict(name="r", kind="ssaCFG", entryArgRange="entry", yieldedRange="yield")]
        branch = dict(dialect="decl", name="B", mechanisms=dict(placement=dict(isTerminator=True)),
                      successors=[dict(name=v, argRange=v) for v in ("left", "right")])
        term = dict(dialect="decl", name="T", operands=[port("i")],
                    mechanisms=dict(flow=dict(isRegionBranchTerminator=True), placement=dict(isTerminator=True)))
        fork = dict(id="fork", schema=branch, successors=[dict(blockId="left", args=["%x"]),
                                                         dict(blockId="right", args=["%y"])])
        blocks = [dict(id="start", nodes=[fork])]
        for label in ("left", "right"):
            arg = "%" + label
            end = dict(id="exit_" + label, schema=term, operandVals=[[arg]])
            blocks.append(dict(id=label, args=[arg], nodes=[end]))
        n = node("parent", parent, "%x", "%z")
        n["regions"] = [dict(id="child", blocks=blocks)]
        d = self.derive(graph("host", [n], ["%x", "%y"], ["%z"]))
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["aliasing"],
                         [dict(resultSlot=0, operandSlot=i) for i in range(2)])

    def test_malformed_alias_cannot_justify_purity(self):
        link = declaration("F", alias=True)
        link["mechanisms"]["effect"]["aliasing"][0]["operandSlot"] = 1
        d = self.kernel.derive(graph("broken", [node("u", link, "%x", "%z")], ["%x"], ["%z"]))
        self.assertEqual(d["wfVerdict"], "reject")
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["effects"]["kind"], "unknown")

    def test_effect_targets_rebind_across_instances(self):
        alloc = declaration("A", allocate=True)
        wrapped = self.derive(graph("new", [node("n", alloc, None, "%private")], [], ["%private"]))
        calls = [node(v, wrapped["schema"], None, v) for v in ("%x", "%y")]
        d = self.derive(graph("host", calls, [], ["%y"]))
        self.assertCountEqual(d["localAllocs"], ["%x", "%y"])
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["effects"]["effects"],
                         [dict(kind="alloc", resource="DefaultResource", target=dict(kind="resultSlot", index=0))])

    def test_inferred_facts_are_not_registrations(self):
        g = graph("identity", [], ["%x"], ["%x"])
        g["boundary"]["inputTypes"] = [["%x", term_int(32)]]
        wrapped = self.derive(g)["schema"]
        info = wrapped["mechanisms"]["interfaces"]
        self.assertEqual(info["derivedFacts"], dict(trailingTypesEqual=True, noExternalEffects=True,
                                                    allResultsInferable=True))
        self.assertEqual(set(info["declarationVerdicts"].values()), {"unknown"})

        def roundtrip(sc):
            caller = graph("use", [node("p", sc, "%a", "%b")], ["%a"], ["%b"])
            host = self.kernel.inline(caller, [], None)["host"]
            return host["body"]["blocks"][0]["nodes"][0]["schema"]["mechanisms"]["interfaces"]

        self.assertEqual(roundtrip(wrapped), info)
        native = declaration("declared")
        native["mechanisms"]["interfaces"] = dict(isInferShapedType=True)
        declared = roundtrip(native)
        self.assertIsNone(declared["derivedFacts"])
        self.assertEqual(declared["declarationVerdicts"]["InferShapedTypeOpInterface"], "accept")

        # Reification and shape inference have distinct identities in ODS.
        iface = native["mechanisms"]["interfaces"]
        iface["models"] = [dict(id="mlir::ReifyRankedShapedTypeOpInterface")]
        restored = roundtrip(native)
        self.assertTrue(restored["isInferShapedType"])
        self.assertEqual(restored["declarationVerdicts"]["InferShapedTypeOpInterface"], "unknown")

    def test_interface_context_and_abstraction(self):
        key = dict(dialect="custom", name="F", id="unit::I")
        dep = dict(key, kind="interface", method="infer")
        sc = dict(declaration("G"), dependencies=[dep])
        model = dict(key, source="attached", methods=["infer"])
        fallback = dict(model, source="fallback")
        promised = dict(model, source="promise")
        incomplete = dict(model, methods=[])
        for level in range(3):
            g = graph(f"W{level}", [node("n", sc, "%x", "%y")], ["%x"], ["%y"])
            for entries, expected in [([], "unknown"), ([dict(model, name="H")], "unknown"),
                                      ([dict(model, id="other::I")], "unknown"), ([model], "accept"),
                                      ([fallback], "accept"), ([promised, fallback], "unknown"),
                                      ([promised, model], "accept"), ([fallback, incomplete], "unknown"),
                                      ([incomplete, model], "unknown"), ([model, incomplete], "unknown"),
                                      ([dict(model, source="declared"), incomplete], "accept")]:
                g["boundary"]["environment"] = dict(interfaces=entries)
                d = self.derive(g)
                self.assertEqual(d["wfVerdict"], expected, entries)
                self.assertEqual(d["environmentChecks"], [dict(use=dep, verdict=expected)])
                self.assertEqual(d["schema"]["dependencies"], [dep])
            sc = d["schema"]
            self.assertEqual(sc["mechanisms"]["interfaces"]["models"], [])

    def test_layout_paths_and_environment_verdicts(self):
        entry = dict(typeKey=term_int(32), sizeInBits=32, abiAlignment=4, preferredAlignment=4)
        other = dict(entry, abiAlignment=2)
        dep = dict(kind="layout", expected=entry, scopes=[])
        sc = dict(declaration("L"), dependencies=[dep])
        inner = graph("inner", [node("use", sc, "%x", "%y")], ["%x"], ["%y"])
        parent = dict(dialect="decl", name="P", regions=[dict(name="body", kind="graphRegion",
                      entryArgRange="args", yieldedRange="y")], mechanisms=dict(interfaces=dict(isDataLayout=True)))
        scope = dict(schema=parent, id="scope", regions=[inner["body"]])
        g = graph("wrapper", [scope], [], [])
        ambient = dict(entries=[entry])
        g["boundary"]["environment"] = dict(layouts=[ambient])
        self.assertEqual(self.derive(g)["wfVerdict"], "unknown")
        scope["layoutScope"] = "local"
        wrapper = self.derive(g)["schema"]
        self.assertEqual(wrapper["dependencies"], [dict(dep, scopes=["local"])])
        wrapped = graph("use", [dict(schema=wrapper, id="w")], [], [])
        outer = dict(scope, id="p", layoutScope="outer", regions=[wrapped["body"]])
        nested = self.derive(graph("nested", [outer], [], []))
        self.assertEqual(nested["schema"]["dependencies"], [dict(dep, scopes=["outer", "local"])])
        for entries, expected in [([], "unknown"), ([entry], "accept"), ([other], "reject"),
                                  ([entry, other], "unknown"), ([other, entry], "unknown"),
                                  ([dict(entry, typeKey=term_int(16))], "unknown")]:
            env = dict(layouts=[ambient, dict(scopes=["local"], entries=entries)])
            for host in (g, wrapped):
                host["boundary"]["environment"] = env
                self.assertEqual(self.kernel.derive(host)["wfVerdict"], expected)
            use = dict(layouts=[dict(entries=entries)])
            q = self.kernel.connectable(sc, 0, declaration("R"), 0, environment=use)
            self.assertEqual((q["verdict"], q["connectable"]), (expected, expected != "reject"))
            inner["boundary"]["environment"] = use
            target = dict(legalDialects=["decl"], mode="full", atomic=True)
            r = self.kernel.dialect_convert(inner, target, [], declaration("cast"))
            self.assertEqual((r["contractVerdict"], r["converted"]), (expected, expected != "reject"))

    def test_environment_refinement_and_inlining(self):
        key = dict(dialect="custom", name="F", id="unit::I")
        env = dict(interfaces=[dict(key, source="attached")])
        plain = declaration("A")
        needs = dict(declaration("B"), dependencies=[dict(kind="interface", **key)])

        def fragment(s):
            g = graph("W", [node("n", s, "%x", "%y")], ["%x"], ["%y"])
            g["boundary"]["environment"] = env
            return g

        src, dst = fragment(plain), fragment(needs)
        bad = self.kernel.check_rewrite(src, dst)
        self.assertEqual(bad["verdict"], "reject")
        self.assertEqual([v["dimension"] for v in bad["refinement"]["violations"]], ["environment"])
        self.assertEqual(self.kernel.check_rewrite(dst, src)["verdict"], "accept")
        r = self.kernel.greedy_rewrite(dst, [dict(name="erase", lhs=dst, rhs=src)], enable_dce=False)
        self.assertEqual((r["stepsApplied"], r["pathVerdict"]), (1, "accept"))
        self.assertEqual(self.derive(r["host"])["schema"]["dependencies"], [])
        dst["boundary"].pop("environment")
        wrapped = self.derive(dst)["schema"]
        host = graph("host", [node("call", wrapped, "%a", "%b")], ["%a"], ["%b"])
        for bindings, expected in [({}, "unknown"), (env, "accept")]:
            host["boundary"]["environment"] = bindings
            result = self.kernel.inline(host, [(dst, [])], None)
            self.assertEqual(result["pathVerdict"], expected)
            self.assertEqual(self.derive(result["host"])["schema"]["dependencies"], wrapped["dependencies"])

    def test_delegated_property_uses_declared_variable(self):
        sc = declaration("P")
        sc["properties"] = [dict(name="visible", termVar="internal")]
        n = node("p", sc, "%x", "%z")
        n["propTerms"] = [dict(name="visible", term=term_int(8))]
        g = graph("wrap", [n], ["%x"], ["%z"])
        p = dict(slot=dict(name="outer", termVar="exposed"), binding=dict(nodeId="p", propName="visible"))
        g["boundary"]["properties"] = [p]
        call = node("use", self.derive(g)["schema"], "%a", "%b")
        host = graph("host", [call], ["%a"], ["%b"])
        for w in (8, 16):
            call["propTerms"] = [dict(name="outer", term=term_int(w))]
            self.assertEqual(self.kernel.derive(host)["unsat"], w != 8)
        p["binding"]["propName"] = "absent"
        self.assertEqual(self.kernel.derive(g)["wfVerdict"], "reject")
        del p["binding"]
        self.assertEqual(self.derive(g)["wfVerdict"], "unknown")

    def test_region_projection_and_rebinding(self):
        def slot(name):
            return dict(name=name, kind="graphRegion", entryArgRange=name + "In", yieldedRange=name + "Out")

        def region(name, *args):
            return dict(id=name, kind="graphRegion", blocks=[dict(id="bb" + name, args=list(args), nodes=[])])

        sc = declaration("P")
        sc["regions"] = [slot("a"), slot("b")]
        sc["mechanisms"]["flow"] = dict(
            invocationBounds=[dict(lower=1, upper=2), dict(lower=2, upper=3)],
            regionBranches=[
                dict(src=dict(kind="parent"), dst=dict(kind="regionEntry", regionIdx=1),
                     srcRangeVar="ri", dstRangeVar="bIn"),
                dict(src=dict(kind="regionTerm", regionIdx=1), dst=dict(kind="regionEntry", regionIdx=0),
                     srcRangeVar="bOut", dstRangeVar="aIn")])
        n = node("p", sc, "%x", "%z")
        n["regions"] = [region("first"), region("second", "%arg")]
        g = graph("wrap", [n], ["%x"], ["%z"])
        g["body"]["kind"] = "ssaCFG"
        exported = [dict(slot=slot("alpha"), regionId="second"), dict(slot=slot("beta"), regionId="first")]
        g["boundary"]["regions"] = exported
        d = self.derive(g)
        self.assertEqual(d["wfVerdict"], "accept")
        flow = d["schema"]["mechanisms"]["flow"]
        self.assertEqual(flow["invocationBounds"], sc["mechanisms"]["flow"]["invocationBounds"][::-1])
        edges = {e["srcRangeVar"]: e for e in flow["regionBranches"]}
        self.assertEqual(edges["ra0"]["dstRangeVar"], "alphaIn")
        self.assertEqual(edges["alphaOut"]["src"]["regionIdx"], 0)
        self.assertEqual(edges["alphaOut"]["dst"]["regionIdx"], 1)
        call = node("use", d["schema"], "%a", "%b")
        call["regions"] = [region("u", "%entry"), region("v")]
        host = graph("host", [call], ["%a"], ["%b"])
        self.derive(host)
        call["regions"][0] = region("u")
        self.assertTrue(self.kernel.derive(host)["unsat"])
        exported[0]["regionId"] = "absent"
        self.assertEqual(self.kernel.derive(g)["wfVerdict"], "reject")
        exported[0]["regionId"] = None
        unknown = self.derive(g)
        self.assertEqual(unknown["wfVerdict"], "unknown")
        self.assertTrue(unknown["schema"]["formula"]["opaques"])

    def test_successor_evidence(self):
        edge = dict(blockId="end", args=["%x"], produced=1, operandStart=1, mode="exact")
        branch = dict(id="fork", schema=transfer("go", 1), operandVals=[["%c", "%x"]], successors=[edge])
        body = cfg("edge", [branch], ["%c", "%x"], ["%a"])
        ret = dict(id="ret", schema=transfer("ret"), operandVals=[["%a"]])
        body["body"]["blocks"].append(dict(id="end", args=["%p", "%a"], nodes=[ret]))

        def verdict():
            rep = self.kernel.dialect_convert(body, dict(mode="partial", legalDialects=["decl"]), [],
                                              declaration("cast"), value_types={"%c": term_int(1), "%x": term_int(8)})
            return rep["coConversion"]["successorVerdict"]

        for mode in ("exact", "compatible", "unresolved"):
            edge["mode"] = mode
            d = self.derive(body)
            self.assertEqual(bool(d["interPortEqs"]), mode == "exact")
            if mode == "compatible":
                self.assertEqual(d["schema"]["formula"]["opaques"][0]["termDeps"], ["a1", "b0"])
            aliases = d["schema"]["mechanisms"]["effect"]["aliasing"]
            self.assertEqual({a["operandSlot"] for a in aliases}, {0, 1} if mode == "unresolved" else {1})
            self.assertEqual(verdict(), "accept" if mode == "exact" else "unknown")
        edge.update(mode="exact", operandStart=0)
        with self.assertRaisesRegex(RuntimeError, "does not match the stated operand range"):
            self.kernel.derive(body)
        edge.update(mode="compatible", produced=0, operandStart=1)
        self.assertEqual(self.kernel.derive(body)["wfVerdict"], "reject")
        self.assertEqual(verdict(), "reject")
        edge.update(mode="unresolved", blockId="missing")
        self.assertEqual(self.kernel.derive(body)["wfVerdict"], "reject")
        self.assertEqual(verdict(), "reject")
        edge.update(mode="exact", produced=1, blockId="end")
        ret["operandVals"] = [["%p"]]
        body["boundary"]["results"][0]["vals"] = ["%p"]
        d = self.derive(body)
        self.assertFalse(d["interPortEqs"])
        self.assertEqual({a["operandSlot"] for a in d["schema"]["mechanisms"]["effect"]["aliasing"]}, {0, 1})

    def test_successor_hooks_are_independent(self):
        g = two_exits(transfer("ret"), transfer("ret"))
        fork = g["body"]["blocks"][0]["nodes"][0]
        left, right = fork["successors"]
        left["mode"] = "unresolved"
        right["mode"] = "compatible"
        d = self.derive(g)
        hooks = d["schema"]["formula"]["opaques"]
        self.assertEqual({p["id"]: p["termDeps"] for p in hooks}, {
            "ir.BranchOpInterface.getSuccessorOperands:decl.fork#0/2": ["a0", "a0", "b0"],
            "ir.BranchOpInterface.areTypesCompatible:decl.fork": ["a0", "b0"],
        })
        call = node("site", d["schema"], "%a", "%b")
        tail = dict(id="tail", schema=transfer("ret"), operandVals=[["%b"]])
        host = cfg("outer", [call, tail], ["%a"], ["%b"])
        report = self.kernel.inline(host, [(g, [])], transfer("goto", 1))
        self.assertEqual(report["pathVerdict"], "unknown")
        for graph in (host, report["host"]):
            self.assertEqual(self.derive(graph)["schema"]["formula"]["opaques"], hooks)
        self.assertFalse(d["interPortEqs"])
        self.assertFalse(d["schema"]["mechanisms"]["effect"]["forwarding"])

    def test_successor_conversion_uses_positions(self):
        from ods_to_essence import load_upstream_dialects

        cast = load_upstream_dialects(("builtin",))["builtin.unrealized_conversion_cast"]
        edge = dict(blockId="end", args=["%x"], operandStart=1, mode="exact")
        other = dict(edge, blockId="stay", operandStart=2)
        branch = dict(id="fork", schema=transfer("go", 2), operandVals=[["%x"] * 3], successors=[edge, other])
        body = cfg("edge", [branch], ["%x"], ["%a"])
        ret = dict(id="ret", schema=dict(transfer("ret"), formula=pinned("i")), operandVals=[["%a"]])
        body["body"]["blocks"].append(dict(id="end", args=["%a"], nodes=[ret]))
        tail = dict(id="tail", schema=transfer("tail"), operandVals=[["%b"]])
        body["body"]["blocks"].append(dict(id="stay", args=["%b"], nodes=[tail]))
        rule = dict(sourceDomain=tc_eq_const(term_int(8)))
        target = dict(mode="partial", legalDialects=["decl", "builtin"], typeConversions=[rule])

        def convert(size, changed=None):
            rule["targetDomains"] = [tc_eq_const(term_int(w)) for w in (16, 32)[:size]]
            rep = self.kernel.dialect_convert(body, target, [], cast, max_steps=1, value_types={"%x": term_int(8)})
            self.assertEqual("structural:cfg_block_args" in rep["appliedMorphisms"], changed is not None)
            src, *targets = rep["host"]["body"]["blocks"]
            term = src["nodes"][-1]
            if changed is None:
                self.assertEqual(term["operandVals"], branch["operandVals"])
            else:
                forwarded = term["successors"][changed]["args"]
                self.assertEqual(len(forwarded), size)
                self.assertNotIn("%x", forwarded)
                expected = ["%x"] * 3
                expected[1 + changed:2 + changed] = forwarded
                self.assertEqual(term["operandVals"], [expected])
                self.assertEqual(term["successors"][1]["operandStart"], 1 + len(term["successors"][0]["args"]))
            for i, original in enumerate(("%a", "%b")):
                if i == changed:
                    self.assertEqual(len(targets[i]["args"]), size)
                    self.assertNotIn(original, targets[i]["args"])
                else:
                    self.assertEqual(targets[i]["args"], [original])
            if edge["mode"] != "exact":
                self.assertEqual(rep["coConversion"]["successorVerdict"], "unknown")
                self.assertEqual(rep["contractVerdict"], "unknown")

        convert(2, 0)
        other["operandStart"] = 1
        convert(2)
        other["operandStart"] = 2
        branch["schema"]["mechanisms"]["segment"] = dict(nestedOperandSegments=True)
        convert(1, 0)
        convert(2)
        # With known disjoint ranges, the second edge can still be converted.
        edge["mode"] = "compatible"
        convert(1, 1)
        edge["mode"] = "unresolved"
        convert(1)
        edge["mode"] = "exact"
        del edge["operandStart"]
        convert(1)

    def test_successor_range_is_bound_at_each_use(self):
        sc = dict(dialect="decl", name="B", successors=[dict(name="out", argRange="edge")],
                  mechanisms=dict(placement=dict(isTerminator=True)))
        branch = dict(id="jump", schema=sc, successors=[dict(blockId="exit", args=["%x"])])
        g = graph("wrap", [branch], ["%x"], [])
        end = dict(dialect="decl", name="end", mechanisms=dict(placement=dict(isTerminator=True)))
        g["body"]["kind"] = g["boundary"]["regionKind"] = "ssaCFG"
        g["body"]["blocks"].append(dict(id="exit", args=["%y"], nodes=[dict(id="e", schema=end)]))
        out = dict(name="next", argRange="outer", binding=dict(nodeId="jump", successorName="out"))
        g["boundary"]["successors"] = [out]
        wrapped = self.derive(g)["schema"]
        call = dict(id="use", schema=wrapped, operandVals=[["%a"]], successors=[dict(blockId="end", args=["%a"])])
        host = graph("host", [call], ["%a"], [])
        self.assertTrue(wrapped["mechanisms"]["placement"]["isTerminator"])
        host["body"]["kind"] = host["boundary"]["regionKind"] = "ssaCFG"
        host["body"]["blocks"].append(dict(id="end", args=["%b"], nodes=[dict(id="end", schema=end)]))
        self.derive(host)
        call["successors"][0]["args"] = []
        host["body"]["blocks"][1]["args"] = []
        self.assertTrue(self.kernel.derive(host)["unsat"])
        out["binding"]["nodeId"] = "absent"
        self.assertEqual(self.kernel.derive(g)["wfVerdict"], "reject")
        del out["binding"]
        self.assertEqual(self.derive(g)["wfVerdict"], "unknown")

    def test_matching_requires_the_declared_contract(self):
        def fragment(name, width):
            sc = declaration(name)
            sc["formula"] = dict(core=[dict(kind="termSat", var="o", constraint=tc_eq_const(term_int(width)))],
                                 opaques=[])
            return graph("g", [node("n", sc, "%x", "%y")], ["%x"], ["%y"])

        lhs, rhs = fragment("A", 8), fragment("B", 8)
        self.assertEqual(self.kernel.check_rewrite(lhs, rhs)["verdict"], "accept")
        for width in (8, 16):
            host = fragment("A", width)
            single = self.kernel.apply_rewrite(host, lhs, rhs, block_idx=0, start_idx=0, end_idx=1,
                                               operand_vals=["%x"], result_vals=["%y"])
            greedy = self.kernel.greedy_rewrite(host, [dict(name="replace", lhs=lhs, rhs=rhs)], enable_dce=False)
            self.assertEqual(single["applied"], width == 8)
            self.assertEqual(greedy["stepsApplied"], int(width == 8))

    def test_host_contract_after_property_substitution(self):
        def fragment(name, width=None):
            sc = declaration(name)
            sc["properties"] = [dict(name="field", termVar="p", required=False, defaultVal=term_int(8))]
            sc["formula"] = dict(core=[dict(kind="termEq", lhs="p", rhs="o")], opaques=[])
            n = node("n", sc, "%x", "%y")
            if width is not None:
                n["propTerms"] = [dict(name="field", term=term_int(width))]
            return graph("g", [n], ["%x"], ["%y"])

        lhs, rhs, host = fragment("A"), fragment("B"), fragment("A", 16)
        self.assertEqual(self.kernel.check_rewrite(lhs, rhs)["verdict"], "accept")
        self.assertEqual(self.kernel.check_rewrite(host, rhs)["verdict"], "reject")
        single = self.kernel.apply_rewrite(host, lhs, rhs, block_idx=0, start_idx=0, end_idx=1,
                                           operand_vals=["%x"], result_vals=["%y"])
        self.assertFalse(single["applied"])
        self.assertIn("host boundary", single["error"])
        bad = dict(name="reset", lhs=lhs, rhs=rhs)
        copy = dict(kind="copy", srcNodeIdx=0, srcProp="field", dstNodeIdx=0, dstProp="field")
        good = dict(name="retain", lhs=lhs, rhs=rhs, propTransforms=[copy])
        blocked = self.kernel.greedy_rewrite(host, [bad], enable_dce=False)
        self.assertEqual((blocked["stepsApplied"], blocked["status"]), (0, "blocked"))
        report = self.kernel.greedy_rewrite(host, [bad, good], enable_dce=False)
        self.assertEqual((report["appliedRules"], report["pathVerdict"]), (["retain"], "accept"))

    def test_symbol_requirement_includes_operation_and_signature(self):
        def fragment(name, expected="T", width=8):
            sc = declaration(name)
            use = dict(propVar="callee", symName=["same"], expectedOp=expected, expectedSig=tc_eq_const(term_int(width)))
            sc["mechanisms"]["symbol"] = dict(symbolUses=[use])
            return graph("g", [node("n", sc, "%x", "%y")], ["%x"], ["%y"])

        src = fragment("A")
        self.assertEqual(self.kernel.check_rewrite(src, fragment("B"))["verdict"], "accept")
        for dst in (fragment("B", "U"), fragment("B", width=16)):
            r = self.kernel.check_rewrite(src, dst)
            self.assertEqual(r["verdict"], "reject")
            self.assertIn("symbol", [v["dimension"] for v in r["refinement"]["violations"]])

    def test_signatures_follow_symbols_across_rewrites(self):
        def fragment(*bindings):
            sc = declaration("F")
            uses = [dict(propVar="callee", symName=[s], sigVar=s) for s, _ in bindings]
            sc["mechanisms"]["symbol"] = dict(symbolUses=uses)
            sc["formula"] = dict(core=[dict(kind="termSat", var=s, constraint=tc_eq_const(term_int(w)))
                                       for s, w in bindings], opaques=[])
            return graph("g", [node("n", sc, "%x", "%y")], ["%x"], ["%y"])

        a, b = ("a", 8), ("b", 16)
        src = fragment(a, b)
        for bindings in [(b, a), (b,), (a, a, b), ()]:
            dst = fragment(*bindings)
            self.assertEqual(self.kernel.check_rewrite(src, dst)["verdict"], "accept", bindings)
            r = self.kernel.apply_rewrite(src, src, dst, block_idx=0, start_idx=0, end_idx=1,
                                          operand_vals=["%x"], result_vals=["%y"])
            self.assertEqual((r["applied"], r["pathVerdict"]), (True, "accept"), bindings)
        for dst in [fragment(("b", 8), ("a", 16)), fragment(("b", 8)), fragment(a, ("c", 16))]:
            self.assertEqual(self.kernel.check_rewrite(src, dst)["verdict"], "reject")

    def test_dce_retains_symbol_definitions(self):
        sc = declaration("Def")
        sc["mechanisms"]["symbol"] = dict(symbolDef="pub")
        host = graph("module", [node("export", sc, "%x", "%v"),
                                node("dead", declaration("F"), "%x", "%w")], ["%x"], [])
        host["boundary"]["isSymbolTable"] = True
        r = self.kernel.greedy_rewrite(host, [], enable_dce=True)
        self.assertEqual([n["id"] for n in r["host"]["body"]["blocks"][0]["nodes"]], ["export"])
        self.assertEqual(r["appliedRules"], ["dce"])

    def test_dce_releases_only_unused_signature(self):
        def use(name):
            sc = declaration(name)
            sc["mechanisms"]["symbol"] = dict(symbolUses=[dict(propVar="callee", symName=[name], sigVar="s")])
            return node(name, sc, "%x", "%" + name)

        host = graph("g", [use("dead"), use("live")], ["%x"], ["%live"])
        r = self.kernel.greedy_rewrite(host, [], enable_dce=True)
        self.assertEqual((r["appliedRules"], r["pathVerdict"]), (["dce"], "accept"))
        uses = self.derive(r["host"])["schema"]["mechanisms"]["symbol"]["symbolUses"]
        self.assertEqual([u["symName"] for u in uses], [["live"]])

    def test_nearest_symbol_table_survives_abstraction(self):
        def definition(key, width):
            sc = dict(dialect="decl", name="Def", mechanisms=dict(symbol=dict(symbolDef="pub")))
            return dict(id=key, schema=sc, operandVals=[], resultVals=[], propTerms=[
                dict(name="sym_name", term=term_atom("str", value="item")),
                dict(name="function_type", term=term_int(width))])

        def container(key, children, table=True):
            slot = dict(name="body", kind="graphRegion", entryArgRange="args", yieldedRange="y")
            sc = dict(dialect="decl", name="Container", regions=[slot], mechanisms=dict(symbol=dict(isSymbolTable=table)))
            return dict(id=key, schema=sc, operandVals=[], resultVals=[], regions=[graph(key, children, [], [])["body"]])

        def module(*nodes):
            g = graph("mod", list(nodes), [], [])
            g["boundary"]["isSymbolTable"] = True
            return g

        ref = dict(propVar="ref", symName=["item"], expectedOp="decl.Def", expectedSig=tc_eq_const(term_int(16)))
        sc = dict(dialect="decl", name="Use", mechanisms=dict(symbol=dict(symbolUses=[ref])))
        use = dict(id="use", schema=sc, operandVals=[], resultVals=[])
        a, b = definition("a", 8), definition("b", 16)
        self.derive(module(container("p", [a]), container("q", [b, use])))
        self.derive(module(a, container("inner", [b, use])))
        self.assertTrue(self.kernel.derive(module(a, container("inner", [use], table=False)))["unsat"])
        self.assertTrue(self.kernel.derive(module(b, container("inner", [a, use])))["unsat"])
        inner = self.derive(module(use))["schema"]
        wrapped = dict(id="wrapped", schema=inner, operandVals=[], resultVals=[])
        for child in (container("inner", [use]), wrapped):
            d = self.derive(module(a, child))
            self.assertEqual(d["wfVerdict"], "unknown")
            pending, = d["schema"]["mechanisms"]["symbol"]["symbolUses"]
            self.assertEqual(pending["symName"], ["item"])
            self.assertTrue(pending["scope"])
            report = self.kernel.formation(d["schema"])
            self.assertEqual(report["verdict"], "unknown")
            self.assertEqual(report["scopedUses"], [pending])
        ref["expectedOp"] = "decl.Other"
        self.assertEqual(self.kernel.derive(module(b, use))["wfVerdict"], "reject")

    def test_signature_constraint_survives_repeated_abstraction(self):
        ref = dict(propVar="ref", symName=["item"], expectedSig=tc_var("width"))
        pin = dict(kind="termSat", var="width", constraint=tc_eq_const(term_int(8)))
        sc = dict(dialect="decl", name="Use", mechanisms=dict(symbol=dict(symbolUses=[ref])),
                  formula=dict(core=[pin], opaques=[]))
        for i in range(3):
            use = dict(id=f"use{i}", schema=sc, operandVals=[], resultVals=[])
            for width in (8, 16):
                target = dict(dialect="decl", name="Def", mechanisms=dict(symbol=dict(symbolDef="pub")))
                item = dict(id="provider", schema=target, operandVals=[], resultVals=[],
                            propTerms=[dict(name="sym_name", term=term_atom("str", value="item")),
                                       dict(name="function_type", term=term_int(width))])
                host = graph("host", [item, use], [], [])
                host["boundary"]["isSymbolTable"] = True
                self.assertEqual(self.kernel.derive(host)["unsat"], width != 8, (i, width))
            sc = self.derive(graph("wrapped", [use], [], []))["schema"]

    def test_symbol_path_components_are_distinct(self):
        uses = [dict(propVar="ref", symName=p, sigVar=s) for p, s in [(["a::b"], "x"), (["a", "b"], "y")]]
        sc = declaration("Use")
        sc["mechanisms"]["symbol"] = dict(symbolUses=uses)
        sc["formula"] = dict(core=[dict(kind="termSat", var=s, constraint=tc_eq_const(term_int(w)))
                                   for s, w in [("x", 8), ("y", 16)]], opaques=[])
        d = self.derive(graph("g", [node("n", sc, "%x", "%y")], ["%x"], ["%y"]))
        a, b = d["schema"]["mechanisms"]["symbol"]["symbolUses"]
        self.assertNotEqual(a["sigVar"], b["sigVar"])

    def test_greedy_splice_reserves_host_names(self):
        a, b = declaration("A"), declaration("B")
        lhs = graph("l", [node("a", a, "%x", "%y")], ["%x"], ["%y"])
        rhs = graph("r", [node("b", b, "%x", "%t"), node("c", b, "%t", "%y")], ["%x"], ["%y"])
        host = graph("host", [node("g0_expand_b", b, "%u", "%g0_expand_t"),
                              node("n", a, "%u", "%v")], ["%u"], ["%g0_expand_t", "%v"])
        rules = [dict(name="expand", lhs=lhs, rhs=rhs)]
        r = self.kernel.greedy_rewrite(host, rules, enable_dce=False)
        self.assertEqual((r["appliedRules"], r["pathVerdict"]), (["expand"], "accept"))
        nodes = r["host"]["body"]["blocks"][0]["nodes"]
        self.assertEqual(len({n["id"] for n in nodes}), 3)
        self.assertEqual(len({n["resultVals"][0][0] for n in nodes}), 3)

    def test_rewrite_cannot_expose_host_allocation(self):
        def fragment(sc):
            return graph("rule", [node("p", sc, "%x", "%y")], ["%x"], ["%y"])

        current, forwarding = declaration("L"), declaration("R", alias=True)
        lhs, rhs = fragment(current), fragment(forwarding)
        host = graph("host", [node("new", declaration("A", allocate=True), None, "%v"),
                              node("use", current, "%v", "%z")], [], ["%z"])
        check = self.kernel.check_rewrite(lhs, rhs)
        self.assertEqual(check["verdict"], "reject")
        self.assertEqual([v["dimension"] for v in check["refinement"]["violations"]], ["alias"])
        self.assertTrue(self.kernel.check_rewrite(rhs, lhs)["valid"])

        # Same identity, but the matched host does not have the pattern's alias.
        assumed = fragment(declaration("L", alias=True))
        self.assertTrue(self.kernel.check_rewrite(assumed, rhs)["valid"])
        result = self.kernel.apply_rewrite(host, assumed, rhs, block_idx=0, start_idx=1, end_idx=2,
                                           operand_vals=["%v"], result_vals=["%z"])
        self.assertFalse(result["applied"])
        self.assertIn("escape", result["error"])
        bad = dict(name="unsafe", lhs=assumed, rhs=rhs)
        blocked = self.kernel.greedy_rewrite(host, [bad], enable_dce=False)
        self.assertEqual((blocked["status"], blocked["stepsApplied"]), ("blocked", 0))
        safe = dict(name="safe", lhs=assumed, rhs=fragment(declaration("S")))
        result = self.kernel.greedy_rewrite(host, [bad, safe], enable_dce=False)
        self.assertEqual(result["appliedRules"], ["safe"])
        self.assertNotIn("%v", self.derive(result["host"])["escapingVals"])

    def test_concrete_redirect_checks_the_enclosing_allocation(self):
        sc = declaration("L")
        rule = redirect_rule(sc)
        for case in ("input", "alloc", "alloc_and_unknown", "unknown"):
            producer = declaration("A", allocate=True)
            opaque = declaration("U", allocate=True)
            opaque["mechanisms"]["effect"]["effects"] = dict(kind="unknown")
            nodes = []
            if case.startswith("alloc"):
                nodes.append(node("new", producer, None, "%x"))
            if case.endswith("unknown"):
                nodes.append(node("other", opaque, None, "%w" if nodes else "%x"))
            host = graph("host", nodes + [node("use", sc, "%x", "%y")], [] if nodes else ["%x"], ["%y"])
            if case == "alloc_and_unknown":
                summary = self.derive(host)
                self.assertEqual(summary["localAllocs"], ["%x"])
                self.assertEqual(summary["schema"]["mechanisms"]["effect"]["effects"]["kind"], "unknown")
            report = self.kernel.greedy_rewrite(host, [rule], schemas=[sc], enable_dce=False,
                                                value_types={v: term_int(8) for v in ("%x", "%y")})
            self.assertEqual(report["drr"][0]["mode"], "per_match")
            if case == "input":
                self.assertEqual((report["stepsApplied"], report["pathVerdict"]), (1, "unknown"))
            else:
                self.assertEqual((report["stepsApplied"], report["status"]), (0, "blocked"), case)

    def test_private_results_preserve_joint_obligations(self):
        def fragment(name, private=False, relation=None):
            sc = dict(declaration(name), operands=[port("i"), port("j")],
                      results=[port("o")] if private else [])
            if relation:
                x, y = ("i", "j") if relation == "termEq" else ("ri", "rj")
                sc["formula"] = dict(core=[dict(kind=relation, lhs=x, rhs=y)], opaques=[])
            n = dict(id="n", schema=sc, operandVals=[["%x"], ["%y"]],
                     resultVals=[["%r"]] if private else [])
            return graph("pair", [n], ["%x", "%y"], ["%r"] if private else [])

        src = fragment("source")
        boundary = dict(operandArities=[1, 1], resultArities=[], createdResults=[0])
        target = dict(mode="full", legalDialects=["decl"], illegalOps=["decl.source"])

        def apply(lhs, rhs, widths):
            types = {v: term_int(w) for v, w in zip(("%x", "%y"), widths)}
            rule = dict(name="grow", lhs=lhs, rhs=rhs, boundary=boundary)
            return self.kernel.dialect_convert(src, target, [rule], declaration("cast"), value_types=types)

        for relation in ("termEq", "rangeEq"):
            for private in (False, True):
                rhs = fragment("target", private, relation)
                report = self.kernel.check_morphism(src, rhs, [1, 1], [], created_results=[0] if private else [])
                self.assertEqual(report["constraintVerdict"], "unknown")
                self.assertFalse(report["valid"])
            self.assertTrue(report["canSpecialize"])
            for widths in ((), (8,), (8, 16)):
                self.assertEqual(apply(src, rhs, widths)["status"], "blocked")
            concrete = apply(src, rhs, (8, 8))
            self.assertTrue(concrete["converted"])
            self.assertEqual(concrete["pathVerdict"], "unknown")

        pinned = deepcopy(src)
        pinned["boundary"]["inputTypes"] = [["%x", term_int(8)]]
        free = fragment("target", True)
        self.assertTrue(apply(src, free, ())["converted"])
        self.assertTrue(apply(pinned, free, (8, 16))["converted"])
        self.assertFalse(apply(pinned, free, (16, 16))["converted"])

    def test_creation_without_a_source_port(self):
        start = dict(id="from", schema=dict(declaration("empty"), operands=[], results=[]))
        lhs = graph("from", [start], [], [])
        producer = dict(id="to", schema=dict(declaration("new"), operands=[], formula=pinned("o")),
                        resultVals=[["%r"]])
        rhs = graph("to", [producer], [], ["%r"])
        rule = dict(name="grow", lhs=lhs, rhs=rhs, boundary=dict(createdResults=[0]))
        target = dict(mode="full", legalDialects=["decl"], illegalOps=["decl.empty"])
        report = self.kernel.check_morphism(lhs, rhs, created_results=[0])
        self.assertEqual((report["verdict"], report["isIdentity"]), ("accept", False))
        for indices in ([], [1], [0, 0]):
            self.assertFalse(self.kernel.check_morphism(lhs, rhs, created_results=indices)["valid"])

        # A new result is private, even if the caller already uses the preferred ID.
        used = "%c0_grow_tc_0"
        host = graph("host", [node("prior", declaration("prior"), "%x", used), start], ["%x"], [used])
        rep = self.kernel.dialect_convert(host, target, [rule], declaration("cast"))
        self.assertEqual((rep["status"], rep["pathVerdict"], rep["contractVerdict"]),
                         ("converged", "accept", "accept"))
        self.assertTrue(rep["castFree"])
        old, new = rep["host"]["body"]["blocks"][0]["nodes"]
        self.assertEqual(old["resultVals"], [[used]])
        self.assertNotEqual(new["resultVals"], old["resultVals"])
        self.assertEqual(rep["host"]["boundary"]["results"][0]["vals"], [used])

    def test_creation_inside_a_converter_group(self):
        from ods_to_essence import load_upstream_dialects

        def tc(width):
            return tc_eq_const(term_int(width))

        cast = load_upstream_dialects(("builtin",))["builtin.unrealized_conversion_cast"]
        src = dict(declaration("src"), formula=pinned("i"))
        lhs = graph("from", [node("x", src, "%x", "%y")], ["%x"], ["%y"])
        terms = [dict(kind="termSat", var=v, constraint=tc(w)) for v, w in zip("abc", (16, 8, 32))]
        dst = dict(declaration("dst"), operands=[port(v) for v in "abc"], formula=dict(core=terms, opaques=[]))
        use = dict(id="use", schema=dst, operandVals=[["%a"], ["%b"], ["%c"]], resultVals=[["%r"]])
        # A private result may have the same spelling as the preferred cast temporary.
        aux = node("aux", declaration("aux"), "%b", "%sc_1")
        rhs = graph("to", [aux, use], ["%a", "%b", "%c"], ["%r"])
        tc_spec = dict(rules=[dict(sourceDomain=tc(8), targetDomains=[tc(16), tc(32)])])
        rule = dict(name="expand", lhs=lhs, rhs=rhs, boundary=dict(createdOperands=[1]), typeConverter=tc_spec)
        target = dict(mode="partial", legalDialects=["decl"], illegalOps=["decl.src"])
        rep = self.kernel.dialect_convert(lhs, target, [rule], cast)
        self.assertEqual(rep["appliedMorphisms"], ["expand"])
        split, create, aux, use = rep["host"]["body"]["blocks"][0]["nodes"]
        self.assertEqual(aux["operandVals"], create["resultVals"])
        self.assertNotEqual(aux["resultVals"], create["resultVals"])
        lo, hi = split["resultVals"][0]
        self.assertEqual(split["operandVals"], [["%x"]])
        self.assertEqual(create["operandVals"], [[]])
        self.assertEqual(use["operandVals"], [[lo], create["resultVals"][0], [hi]])
        self.assertEqual(use["resultVals"], [["%y"]])
        self.assertEqual(rep["pathVerdict"], "unknown")
        self.assertFalse(self.kernel.check_morphism(lhs, rhs, [1], [1], created_operands=[1, 1])["valid"])
        mismatch = self.kernel.check_morphism(lhs, rhs, type_converter=tc_spec, created_operands=[1],
                                              target_op_domains=[tc(16), tc(64), tc(32)])
        self.assertEqual(mismatch["verdict"], "reject")
        terms[2]["constraint"] = tc(8)
        for arities in ((), ([2], [1])):
            bad = self.kernel.check_morphism(lhs, rhs, *arities, type_converter=tc_spec, created_operands=[1])
            self.assertEqual(bad["verdict"], "reject")
            self.assertIn("target_domains", {v["dimension"] for v in bad["violations"]})

    def test_signature_cannot_silently_skip_a_split(self):
        from ods_to_essence import load_upstream_dialects

        old = "%sig_arg_0_0"
        end = dict(id="return", schema=transfer("return"), operandVals=[[old]])
        host = cfg("host", [end], [old], [old])
        host["boundary"]["inputTypes"] = [[old, term_int(8)]]
        rule = dict(sourceDomain=tc_eq_const(term_int(8)),
                    targetDomains=[tc_eq_const(term_int(i)) for i in (16, 32)])
        target = dict(convertSignature=True, typeConversions=[rule], atomic=True)
        cast = load_upstream_dialects(("builtin",))["builtin.unrealized_conversion_cast"]

        # A fixed-arity return cannot receive two values.
        bad = self.kernel.dialect_convert(host, target, [], cast)
        self.assertEqual(bad["signatureVerdict"], "reject")
        self.assertFalse(bad["converted"])
        self.assertTrue(bad["rolledBack"])

        end["schema"]["operands"] = [dict(name="vs", rangeVar="vs", variadicity="variadic")]
        good = self.kernel.dialect_convert(host, target, [], cast)
        self.assertTrue(good["converted"])
        self.assertEqual(good["signatureVerdict"], "accept")
        args = good["host"]["body"]["blocks"][0]["args"]
        self.assertNotIn(old, args)
        self.assertEqual(len(args), 2)
        self.assertEqual([e["finalVal"] for e in good["convertedValues"]], args * 2)

    def test_conversion_contract(self):
        cast = declaration("cast")

        def convert(g, atomic):
            return self.kernel.dialect_convert(g, dict(legalDialects=["decl"], mode="full", atomic=atomic),
                                               [], cast)

        plain = graph("plain", [], ["%x"], ["%x"])
        self.assertEqual(convert(plain, True)["contractVerdict"], "accept")
        parent = declaration("P")
        parent["regions"] = [dict(name="r", kind="ssaCFG", entryArgRange="entry", yieldedRange="yield")]
        parent["mechanisms"]["interfaces"] = dict(isLoopLike=True)
        term = dict(dialect="decl", name="T", operands=[port("i")],
                    mechanisms=dict(flow=dict(isRegionBranchTerminator=True), placement=dict(isTerminator=True)))
        end = dict(id="exit", schema=term, operandVals=[["%p"]])
        n = node("parent", parent, "%x", "%y")
        n["regions"] = [dict(id="child", blocks=[dict(id="b", args=["%p"], nodes=[end])])]
        g = graph("host", [n], ["%x"], ["%y"])
        self.derive(g)
        good = convert(g, True)
        self.assertTrue(good["converted"])
        self.assertEqual(good["coConversion"]["regionVerdict"], "unknown")
        self.assertEqual(good["contractVerdict"], "unknown")

        # A static target still needs the actual domains of forwarded values.
        def pinned(var, width):
            return dict(core=[dict(kind="termSat", var=var, constraint=tc_eq_const(term_int(width)))], opaques=[])

        parent["formula"] = pinned("o", 8)
        term["formula"] = pinned("i", 8)
        self.assertEqual(convert(g, True)["contractVerdict"], "accept")
        term["formula"] = pinned("i", 16)
        self.derive(g)
        mismatch = convert(g, True)
        self.assertEqual(mismatch["coConversion"]["regionVerdict"], "reject")
        self.assertFalse(mismatch["converted"])
        del term["formula"]

        # Isolate a rejected correspondence from a contradiction in the formula.
        term["operands"], end["operandVals"] = [], []
        self.derive(g)
        for atomic in (False, True):
            bad = convert(g, atomic)
            self.assertEqual(bad["coConversion"]["regionVerdict"], "reject")
            self.assertEqual(bad["contractVerdict"], "reject")
            self.assertEqual(bad["status"], "blocked")
            self.assertFalse(bad["converted"])
            self.assertEqual(bad["rolledBack"], atomic)

        parent["mechanisms"].pop("interfaces")
        parent["formula"] = dict(core=[dict(kind="termSat", var="o", constraint=tc_eq_const(term_int(w)))
                                       for w in (8, 16)], opaques=[])
        bad = convert(g, True)
        self.assertEqual(bad["coConversion"]["verdict"], "accept")
        self.assertEqual(bad["constraintVerdict"], "reject")
        self.assertEqual(bad["contractVerdict"], "reject")
        self.assertFalse(bad["converted"])
        self.assertTrue(bad["rolledBack"])
