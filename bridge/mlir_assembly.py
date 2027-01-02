"""Serialize typed terms, retained owners and nested regions as MLIR assembly."""

from __future__ import annotations
from typing import Any, Dict, List, Optional

from essence_kernel import EssenceKernel
from term_json import term_index


def term_to_mlir_type_str(term: Dict[str, Any]) -> str:
    """Render an Essence `Term` representing a builtin MLIR Type back to MLIR assembly."""
    if term.get("kind") != "ctor":
        raise ValueError("expected a concrete MLIR type constructor")
    d, n, ps = term.get("dialect", ""), term.get("name", ""), term.get("params", [])
    if d == "builtin":
        if n == "token" and not ps:
            return "token"
        if n == "index":
            return "index"
        if n == "none":
            return "none"
        if n == "int" and len(ps) == 2:
            w = ps[0]["atom"]["value"]
            sign = ps[1]["atom"]["value"]
            pfx = {"signless": "i", "signed": "si", "unsigned": "ui"}.get(sign, "i")
            return f"{pfx}{w}"
        if n == "float" and len(ps) == 2:
            return str(ps[0]["atom"]["value"])
        if n == "complex" and len(ps) == 1:
            return f"complex<{term_to_mlir_type_str(ps[0])}>"
        if n in ("tensor", "memref") and len(ps) >= 2:
            shp, elem = ps[0], term_to_mlir_type_str(ps[1])
            if shp.get("name") == "unranked":
                extra = ""
                if n == "memref" and len(ps) >= 4:
                    sp = ps[3]
                    if not (sp.get("kind") == "atom" and sp["atom"].get("kind") == "int" and sp["atom"].get("value") == 0):
                        extra = f", {_fmt_term_attr(sp)}"
                return f"{n}<*x{elem}{extra}>"
            dims = []
            for de in shp.get("params", [{}])[0].get("elems", []):
                a = de.get("atom", {})
                dims.append("?" if a.get("kind") == "dynDim" else str(a.get("value", "?")))
            dim_str = "x".join(dims) + ("x" if dims else "")
            extras: List[str] = []
            if n == "memref" and len(ps) >= 3:
                lay = ps[2]
                is_default_lay = (
                    (lay.get("kind") == "atom" and lay["atom"].get("kind") == "unit")
                    or (
                        lay.get("kind") == "affine"
                        and lay.get("map", {}).get("numSyms", 0) == 0
                        and lay.get("map", {}).get("results")
                        == [{"kind": "var", "var": f"d{i}"} for i in range(lay.get("map", {}).get("numDims", 0))]
                    )
                )
                if not is_default_lay:
                    extras.append(_fmt_term_attr(lay))
                if len(ps) >= 4:
                    sp = ps[3]
                    if not (sp.get("kind") == "atom" and sp["atom"].get("kind") == "int" and sp["atom"].get("value") == 0):
                        extras.append(_fmt_term_attr(sp))
            elif n == "tensor" and len(ps) >= 3:
                enc = ps[2]
                if not (enc.get("kind") == "atom" and enc["atom"].get("kind") == "unit"):
                    extras.append(_fmt_term_attr(enc))
            extra_str = (", " + ", ".join(extras)) if extras else ""
            return f"{n}<{dim_str}{elem}{extra_str}>"
        if n == "vector" and len(ps) == 3:
            fixed = ps[0].get("elems", [])
            scalable = ps[1].get("elems", [])
            elem = term_to_mlir_type_str(ps[2])
            dims = []
            for idx, de in enumerate(fixed):
                v = str(de.get("atom", {}).get("value", 1))
                is_sc = idx < len(scalable) and bool(scalable[idx].get("atom", {}).get("value", False))
                dims.append(f"[{v}]" if is_sc else v)
            return f"vector<{'x'.join(dims)}x{elem}>"
        if n == "fn" and len(ps) == 2:
            ins = ", ".join(term_to_mlir_type_str(t) for t in ps[0].get("elems", []))
            outs = ", ".join(term_to_mlir_type_str(t) for t in ps[1].get("elems", []))
            return f"({ins}) -> ({outs})"
        if n == "tuple" and len(ps) == 1:
            els = ", ".join(term_to_mlir_type_str(t) for t in ps[0].get("elems", []))
            return f"tuple<{els}>"
    if ps and ps[0].get("kind") == "atom" and ps[0]["atom"].get("kind") == "str":
        return str(ps[0]["atom"]["value"])
    return f"!{d}.{n}"


def _fmt_int_expr(expr: Dict[str, Any]) -> str:
    k = expr.get("kind")
    if k == "const":
        return str(expr.get("value", 0))
    if k == "var":
        return str(expr.get("var", "d0"))
    if k == "add":
        return f"({_fmt_int_expr(expr['lhs'])} + {_fmt_int_expr(expr['rhs'])})"
    if k == "sub":
        return f"({_fmt_int_expr(expr['lhs'])} - {_fmt_int_expr(expr['rhs'])})"
    if k == "mul":
        return f"({_fmt_int_expr(expr['lhs'])} * {_fmt_int_expr(expr['rhs'])})"
    if k == "floorDiv":
        return f"({_fmt_int_expr(expr['lhs'])} floordiv {expr.get('divisor', 1)})"
    if k == "ceilDiv":
        return f"({_fmt_int_expr(expr['lhs'])} ceildiv {expr.get('divisor', 1)})"
    if k == "mod":
        return f"({_fmt_int_expr(expr['lhs'])} mod {expr.get('divisor', 1)})"
    raise ValueError(f"Unsupported Essence IntExpr kind: {k!r}")


def _fmt_term_attr(term: Dict[str, Any], storage: Optional[str] = None) -> str:
    k = term.get("kind")
    if k == "atom":
        a = term["atom"]
        ak = a["kind"]
        if ak == "unit":
            return "unit"
        if ak == "bool":
            return "true" if a["value"] else "false"
        if ak == "int":
            return f"{a['value']} : {storage or 'i64'}"
        if ak == "str":
            value = a["value"].encode("utf-8")
            text = "".join(chr(c) if 32 <= c < 127 and c not in (34, 92) else f"\\{c:02X}" for c in value)
            return f'"{text}"' + (f" : {storage}" if storage else "")
        if ak == "symRef":
            return "::".join(f"@{p}" for p in a["path"])
    if k == "list":
        els = ", ".join(_fmt_term_attr(e) for e in term.get("elems", []))
        return f"[{els}]"
    if k == "dict":
        ents = ", ".join(
            f"{e['key']} = {_fmt_term_attr(e['value'])}" for e in term.get("entries", [])
        )
        return f"{{{ents}}}"
    if k == "affine":
        m = term.get("map", {})
        nd = int(m.get("numDims", 0))
        ns = int(m.get("numSyms", 0))
        dims = ", ".join(f"d{i}" for i in range(nd))
        syms = f"[{', '.join(f's{j}' for j in range(ns))}]" if ns > 0 else ""
        res = ", ".join(_fmt_int_expr(e) for e in m.get("results", []))
        return f"affine_map<({dims}){syms} -> ({res})>"
    if k == "intSet":
        s = term.get("set", {})
        nd = int(s.get("numDims", 0))
        ns = int(s.get("numSyms", 0))
        dims = ", ".join(f"d{i}" for i in range(nd))
        syms = f"[{', '.join(f's{j}' for j in range(ns))}]" if ns > 0 else ""
        cs = []
        for c in s.get("conds", []):
            op_s = "==" if c.get("isEq") else ">="
            cs.append(f"{_fmt_int_expr(c['expr'])} {op_s} 0")
        return f"affine_set<({dims}){syms} : ({', '.join(cs)})>"
    if k == "ctor":
        if term.get("dialect") == "attr" and term.get("name") == "typed":
            payload, ty = term["params"]
            return _fmt_term_attr(payload, term_to_mlir_type_str(ty))
        if term.get("dialect") == "builtin":
            cname = term.get("name", "")
            ps = term.get("params", [])
            if cname in ("affineMapAttr", "intSetAttr") and len(ps) == 1:
                return str(ps[0].get("atom", {}).get("value", ""))
            if cname in ("denseI64Array", "denseI32Array", "denseBoolArray") and len(ps) == 1:
                ety = {"denseI64Array": "i64", "denseI32Array": "i32", "denseBoolArray": "i1"}[cname]
                elems = ps[0].get("elems", [])
                if not elems:
                    return f"array<{ety}>"
                if cname == "denseBoolArray":
                    vals = ", ".join("true" if e.get("atom", {}).get("value") else "false" for e in elems)
                else:
                    vals = ", ".join(str(e.get("atom", {}).get("value", 0)) for e in elems)
                return f"array<{ety}: {vals}>"
            return term_to_mlir_type_str(term)
        ps = term.get("params", [])
        if ps and ps[0].get("kind") == "atom" and ps[0]["atom"].get("kind") == "str":
            return str(ps[0]["atom"]["value"])
    return "\"<essence_term>\""


def composite_to_mlir_generic(
    comp: Dict[str, Any],
    val_types: Dict[str, Dict[str, Any]],
    *,
    require_types: bool = True,
) -> str:
    """Serialize a concrete candidate, including deliberately invalid oracle inputs."""
    def pending(reg):
        return any(n.get("signatureDomains") is not None or any(map(pending, n.get("regions", ())))
                   for b in reg["blocks"] for n in b["nodes"])

    boundary = comp["boundary"]
    if pending(comp["body"]) or (boundary.get("owner") and not boundary.get("isSymbolTable")):
        report = EssenceKernel().specialize(comp, val_types)
        if "error" in report:
            raise ValueError(report["error"])
        comp = report["host"]

    def vtype(vid: str) -> str:
        if require_types and vid not in val_types:
            raise ValueError(f"missing concrete type for {vid}")
        return term_to_mlir_type_str(val_types.get(vid, term_index()))

    def emit_region(reg: Dict[str, Any], indent: str) -> List[str]:
        lines = []
        for bi, blk in enumerate(reg["blocks"]):
            arg_str = ", ".join(f"{a}: {vtype(a)}" for a in blk["args"])
            if bi > 0 or blk["args"] or not blk["nodes"]:
                lbl = f"^{blk['id']}({arg_str}):" if blk["args"] else f"^{blk['id']}:"
                lines.append(f"{indent}{lbl}")
            for node in blk["nodes"]:
                sc = node["schema"]
                full_op = f"{sc['dialect']}.{sc['name']}" if sc["dialect"] else sc["name"]
                opnds = [v for grp in node["operandVals"] for v in grp]
                res = [v for grp in node["resultVals"] for v in grp]
                lhs = (f"{', '.join(res)} = " if res else "")
                opnd_str = ", ".join(opnds)
                in_tys = ", ".join(vtype(v) for v in opnds)
                out_tys = ", ".join(vtype(v) for v in res)

                succ_str = ""
                if node.get("successors"):
                    succ_str = "[" + ", ".join(f"^{s['blockId']}" for s in node["successors"]) + "]"

                prop_parts = []
                attr_parts = []
                prop_types = dict(node.get("propTypes", []))
                for p in node.get("propTerms", []):
                    if p.get("term") is not None:
                        aty = (term_to_mlir_type_str(prop_types[p["name"]]) if p["name"] in prop_types
                               else val_types.get(f"__attr_type__:{node['id']}:{p['name']}"))
                        if (
                            isinstance(aty, str)
                            and p["term"].get("kind") == "atom"
                            and p["term"]["atom"].get("kind") == "int"
                        ):
                            prop_parts.append(f"{p['name']} = {p['term']['atom']['value']} : {aty}")
                        elif (
                            sc["mechanisms"]["algebraic"].get("constantLike")
                            and p["name"] == "value"
                            and p["term"].get("kind") == "atom"
                            and p["term"]["atom"].get("kind") == "int"
                            and out_tys
                        ):
                            prop_parts.append(f"value = {p['term']['atom']['value']} : {out_tys}")
                        else:
                            prop_parts.append(f"{p['name']} = {_fmt_term_attr(p['term'])}")
                for a in node.get("discardableAttrs", []):
                    attr_parts.append(f"{a['name']} = {_fmt_term_attr(a['term'])}")
                has_seg_prop = False
                if sc["mechanisms"]["segment"].get("attrSizedOperandSegments"):
                    seg = ", ".join(str(len(grp)) for grp in node["operandVals"])
                    prop_parts.append(f"operandSegmentSizes = array<i32: {seg}>")
                    has_seg_prop = True
                if sc["mechanisms"]["segment"].get("attrSizedResultSegments"):
                    seg = ", ".join(str(len(grp)) for grp in node["resultVals"])
                    prop_parts.append(f"resultSegmentSizes = array<i32: {seg}>")
                    has_seg_prop = True
                if has_seg_prop:
                    prop_str = f" <{{{', '.join(prop_parts)}}}>" if prop_parts else ""
                    disc_str = f" {{{', '.join(attr_parts)}}}" if attr_parts else ""
                else:
                    prop_str = ""
                    combined = prop_parts + attr_parts
                    disc_str = f" {{{', '.join(combined)}}}" if combined else ""

                if node.get("regions"):
                    lines.append(f'{indent}{lhs}"{full_op}"({opnd_str}){succ_str}{prop_str} ({{')
                    for ri, subreg in enumerate(node["regions"]):
                        if ri > 0:
                            lines.append(f"{indent}}}, {{")
                        lines.extend(emit_region(subreg, indent + "  "))
                    lines.append(f"{indent}}}){disc_str} : ({in_tys}) -> ({out_tys})")
                else:
                    lines.append(f'{indent}{lhs}"{full_op}"({opnd_str}){succ_str}{prop_str}{disc_str} : ({in_tys}) -> ({out_tys})')
        return lines

    if frame := comp["boundary"].get("owner"):
        root = dict(frame, regions=[comp["body"]])
        top = dict(blocks=[dict(args=[], nodes=[root])])
        if comp["boundary"].get("isSymbolTable"):
            return "\n".join(emit_region(top, "")) + "\n"
        return "\n".join(["module {", *emit_region(top, "  "), "}"]) + "\n"

    if comp["boundary"].get("isSymbolTable"):
        body_lines = emit_region(comp["body"], "  ")
        owner = comp["boundary"].get("enclosingOp")
        if owner and comp["boundary"].get("bindsOwner"):
            return "\n".join([f'"{owner}"() ({{', *body_lines, "}) : () -> ()"]) + "\n"
        return "\n".join(["module {", *body_lines, "}"]) + "\n"

    in_tys = ", ".join(vtype(v) for group in comp["boundary"]["operands"] for v in group["vals"])
    out_tys = ", ".join(vtype(v) for group in comp["boundary"]["results"] for v in group["vals"])
    fn_ty = f"({in_tys}) -> ({out_tys})"
    body_lines = emit_region(comp["body"], "    ")
    lines = [
        "module {",
        f'  "func.func"() ({{',
        *body_lines,
        f'  }}) {{function_type = {fn_ty}, sym_name = "{comp["name"]}"}} : () -> ()',
        "}",
    ]
    return "\n".join(lines) + "\n"
