module

meta import Essence.Examples.Schemas
meta import Essence.Morphism.Nesting
meta import Essence.Morphism.Diagnostics
meta import Essence.Morphism.CFGEquiv

/-! Compile-time checks for binding, substitution, and effects. -/

meta section

namespace Essence.Examples

-- A local witness can rename all three sorts. A sibling may read the same
-- spelling in a different sort, but a hidden dependency blocks lifting.
private def witnessContract (id : String) : BoundaryContract :=
  let formula : Formula := ⟨[.rangeLenEq "r" (.var "k")], [⟨"hook", ["t"], [.add (.var "k") (.const 1)], ["r"]⟩]⟩
  let n : IRNode := { id, schema := { dialect := "test", name := "scope", formula } }
  ⟨[], [], nodesFormula [n]⟩

private def canLift (ts : List VarId) (is : List IntExpr) (rs : List VarId) :=
  decide ((witnessContract "new").Hygienic ⟨[], [⟨"sibling", ts, is, rs⟩]⟩ [] [])

#guard (witnessContract "old").check (witnessContract "new") == .accept
#guard canLift [(nsVar "new" "k")] [.var (nsVar "new" "r")] [(nsVar "new" "t")]
#guard !canLift [(nsVar "new" "t")] [] []
#guard !canLift [] [.mul (.const 2) (.var (nsVar "new" "k"))] []
#guard !canLift [] [] [(nsVar "new" "r")]
#guard !decide ((witnessContract "new").Hygienic .empty [(nsVar "new" "t")] [])
#guard !decide ((witnessContract "new").Hygienic .empty [] [(nsVar "new" "r")])

-- A missing private range can be constructed, but every observation of it counts.
private def groupContract (extra : List Constraint := []) (hooks : List OpaquePred := []) : BoundaryContract :=
  ⟨["x", "y"], [], ⟨[.rangeLenEq "g" (.const 2), .rangeAt "g" (.const 0) "x",
    .rangeAt "g" (.const 1) "y"] ++ extra, hooks⟩⟩

private def ungrouped : BoundaryContract := ⟨["x", "y"], [], .empty⟩
#guard ungrouped.check (groupContract []) == .accept
#guard ungrouped.check (groupContract [.rangeAt "g" (.const 0) "y"]) != .accept
#guard ungrouped.check (groupContract [.rangeLenEq "g" (.const 1)]) != .accept
#guard ungrouped.check (groupContract [.rangeAt "g" (.const 2) "x"]) != .accept
#guard (let b := groupContract [] [⟨"hook", [], [], ["g"]⟩]
        b.fillGroups.formula.core == b.formula.core && ungrouped.check b == .unknown)
#guard (let b := { groupContract [] with ranges := ["g"] }
        b.fillGroups.formula.core == b.formula.core)

-- Reuse a schema at different node IDs and in a nested symbol scope. An
-- unchanged declaration cannot excuse changes in actual bindings.
private def useSite (id : String) (x := "x") (callee := "f") (flag := true) : IRNode :=
  let schema : OpSchema := {
    dialect := "test", name := "site"
    operands := [{ name := "arg", elemVar? := some "t", rangeVar := "r" }]
    properties := [{ name := "flag", termVar := "p", defaultVal := some (.atom (.bool false)) }]
    mechanisms.symbol.symbolUses := [{ propVar := "callee", sigVar? := some "sig" }]
    formula := ⟨[.rangeLenEq "r" (.var "k")],
      [⟨"hook", ["t", "p", "sig"], [.add (.var "k") (.const 1)], ["r"]⟩]⟩ }
  { id, schema, operandVals := [[x]], propTerms := [("callee", some (.atom (.symRef [callee])))] ++
      (if flag then [("flag", some (.atom (.bool true)))] else []) }

private def checkSite (b : IRNode) :=
  let s := ["table", "body"]
  (useSite "old").checkBindings b s [valTVar "x", valTVar "y", symSigVar ["f"] s, symSigVar ["g"] s] []

#guard (checkSchemaRefinement (useSite "old").schema (useSite "new").schema).verdict == .accept
#guard checkSite (useSite "new") == .accept
#guard checkSite (useSite "new" (flag := false)) != .accept
#guard checkSite (useSite "new" (x := "y")) != .accept
#guard checkSite (useSite "new" (callee := "g")) != .accept
-- An expected signature reads an internal integer also used by the hook.
#guard (let n := useSite "new"
        let u : SymbolUseSpec := { propVar := "callee", sigVar? := some "sig", expectedSig := some (.intVal (.var "k")) }
        let b := { n with schema.mechanisms.symbol.symbolUses := [u] }
        b.checkBindings b [] [] [] == .unknown)

private def enclosing : RegionContext :=
  let body : IRRegion := { id := "body", kind := .graphRegion }
  let host : CompositeDef := { dialect := "test", name := "scope", body, boundary := {} }
  let owner : IRNode := { id := "table", schema := {
    dialect := "test", name := "owner"
    mechanisms.symbol := { isSymbolTable := true, symbolDef? := some .pub }
    regions := [{ name := "body", entryArgRange := "entry", yieldedRange := "out" }] } }
  { block := ⟨host, [], "entry", ["x"], [], [], []⟩, owner }

#guard enclosing.inner [] == ["table", "body"]
#guard (enclosing.plug [useSite "new"]).attachment [] |>.core.contains
  (.termEq (nsVar "new" "sig") (symSigVar ["f"] ["table", "body"]))
#guard (enclosing.block.plug [useSite "old"]).body.flowBindings == (enclosing.block.plug [useSite "new"]).body.flowBindings
-- A zero-value yield still binds the parent range to an empty group.
#guard (let n := useSite "exit"
        let exit := { n with schema.mechanisms.flow.isRegionBranchTerminator := true, operandVals := [] }
        (enclosing.block.plug [exit]).body.yields == [[]] &&
        ((enclosing.plug [exit]).bindingFormula []).core.contains (.rangeLenEq (nsVar "table" "out") (.const 0)))

-- A dotted component is distinct from two levels. Reusing the same
-- owner and key really does interfere with the private witness.
private def nestedBinding (id field : String) :=
  let c := { enclosing with owner.id := "outer", owner.schema.formula :=
    ⟨[], [⟨"ownerHook", [field], [], []⟩]⟩ }
  let b := c.plug [useSite id]
  b.checkBindings b [] [] []

#guard nestedBinding "outer.inner" "inner.t" == .accept
#guard nestedBinding "outer" "t" == .unknown

-- Losing an allocation satisfies raw effect inclusion but exposes a sibling read.
private def allocationHost (alloc : Bool) : CompositeDef :=
  let slot : PortSlot := { name := "value", rangeVar := "values" }
  let producer : OpSchema := {
    dialect := "test", name := "producer", results := [slot]
    mechanisms.effect.effects := .known (if alloc then [{ kind := .alloc, target := .resultSlot 0 }] else []) }
  let reader : OpSchema := {
    dialect := "test", name := "reader", operands := [slot]
    mechanisms.effect.effects := .known [{ kind := .read, target := .operandSlot 0 }] }
  let nodes : List IRNode := [{ id := "p", schema := producer, resultVals := [["v"]] },
    { id := "q", schema := reader, operandVals := [["v"]] }]
  { dialect := "test", name := "host", boundary := { regionKind := .graphRegion }
    body := { id := "r", kind := .graphRegion, blocks := [{ id := "b", nodes }] } }

#guard checkCompositeWF (allocationHost true) && checkCompositeWF (allocationHost false)
#guard effectSetSubsumes (effectiveEffectsRegion (allocationHost false).body) (effectiveEffectsRegion (allocationHost true).body)
#guard !hostEffectsOK (allocationHost true) (allocationHost false) false

-- Only reads outside the splice constrain the replacement's SSA results.
private def valSlot : PortSlot := { name := "v", rangeVar := "vs" }
private def bindVal (v : ValueId) : IRNode :=
  { id := v, schema := { dialect := "test", name := "def", results := [valSlot] }, resultVals := [[v]] }
private def readVal (v : ValueId) : IRNode :=
  { id := "use", schema := { dialect := "test", name := "use", operands := [valSlot] }, operandVals := [[v]] }
private def site : BlockContext :=
  let host : CompositeDef := { dialect := "test", name := "host", body := { id := "r" }
                               boundary := { operands := [(valSlot, ["in"])] } }
  ⟨host, [], "entry", [], [bindVal "prior"], [], []⟩

private def replaceVal (c : BlockContext) (σ : SSAMap := []) :=
  decide (c.Wiring [bindVal "old"] [] σ ["in"])

#guard replaceVal site && decide (site.Wiring [] [bindVal "new"] [] ["in"])
#guard (let c := { site with postNodes := [readVal "old", bindVal "later"] }
        !replaceVal c && replaceVal c [("old", "prior")] && replaceVal c [("old", "in")] &&
        !replaceVal c [("old", "later")] && !replaceVal c [("old", "in"), ("prior", "in")])

-- All transfers are pure. A declaration that requires zero arguments fails
-- on the return, one requiring a single argument fails on the entry.
private def branchObligation (formula : Formula) : Option Verdict := do
  let br : OpSchema := {
    dialect := "test", name := "transfer", formula
    operands := [{ valSlot with variadicity := .variadic }]
    successors := [{ name := "to", argRange := "args" }]
    mechanisms.placement.isTerminator := true
    mechanisms.effect := { effects := .known [], speculatability := .always } }
  let ret := { br with name := "return", successors := [],
                       mechanisms.placement.returnLike := true, formula := Formula.empty }
  let output := { valSlot with name := "r", rangeVar := "out" }
  let d := { site.host with
    body.blocks := [
      { id := "entry", nodes := [{
        id := "jump", schema := { br with name := "jump", formula := Formula.empty }
        operandVals := [[]], successors := [("exit", {})] }] },
      { id := "exit", nodes := [{ id := "ret", schema := ret, operandVals := [["in"]] }] }]
    boundary.results := [(output, ["in"])] }
  let call : IRNode := {
    id := "call", schema := (deriveComposite d).schema
    operandVals := [["in"]], resultVals := [["old"]] }
  let m ← bindValGroups [] (d.boundary.operands.map Prod.snd) call.operandVals
  let ctx := { site with
    host.boundary.results := [(output, ["old"])]
    preNodes := [], postNodes := [{ id := "tail", schema := ret, operandVals := [["old"]] }] }
  guard (checkCompositeWF d && checkCompositeWF (ctx.plug [call]))
  let r := remapRegionHygienic m "s_body" d.body
  let piece ← (Inline.splitCFG br "s" r (nodeAllResults call)).toOption
  return Inline.checkExits (Inline.insertedBranches br "s" r)
    (Inline.branchFrame ctx call d m "s" piece) (ctx.plug [call]).extVars

#guard branchObligation ⟨[.rangeEq "args" "vs"], []⟩ == some .accept
#guard branchObligation ⟨[.rangeLenEq "args" (.const 0)], []⟩ == some .reject
#guard branchObligation ⟨[.rangeLenEq "args" (.const 1)], []⟩ == some .reject
#guard branchObligation ⟨[], [⟨"pending", [], [], ["args"]⟩]⟩ == some .unknown

-- Each kind of use alone keeps the result live. The redirect reaches all of them.
#guard (let edge : IRNode := { id := "jump", schema := { dialect := "test", name := "branch" }
                               successors := [("exit", { values := ["old"] })] }
        let child := enclosing.plug [readVal "old"]
        let tail : IRBlock := { id := "exit", args := ["arg"], nodes := [readVal "old"] }
        let cs := [{ site with postNodes := [edge] }, { site with postNodes := [child] },
          { site with postBlocks := [tail] }, { site with host.boundary.results := [(valSlot, ["old"])] }]
        cs.all fun c => !replaceVal c && replaceVal c [("old", "in")])

-- A local binder in an isolated subtree cannot be redirected to an outer input.
#guard (let owner := enclosing.plug [bindVal "local", readVal "local"]
        let iso := { owner with schema.mechanisms.placement.isolatedFromAbove := true }
        let c := { site with postNodes := [iso] }
        let r := (c.plug []).body
        let σ := [("local", "in")]
        checkRegionWF_L1 ["in"] r && !replaceVal c σ && !checkRegionWF_L1 ["in"] (substValsRegion σ r))

-- A closed cycle has no exit. Redirecting to a different internal value
-- keeps visibility pending, while an input has independent evidence.
#guard (let jump : IRNode := { id := "j", successors := [("loop", {})], schema := {
          dialect := "test", name := "branch", successors := [{ name := "to", argRange := "args" }]
          mechanisms.placement.isTerminator := true } }
        let c := { site with
          host.boundary.results := [(valSlot, ["old"])], postNodes := [jump]
          postBlocks := [{ id := "loop", nodes := [{ jump with id := "back" }] }] }
        let out := fun v => checkCompositeWFVerdict (redirectResults (c.plug []) [("old", v)])
        checkCompositeWFVerdict (c.plug [bindVal "old"]) == .unknown && out "prior" == .unknown &&
        out "in" == .accept && out "missing" == .reject)

#guard (let n := bindVal "v"
        let opaqueUse := { n with schema.formula.opaques := [⟨"pending", [], [], []⟩] }
        checkCompositeWFVerdict (enclosing.block.plug [n]) == .accept &&
        checkCompositeWFVerdict (enclosing.block.plug [opaqueUse]) == .unknown)

-- Use the same simultaneous map for type equations, escape, effect
-- projection and all reads. An alias need not be an exact forwarding.
private def bypassNode (tie mayAlias direct : Bool) : IRNode :=
  let i := { valSlot with elemVar? := some "i" }
  let o := { valSlot with name := "o", rangeVar := "os", elemVar? := some "o" }
  let schema : OpSchema := {
    dialect := "test", name := "link", operands := [i], results := [o]
    formula := ⟨if tie then [.termEq "i" "o"] else [], []⟩
    mechanisms.effect := {
      effects := .known [], speculatability := .always
      aliasing := if mayAlias then [⟨0,0⟩] else [], forwarding := if direct then [⟨0,0⟩] else [] } }
  { id := "link", schema, operandVals := [["in"]], resultVals := [["old"]] }

private def bypassSite (read : Bool) : BlockContext :=
  let n := readVal "old"
  let effects := if read then [EffectInstance.mk .read "pool" (.operandSlot 0)] else []
  let user := { n with schema.mechanisms.effect.effects := .known effects }
  { site with
    preNodes := [], postNodes := [user], host.body.kind := .graphRegion,
    host.boundary.regionKind := .graphRegion, host.boundary.results := [({ valSlot with rangeVar := "out" }, ["old"])] }

#guard (let σ := [("old", "in")]
        let c := bypassSite false
        let a := bypassNode true true false
        c.canBypass a σ && !(c.canBypass (bypassNode false true false) σ) &&
        !(c.canBypass (bypassNode true false false) σ) && !(c.canBypass a []) &&
        !(bypassSite true).canBypass a σ && (bypassSite true).canBypass (bypassNode true true true) σ)

#guard (let n := bypassNode true true true
        let c := bypassSite true
        let σ := [("old", "in")]
        let out := redirectResults (c.plug []) σ
        checkCompositeWFVerdict (c.plug [n]) == .accept && checkCompositeWFVerdict out == .accept &&
        hostEffectsOK (c.plug [n]) out false &&
        !decide (SSA.Ports [("v", "in")] (allocationHost true) (allocationHost true)))

-- One provider must satisfy both result pins in the same assignment.
#guard (let σ := [("a", "in"), ("b", "in")]
        let check := fun t => Concrete.checkMatch [("a", i1Term), ("in", i1Term), ("b", t)] [] [] σ
        check i1Term && !check i32Term)

end Essence.Examples
