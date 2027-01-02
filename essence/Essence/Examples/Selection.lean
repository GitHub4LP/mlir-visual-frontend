module

meta import Essence.Constraints.Shared
meta import Essence.Unify.Declaration
meta import Essence.Unify.Feasibility

/-! Anonymous declarations exercised through repeated schema derivation. -/

meta section

namespace Essence.Selection.Trial

private def a : Term := .ctor "trial" "A" []
private def b : Term := .ctor "trial" "B" []
private def box (t : Term) : Term := .ctor "trial" "box" [t]

private def x : PortSlot := { name := "x", rangeVar := "rx", elemVar? := some "tx" }
private def ys : PortSlot := { name := "ys", rangeVar := "ry", variadicity := .variadic }

private def fields : List Selection := [.port x (.field "trial" "box" [] []), .port ys]

private def separate : OpSchema :=
  let s : OpSchema := { dialect := "trial", name := "anonymous", operands := [x, ys] }
  s.requireEach fields (.anyOf [.eqConst a, .eqConst b])

private def shared := separate.share fields

private def graph (s : OpSchema) (vs : List ValueId) (types : List (ValueId × Term) := []) :
    CompositeDef :=
  let n : IRNode := { id := "use", schema := s, operandVals := [["u"], vs] }
  { dialect := "trial", name := "wrapper"
    boundary := ({ regionKind := .graphRegion, operands := [(x, ["u"]), (ys, vs)] } :
      CompositeBoundary).pinInputs types
    body := { id := "body", kind := .graphRegion, blocks := [{ id := "block", nodes := [n] }] } }

private def check (s : OpSchema) (ts : List Term) (expected : Verdict) (wf := Verdict.accept) : Bool :=
  let vs := ts.zipIdx.map fun (_, i) => "v" ++ toString i
  let first := deriveComposite (graph s vs)
  let second := deriveComposite (graph first.schema vs)
  first.wfVerdict == wf && second.wfVerdict == wf &&
    [s, first.schema, second.schema].all fun schema =>
      let c := graph schema vs (("u", box a) :: vs.zip ts)
      (canonicalize c.extVars (compositeInlinedFormula c) 8).modelVerdict == expected

#guard check separate [a, b] .accept
#guard check separate [a, box b] .reject
#guard check shared [a, a] .accept
#guard check shared [a, b] .reject
#guard check shared [] .accept

-- Distinct groups may choose different witnesses.
#guard check ((separate.share [.port x]).share [.port ys]) [b, b] .accept

private def pending : OpSchema :=
  let s := { separate with formula := separate.formula.append ⟨[], [⟨"check", ["tx"], [], ["ry"]⟩]⟩ }
  s.share fields

#guard check pending [a, a] .unknown .unknown
#guard check pending [a, b] .reject .unknown

end Essence.Selection.Trial
