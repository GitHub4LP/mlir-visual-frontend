module

public import Essence.Constraints.Boundary
import Std.Data.String.ToNat

/-! Print a finite family of scoped names as declaration variables.
    Every original atom keeps its spelling. Generated identities share
    a spelling only when they are equal. -/

@[expose] public section
namespace Essence

def ExtVars.names (e : ExtVars) := e.tVars ++ e.iVars ++ e.rVars

namespace VarId

def keep (vs : List VarId) (v : VarId) : Bool :=
  v == named v.spelling || vs.all fun w => w.spelling != v.spelling || w == v

def exportName (vs : List VarId) (v : VarId) : VarId :=
  if keep vs v then named v.spelling else named (freshPrefix vs ++ toString (vs.idxOf v))

@[simp] theorem export_named (vs : List VarId) (n : String) : exportName vs (named n) = named n := by
  simp [exportName, keep, spelling]

private theorem same {vs : List VarId} {v w : VarId} (hv : v ∈ vs) (hw : w ∈ vs)
    (a : keep vs v) (b : keep vs w) (eq : v.spelling = w.spelling) : v = w := by
  simp only [keep, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at a b
  grind

theorem export_inj {vs : List VarId} {v w : VarId} (hv : v ∈ vs) (hw : w ∈ vs) :
    exportName vs v = exportName vs w ↔ v = w := by
  refine ⟨fun h => ?_, congrArg _⟩
  unfold exportName at h
  split at h <;> split at h
  · exact same hv hw ‹_› ‹_› (named.inj h)
  · exfalso
    apply fresh_spelling vs (toString (vs.idxOf w))
    rw [← named.inj h]
    exact List.mem_map_of_mem hv
  · exfalso
    apply fresh_spelling vs (toString (vs.idxOf v))
    rw [named.inj h]
    exact List.mem_map_of_mem hw
  · have i := Nat.repr_injective ((String.append_right_inj _).mp (named.inj h))
    have get (x) (hx : x ∈ vs) : vs[vs.idxOf x]? = some x := by
      have lt := List.idxOf_lt_length_iff.mpr hx
      rw [List.getElem?_eq_getElem lt, List.getElem_idxOf]
    exact Option.some.inj ((get v hv).symm.trans ((congrArg (vs[·]?) i).trans (get w hw)))

def restore (vs : List VarId) (v : VarId) : VarId :=
  (vs.find? fun x => exportName vs x == v).getD v

theorem restore_export {v : VarId} {vs : List VarId} (h : v ∈ vs) :
    restore vs (exportName vs v) = v := by
  unfold restore
  cases eq : vs.find? _ with
  | none => simpa using List.find?_eq_none.mp eq _ h
  | some w =>
    have ok := List.find?_some eq
    exact (export_inj (List.mem_of_find?_eq_some eq) h).mp (beq_iff_eq.mp ok)

#print axioms export_named
#print axioms export_inj
#print axioms restore_export

end VarId

end Essence
