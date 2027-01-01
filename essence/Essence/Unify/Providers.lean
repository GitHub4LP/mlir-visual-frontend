import Essence.Unify.Canonical

/-! Substitution changes actual arguments. It preserves the ordered family
    of external checks, including repetitions. ExtEquiv supplies the separate
    semantic guarantee for every interpretation of those checks. -/

namespace Essence

def Formula.providers (f : Formula) := f.opaques.map OpaquePred.id

@[simp] theorem Formula.providers_empty (f : Formula) :
    f.providers.isEmpty = f.opaques.isEmpty := by simp [providers]

@[simp] theorem Formula.providers_append (f g : Formula) :
    (f.append g).providers = f.providers ++ g.providers := List.map_append

@[simp] theorem Formula.providers_prefix (f : Formula) (x : String) :
    (f.prefixVars x).providers = f.providers := by
  simp [providers, prefixVars, mapVars, Function.comp_def, OpaquePred.mapVars]

private theorem elim_providers (ext : ExtVars) (k : Nat) (f : Formula) :
    (elimLoop ext k f).providers = f.providers := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [elimLoop]
    dsimp only
    repeat' first | rw [ih] | split
    all_goals simp [Formula.providers, Formula.substT, Formula.substR, Formula.substI,
      OpaquePred.substT, OpaquePred.substR, OpaquePred.substI, Function.comp_def]

private theorem round_providers (ext : ExtVars) (f : Formula) :
    (canonRound ext f).1.providers = f.providers := by
  have pass (a : Formula) (cs : List Constraint) (k : Nat) :
      ((elimLoop ext k (⟨cs, a.opaques⟩ : Formula))).providers = a.providers :=
    elim_providers ext k _
  unfold canonRound
  dsimp only
  split
  · exact elim_providers ..
  · split
    · exact (pass (elimLoop ext _ f) _ _).trans (elim_providers ..)
    · exact (pass (elimLoop ext _ f) _ _).trans (elim_providers ..)

theorem canonicalize_providers (ext : ExtVars) (f : Formula) (k : Nat) :
    (canonicalize ext f k).formula.providers = f.providers := by
  change (canonLoop ext k f).1.providers = _
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [canonLoop]
    dsimp only
    split
    · exact round_providers ..
    split
    · exact round_providers ..
    · exact (ih _).trans (round_providers ..)

/-- Publishing and instantiating under any fresh prefix conserve the same calls. -/
theorem derive_providers (c : CompositeDef) (k : Nat) (x : String) :
    ((deriveComposite c k).schema.formula.prefixVars x).providers =
      (regionFormula c.body).providers ++ c.bindingFormula.providers := by
  rw [Formula.providers_prefix]
  exact (canonicalize_providers c.retainedVars (compositeInlinedFormula c) k).trans
    (Formula.providers_append ..)

#print axioms canonicalize_providers
#print axioms derive_providers

end Essence
