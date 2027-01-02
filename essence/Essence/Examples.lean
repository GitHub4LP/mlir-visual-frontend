module

public import Essence.Examples.Walkthrough
import Essence.MetaTheory.Principal

/-! The walkthroughs and their kernel evidence. -/

public section

namespace Essence.Examples

/-- Kernel-checked formal instantiation of Theorem 2a on Walkthrough 1b:
    if `deriveComposite walkthrough1bCycleDef` flags `unsat = true`, then
    no oracle and no environment can satisfy `walkthrough1bCycleDef`. -/
theorem walkthrough1b_no_model
    (huns : (deriveComposite walkthrough1bCycleDef).unsat = true) :
    ∀ 𝒪 ρ, ¬ (compositeInlinedFormula walkthrough1bCycleDef).Accepts 𝒪 ρ :=
  principal_unsat_sound walkthrough1bCycleDef 8 huns

end Essence.Examples
