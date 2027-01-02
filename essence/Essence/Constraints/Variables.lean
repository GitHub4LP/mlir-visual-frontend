module

public import Essence.Term.Variables
public import Essence.IR.Schema

/-! Public variables, private support and fresh names for binding. -/

@[expose] public section
namespace Essence

/-- External (boundary) variable sets of a composite definition. -/
structure ExtVars where
  tVars : List VarId
  iVars : List VarId
  rVars : List VarId
  deriving Repr

/-- All variables read by a formula, including the arguments supplied to hooks. -/
def Formula.support (f : Formula) : ExtVars :=
  ⟨f.core.flatMap Constraint.tVars ++ f.opaques.flatMap (·.termDeps),
   f.core.flatMap Constraint.iVars ++ f.opaques.flatMap (·.iVars),
   f.core.flatMap Constraint.rVars ++ f.opaques.flatMap (·.rangeDeps)⟩

structure BoundaryContract where
  terms : List VarId
  ranges : List VarId
  formula : Formula

/-- Ports are positional. Observe the same named signature variables on both
    sides of a refinement, including when uses are reordered or removed. -/
def OpSchema.contractOn (s : OpSchema) (uses : List SymbolUseSpec)
    (ports : List PortSlot := s.operands ++ s.results) : BoundaryContract :=
  { terms := ports.filterMap (·.elemVar?) ++ s.properties.flatMap (·.variables) ++
      uses.filterMap (·.sigVar?)
    ranges := ports.map (·.rangeVar) ++ s.regions.flatMap (fun r => [r.entryArgRange, r.yieldedRange]) ++
      s.successors.map (·.argRange)
    formula := s.formula }

def OpSchema.contract (s : OpSchema) := s.contractOn s.mechanisms.symbol.symbolUses

/-- Reads that can survive outside the formula when a declaration is reused. -/
def SymbolUseSpec.support (uses : List SymbolUseSpec) : ExtVars :=
  let expected := uses.flatMap (·.expectedSig.toList)
  ⟨expected.flatMap TermConstraint.tVars ++ uses.flatMap (·.source.variables),
    expected.flatMap TermConstraint.iVars, []⟩

/-- Include dependencies that appear only when instantiating a symbol use. -/
def OpSchema.reservedTerms (s : OpSchema) : List VarId :=
  s.contract.terms ++ (SymbolUseSpec.support s.mechanisms.symbol.symbolUses).tVars

/-- A prefix longer than every candidate spelling. -/
def VarId.freshPrefix (vs : List VarId) : String :=
  let n := (0 :: vs.map (·.spelling.length)).max (by simp)
  String.ofList (List.replicate (n + 1) '_')

def Selection.sizeName (reserved : List VarId) := VarId.occurrence (VarId.freshPrefix reserved)

theorem VarId.fresh_spelling (vs : List VarId) (suffix : String) :
    VarId.freshPrefix vs ++ suffix ∉ vs.map VarId.spelling := by
  intro h
  let n := (0 :: vs.map (·.spelling.length)).max (by simp)
  have le : (VarId.freshPrefix vs ++ suffix).length ≤ n :=
    List.le_max_of_mem (List.mem_cons_of_mem _ (by simpa using List.mem_map_of_mem (f := String.length) h))
  rw [String.length_append, show (VarId.freshPrefix vs).length = n + 1 by
      simp [freshPrefix, n]] at le
  omega

theorem VarId.freshPrefix_not_mem (vs : List VarId) (suffix : String) :
    VarId.named (VarId.freshPrefix vs ++ suffix) ∉ vs :=
  fun h => VarId.fresh_spelling vs suffix (List.mem_map_of_mem h)

#print axioms VarId.fresh_spelling
#print axioms VarId.freshPrefix_not_mem

end Essence
