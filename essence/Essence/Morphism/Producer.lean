module

public import Essence.Morphism.Instance

/-! A positional observation can identify the defining occurrence of an
    SSA value. Matching the type alone cannot transport this observation.
    This check preserves the exact producer, a sufficient condition when
    there is no supplied law identifying different producers. -/

@[expose] public section

namespace Essence.Producer

inductive Site where
  | exportAt (index : Nat)
  | operand (owner : NodeId) (index : Nat)
  deriving DecidableEq, Repr

inductive Origin where
  | input (index : Nat)
  | result (owner : NodeId) (op : OpName) (index : Nat)
  | entry (owner : NodeId) (op : OpName) (region index : Nat)
  | localArg (value : ValueId)
  deriving DecidableEq, Repr

structure View where
  readers : List (Site × ValueId)
  definitions : List (ValueId × Origin)

def view (c : CompositeDef) : View :=
  let nodes := (c.body.symbolSites c.boundary.isSymbolTable).map (·.node)
  let reads := nodes.flatMap fun n =>
    n.operandVals.flatten.zipIdx.map fun (v,i) => (Site.operand n.id i, v)
  let exports := c.boundary.resultValues.zipIdx.map fun (v, i) => (Site.exportAt i, v)
  let inputs := c.boundary.entryValues.zipIdx.map fun (v,i) => (v, Origin.input i)
  let defs := nodes.flatMap fun n =>
    let results := (nodeAllResults n).zipIdx.map fun (v,i) => (v, Origin.result n.id n.schema.fullName i)
    let args := n.regions.zipIdx.flatMap fun (r, ri) =>
      let vs := (r.blocks.head?.map IRBlock.args).getD []
      vs.zipIdx.map fun (v,i) => (v, Origin.entry n.id n.schema.fullName ri i)
    results ++ args
  ⟨exports ++ reads, inputs ++ defs⟩

def View.source (a : View) (v : ValueId) :=
  (a.definitions.lookup v).getD (.localArg v)

structure Change where
  site : Site
  value : ValueId
  source : Origin
  target : Origin
  deriving Repr

/-- Deleted reads impose no obligation. A new read is checked by formation. -/
def changes (a b : View) : List Change :=
  a.readers.filterMap fun (key, v) => do
    let w ← b.readers.lookup key
    let src := a.source v
    let dst := b.source w
    if src == dst then none else some ⟨key, v, src, dst⟩

def scope (cs : List Change) : ExtVars :=
  ⟨cs.map (valTVar ·.value), [], []⟩

def obligations (heads : List (DialectName × CtorName)) (cs : List Change) (φ : Formula) :=
  if heads.isEmpty || cs.isEmpty then [] else
    let core := (canonicalize (scope cs) φ).formula.core
    cs.filter fun c => !termCSubsumes (lookupPortDomain core (valTVar c.value)) (.outside heads)

theorem obligations_sound {heads cs φ} (ok : obligations heads cs φ = [])
    {ρ : Env} (sat : satCore ρ φ.core) :
    ∀ c ∈ cs, (ρ.tVal (valTVar c.value)).outside heads := by
  unfold obligations at ok
  split at ok
  · rename_i empty
    simp at empty
    rcases empty with rfl | rfl
    · intro c _
      cases ρ.tVal (valTVar c.value) <;> simp [Term.outside]
    · simp
  · intro c mem
    obtain ⟨η, eq, model⟩ := canonicalize_model (scope cs) φ 8 sat
    rw [eq.1 (valTVar c.value) (List.mem_map_of_mem (f := fun x => valTVar x.value) mem)]
    have yes := List.filter_eq_nil_iff.mp ok c mem
    simp at yes
    simpa only [satTermC, TermTest.eval, TermConstraint.outside] using
      termCSubsumes_sound η _ _ _ yes (lookupPortDomain_sound η _ _ model)

def Stable (heads : List (DialectName × CtorName)) (a b : View) (ρ : Env) :=
  ∀ key v w, (key, v) ∈ a.readers → b.readers.lookup key = some w →
    (ρ.tVal (valTVar v)).outside heads = false → a.source v = b.source w

theorem stable {heads a b φ} (ok : obligations heads (changes a b) φ = [])
    {ρ : Env} (sat : satCore ρ φ.core) : Stable heads a b ρ := by
  intro key v w before after watched
  apply Classical.byContradiction
  intro different
  have hit : Change.mk key v (a.source v) (b.source w) ∈ changes a b := by
    refine List.mem_filterMap.mpr ⟨(key, v), before, ?_⟩
    simp [after, different]
  exact Bool.false_ne_true (watched.symm.trans (obligations_sound ok sat _ hit))

def pending (a b : CompositeDef) (types : List (ValueId × Term)) :=
  if a.originTypes.isEmpty then [] else
    obligations a.originTypes (changes (view a) (view b)) (a.instanceFormula types)

def admissible (a b : CompositeDef) (before after : List (ValueId × Term)) :=
  b.passesConstraints after && (pending a b before).isEmpty

theorem pending_sound {a b types} (ok : pending a b types = []) {ρ}
    (sat : satCore ρ (a.instanceFormula types).core) : Stable a.originTypes (view a) (view b) ρ := by
  apply stable _ sat
  unfold pending at ok
  split at ok
  · rename_i e
    simp [obligations, e]
  exact ok

#print axioms pending_sound

theorem admissible_sound {a b src dst} (ok : admissible a b src dst) :
    b.passesConstraints dst ∧ ∀ ρ, satCore ρ (a.instanceFormula src).core →
      Stable a.originTypes (view a) (view b) ρ := by
  obtain ⟨valid, same⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨valid, fun _ => pending_sound (List.isEmpty_iff.mp same)⟩

#print axioms admissible_sound

end Essence.Producer
