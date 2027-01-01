module

public import Essence.Observation.Feedback

/-! A definition supplies independent equations at its result positions.
    Read a position by substitution, without choosing a block schedule. -/

@[expose] public section
namespace Essence.Observation.Wiring

open FirstOrder

variable {L : Language} {A B M : Type}

def seed (ins : List ValueId) (xs : Fin ins.length → A) (v : ValueId) : Reading A :=
  if h : ins.idxOf v < ins.length then .known (xs ⟨_, h⟩) else .pending []

def step (index : Index) (r : Resolver L) (op : Algebra L A) (ps : Bindings (Reading A)) :
    Dependency.Step ValueId (Reading A) := fun v read =>
  match index v with
  | none => .pending []
  | some p =>
    match r p.node with
    | none => .pending [.result p.provider]
    | some f => f.apply op (Sum.elim (read ∘ p.node.operandVals.flatten.get) (ps p.node)) p.index

def run (r : Resolver L) (op : Algebra L A) (ps : Bindings (Reading A)) (nodes : List IRNode)
    (ins : List ValueId) (xs : Fin ins.length → A) :=
  let rs := results nodes
  let index := locate rs
  let keys := rs.map Result.key
  let table := Dependency.expand (seed ins xs) (step index r op ps) keys
  fun v => (table v).explain fun _ => feedback index r keys v

def symbolic (L : Language) (X : Type) : Algebra L (L.Term X) := fun f ts => .func f ts

def bindParams (L : Language) (m : Nat) (ps : Bindings (Reading Parameter)) :
    Bindings (Reading (L.Term (Input m))) := fun n p =>
  (ps n p).map fun x => .var (.inr x)

def bind (r : Resolver L) (ps : Bindings (Reading Parameter))
    (ns : List IRNode) (ins outs : List ValueId) :
    Option (Outputs L (Input ins.length) (Fin outs.length)) :=
  if Valid r ns ins outs then
    some ⟨run r (symbolic L _) (bindParams L ins.length ps) ns ins
      (fun i => .var (.inl i)) ∘ outs.get⟩
  else none

private theorem step_map (g : A → B) (a : Algebra L A) (b : Algebra L B)
    (hom : ∀ {n} (f : L.Functions n) ys, g (a f ys) = b f (g ∘ ys))
    (index : Index) (r : Resolver L) (ps : Bindings (Reading A)) (v : ValueId) (read : ValueId → Reading A) :
    (step index r a ps v read).map g =
      step index r b (fun n => Reading.map g ∘ ps n) v (Reading.map g ∘ read) := by
  unfold step
  cases index v with
  | none => rfl
  | some p =>
    dsimp only
    cases r p.node with
    | none => rfl
    | some f =>
      have eq := congrFun (Outputs.apply_map a b g hom f
        (Sum.elim (read ∘ p.node.operandVals.flatten.get) (ps p.node))) p.index
      refine eq.trans ?_
      have distribute : Reading.map g ∘ Sum.elim (read ∘ p.node.operandVals.flatten.get) (ps p.node) =
          Sum.elim ((Reading.map g ∘ read) ∘ p.node.operandVals.flatten.get) (Reading.map g ∘ ps p.node) := by
        funext i; cases i <;> rfl
      rw [distribute]

theorem run_map (g : A → B) (a : Algebra L A) (b : Algebra L B)
    (hom : ∀ {n} (f : L.Functions n) ys, g (a f ys) = b f (g ∘ ys))
    (r : Resolver L) (ps : Bindings (Reading A)) (ns : List IRNode)
    (ins : List ValueId) (xs : Fin ins.length → A) (v : ValueId) :
    (run r a ps ns ins xs v).map g =
      run r b (fun n => Reading.map g ∘ ps n) ns ins (g ∘ xs) v := by
  unfold run
  dsimp only
  rw [Reading.map_explain]
  apply congrArg (Reading.explain _)
  apply Dependency.map
  · intro y
    unfold seed
    split <;> rfl
  · exact step_map g a b hom _ _ _

theorem bind_sound (r : Resolver L) (ps : Bindings (Reading Parameter)) (ns : List IRNode)
    (ins outs : List ValueId) {s : Outputs L (Input ins.length) (Fin outs.length)}
    (ok : bind r ps ns ins outs = some s) [L.Structure M] (x : Input ins.length → M) :
    s.eval x = run r model (fun n p => (ps n p).map (x ∘ Sum.inr)) ns ins (x ∘ Sum.inl) ∘ outs.get := by
  unfold bind at ok
  split at ok <;> try contradiction
  cases ok
  funext i
  have h := run_map (fun t : L.Term (Input ins.length) => t.realize x) (symbolic L _) model
    (by intros; rfl) r (bindParams L ins.length ps) ns ins (fun i => .var (.inl i)) (outs.get i)
  have fields : (fun n => Reading.map (fun t : L.Term (Input ins.length) => t.realize x) ∘
      bindParams L ins.length ps n) = fun n p => (ps n p).map (x ∘ Sum.inr) := by
    funext n p
    simp [bindParams, Function.comp_def]
  rw [fields] at h
  exact h

/-- All observations, including open requests, are unchanged by storage order. -/
theorem bind_perm (r : Resolver L) (ps : Bindings (Reading Parameter)) {ns ms : List IRNode}
    (p : ns.Perm ms) (ins outs : List ValueId) :
    bind r ps ns ins outs = bind r ps ms ins outs := by
  unfold bind
  by_cases valid : Valid r ns ins outs
  · rw [ite_eq_left valid, ite_eq_left ((valid_perm r p ins outs).mp valid)]
    have perm : (results ns).Perm (results ms) := p.flatMap (fun _ _ => .refl _)
    have same := locate_perm perm (List.nodup_append.mp valid.1).2.1
    unfold run
    dsimp only
    rw [same, Dependency.perm _ _ (perm.map Result.key), feedback_perm _ _ (perm.map Result.key)]
  · rw [ite_eq_right valid, ite_eq_right (mt (valid_perm r p ins outs).mpr valid)]

#print axioms bind_perm
#print axioms bind_sound

end Essence.Observation.Wiring
