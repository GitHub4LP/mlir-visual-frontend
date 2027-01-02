module

public import Essence.Query.Assignment
public import Std.Data.String.ToNat

/-! Partial wiring at a common site. One environment per occurrence,
    shared by every port and every wire connected to that occurrence. -/

@[expose] public section

namespace Essence.Wiring

structure Occurrence where
  id : NodeId
  schema : OpSchema
  bindings : Assignment := {}

def Occurrence.contract (n : Occurrence) := n.schema.withPortLaws.withWidths.contract

def Occurrence.formula (n : Occurrence) :=
  (n.bindings.restrict n.contract.formula).prefixVars n.id

def declarations : List Occurrence → Formula
  | [] => .empty
  | n :: ns => n.formula.append (declarations ns)

/-- The role and slot number have already selected the range. Keep
    occurrences separate even if the declarations reuse a variable name. -/
structure Position where
  owner : NodeId
  range : VarId
  index : Nat

abbrev Edge := Position × Position

def Position.read (p : Position) (a : NodeId → Env) := ((a p.owner).rVal p.range)[p.index]?

def Position.bind (p : Position) (v : VarId) : Constraint :=
  .rangeAt (nsVar p.owner (Assignment.original p.range)) (.const p.index) v

def wire (i : Nat) : VarId := valTVar (Nat.repr i)

def links (edges : List Edge) : List Constraint :=
  edges.zipIdx.flatMap fun (e, i) => [e.1.bind (wire i), e.2.bind (wire i)]

def ports (edges : List Edge) : ExtVars := ⟨edges.zipIdx.map (wire ·.2), [], []⟩

def formula (ns : List Occurrence) (edges : List Edge) :=
  (declarations ns).append ⟨links edges, []⟩

def localEnv (ρ : Env) (id : NodeId) := (ρ.pull (nsVar id)).pull Assignment.original

/-- The readings are ordered by the request. A repeated endpoint
    contributes a repeated observation, including under fan-out. -/
def Models (ns : List Occurrence) (edges : List Edge) (strict : Bool) (o : ExtOracle)
    (a : NodeId → Env) (ts : List Term) : Prop :=
  (∀ n ∈ ns, n.bindings.Holds (a n.id) ∧ Holds strict o (a n.id) n.contract.formula) ∧
    ts.length = edges.length ∧
    ∀ p ∈ edges.zipIdx, ∃ t, ts[p.2]? = some t ∧ p.1.1.read a = some t ∧ p.1.2.read a = some t

private theorem holds_plain (strict o ρ) (cs : List Constraint) :
    Holds strict o ρ ⟨cs, []⟩ ↔ satCore ρ cs := by
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, evalOpaques]

private theorem holds_declarations (ns : List Occurrence) (strict o ρ) :
    Holds strict o ρ (declarations ns) ↔
      ∀ n ∈ ns, Holds strict o (localEnv ρ n.id) n.contract.formula ∧
        satCore (ρ.pull (nsVar n.id)) n.bindings.constraints := by
  induction ns with
  | nil => simp [declarations, Formula.empty, holds_plain, satCore]
  | cons n ns ih =>
    rw [declarations, Holds.append, ih, List.forall_mem_cons, Occurrence.formula, Formula.prefixVars,
      Holds.congr (Formula.mapVars_spec ..), Assignment.restrict, Holds.append,
      Holds.congr (Formula.mapVars_spec ..), holds_plain]
    rfl

private theorem links_iff (ρ : Env) (es : List Edge) :
    satCore ρ (links es) ↔
      ∀ p ∈ es.zipIdx, p.1.1.read (localEnv ρ) = some (ρ.tVal (wire p.2)) ∧
        p.1.2.read (localEnv ρ) = some (ρ.tVal (wire p.2)) := by
  simp only [links, satCore, List.forall_mem_flatMap, List.forall_mem_cons]
  simp [Position.read, Position.bind, localEnv, satConstraint, Env.pull, IntExpr.eval]

def readings (ρ : Env) (es : List Edge) := (ports es).tVars.map ρ.tVal

theorem extract {ns es strict o ρ} (h : Holds strict o ρ (formula ns es)) :
    Models ns es strict o (localEnv ρ) (readings ρ es) := by
  rw [formula, Holds.append, holds_declarations, holds_plain, links_iff] at h
  refine ⟨fun n hn => ⟨((n.bindings.constraints_iff _).mp (h.1 n hn).2).1, (h.1 n hn).1⟩,
    by simp [readings, ports], ?_⟩
  rintro ⟨edge, i⟩ mem
  refine ⟨_, ?_, h.2 _ mem⟩
  have pos : es[i]? = some edge := List.mem_zipIdx_iff_getElem?.mp mem
  simp [readings, ports, List.getElem?_zipIdx, pos]

/-- Local witnesses and wire choices occupy disjoint variable constructors. -/
def assemble (a : NodeId → Env) (ts : List Term) : Env where
  tVal
    | .occurrence id v => (Assignment.extend (a id)).tVal v
    | .value k => (k.toNat?.bind fun i => ts[i]?).getD .unitAttr
    | _ => .unitAttr
  rVal
    | .occurrence id v => (Assignment.extend (a id)).rVal v
    | _ => []
  iVal
    | .occurrence id v => (Assignment.extend (a id)).iVal v
    | _ => 0

theorem Models.assemble {ns es strict o a ts} (h : Models ns es strict o a ts) :
    Holds strict o (Wiring.assemble a ts) (formula ns es) ∧ readings (Wiring.assemble a ts) es = ts := by
  have pull (i) : (Wiring.assemble a ts).pull (nsVar i) = Assignment.extend (a i) := rfl
  have read : localEnv (Wiring.assemble a ts) = a := by
    funext i
    rw [localEnv, pull, Assignment.pull_extend]
  have value (i t) (ht : ts[i]? = some t) : (Wiring.assemble a ts).tVal (wire i) = t := by
    simp [wire, valTVar, Wiring.assemble, Nat.toNat?_repr, ht]
  rw [formula, Holds.append, holds_declarations, holds_plain, links_iff, read]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun n hn => ⟨(h.1 n hn).2, Assignment.extend_holds (h.1 n hn).1⟩
  · intro p mem
    obtain ⟨t, ht, ok⟩ := h.2.2 p mem
    rw [value _ _ ht]
    exact ok
  · apply List.ext_getElem?
    intro i
    cases he : es[i]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp he
      rw [List.getElem?_eq_none (by simp [readings, ports, hi]), List.getElem?_eq_none (by rw [h.2.1]; exact hi)]
    | some edge =>
      obtain ⟨t, ht, _⟩ := h.2.2 (edge, i) (List.mem_zipIdx_iff_getElem?.mpr he)
      change ts[i]? = some t at ht
      simp [readings, ports, List.getElem?_zipIdx, he, ht, value _ _ ht]

theorem models_iff (ns es strict o ts) :
    (∃ a, Models ns es strict o a ts) ↔
    ∃ ρ, Holds strict o ρ (formula ns es) ∧ readings ρ es = ts := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨_, h.assemble⟩
  · rintro ⟨ρ, h, rfl⟩
    exact ⟨_, extract h⟩

#print axioms extract
#print axioms Models.assemble
#print axioms models_iff

end Essence.Wiring
