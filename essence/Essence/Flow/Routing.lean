module

/-! Ordered transfers between points in an enclosing operation.
    Source zero is the operand tuple, followed by terminator operand tuples.
    Target zero is the result tuple, followed by region entry arguments. -/

@[expose] public section
namespace Essence

structure Endpoint where
  point : Nat
  indices : List Nat
  deriving DecidableEq, Repr

structure RegionTransfer where
  source : Endpoint
  target : Endpoint
  deriving DecidableEq, Repr

structure RoutingPlan where
  inputs : List Nat
  outputs : List Nat
  edges : List RegionTransfer
  exact : Bool
  deriving DecidableEq, Repr

/-- Plain graph declarations expose positional yields. An unavailable
    native query is different from an observed graph with no edges. -/
inductive RegionRouting where
  | positional
  | pending
  | observed (plan : RoutingPlan)
  | declared (plan : RoutingPlan)
  deriving DecidableEq, Repr

/-- Dependencies on method behavior are explicit. A local declaration
    is trusted only at the supplied partition. -/
def RegionRouting.plan? : RegionRouting → Option RoutingPlan
  | .observed p | .declared p => some p
  | _ => none

def RegionRouting.needsEvidence : RegionRouting → Bool
  | .pending | .observed _ => true
  | _ => false

/-- Prefix each variable-length tuple by its length for unambiguous oracle keys. -/
def RegionRouting.indices (r : RegionRouting) : List Nat :=
  let sized := fun xs : List Nat => xs.length :: xs
  let point := fun p : Endpoint => p.point :: sized p.indices
  match r.plan? with
  | none => []
  | some p =>
    p.exact.toNat :: sized p.inputs ++ sized p.outputs ++
      p.edges.flatMap fun e => point e.source ++ point e.target

variable {α β γ δ : Type}

namespace Endpoint

def valid (p : Endpoint) (sizes : List Nat) :=
  sizes[p.point]?.any fun n => p.indices.all (· < n)

def read (p : Endpoint) (points : List (List α)) : List α :=
  p.indices.filterMap fun i => (points[p.point]?.getD [])[i]?

theorem read_map (p : Endpoint) (f : α → β) (ps : List (List α)) :
    p.read (ps.map (List.map f)) = (p.read ps).map f := by
  simp only [read, List.getElem?_map, List.map_filterMap]
  cases ps[p.point]? <;> simp

theorem mem_read (p : Endpoint) (ps : List (List α)) {v : α} (h : v ∈ p.read ps) :
    v ∈ ps.flatten := by
  obtain ⟨i, _, found⟩ := List.mem_filterMap.mp h
  cases eq : ps[p.point]? with
  | none => simp [eq] at found
  | some xs =>
    exact List.mem_flatten.mpr ⟨xs, List.mem_of_getElem? eq,
      List.mem_of_getElem? (by simpa [eq] using found : xs[i]? = some v)⟩

theorem length_read (p : Endpoint) (ps : List (List α)) (h : p.valid (ps.map List.length)) :
    (p.read ps).length = p.indices.length := by
  simp only [valid, List.getElem?_map] at h
  cases eq : ps[p.point]? with
  | none => simp [eq] at h
  | some xs =>
    simp [eq, List.all_eq_true] at h
    simp only [read, eq, Option.getD_some]
    generalize p.indices = indices at h ⊢
    induction indices with
    | nil => rfl
    | cons i is ih =>
      rw [List.filterMap_cons, List.getElem?_eq_getElem (h i (by simp))]
      exact congrArg Nat.succ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end Endpoint

structure TransferTable (α β : Type) where
  inputs : List (List α)
  outputs : List (List β)

def TransferTable.map (f : α → γ) (g : β → δ) (t : TransferTable α β) : TransferTable γ δ :=
  ⟨t.inputs.map (List.map f), t.outputs.map (List.map g)⟩

def RegionTransfer.read (r : RegionTransfer) (t : TransferTable α β) :=
  (r.target.read t.outputs).zip (r.source.read t.inputs)

def RoutingPlan.valid (p : RoutingPlan) :=
  p.edges.all fun r => r.source.valid p.inputs && r.target.valid p.outputs &&
    r.source.indices.length == r.target.indices.length

def RoutingPlan.fits (p : RoutingPlan) (t : TransferTable α β) :=
  p.valid && p.inputs == t.inputs.map List.length && p.outputs == t.outputs.map List.length

theorem RoutingPlan.edge_length {p : RoutingPlan} {t : TransferTable α β} (ok : p.fits t)
    {r : RegionTransfer} (mem : r ∈ p.edges) :
    (r.read t).length = r.source.indices.length := by
  simp only [fits, valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨hs, hd⟩, same⟩ := ok.1.1 r mem
  rw [ok.1.2] at hs
  rw [ok.2] at hd
  simp [RegionTransfer.read, Endpoint.length_read _ _ hs, Endpoint.length_read _ _ hd, same]

/-- Backward incidence. Each target may obtain its value from any of its
    incoming edges. Unknown routing retains all potential origins. -/
def RegionRouting.origins (r : RegionRouting) (t : TransferTable α β) : List (β × α) :=
  match r with
  | .positional => t.inputs.tail.flatMap fun xs => (t.outputs.headD []).zip xs
  | .pending => t.outputs.flatten.flatMap fun y => t.inputs.flatten.map (y, ·)
  | .observed p | .declared p => p.edges.flatMap (·.read t)

theorem RegionRouting.origins_map (r : RegionRouting) (t : TransferTable α β)
    (f : α → γ) (g : β → δ) :
    r.origins (t.map f g) = (r.origins t).map (Prod.map g f) := by
  cases r with
  | positional =>
    cases t with
    | mk xs ys =>
      cases xs <;> cases ys <;> simp [origins, TransferTable.map,
        List.flatMap_map, List.map_flatMap, List.zip_map]
  | pending =>
    simp [origins, TransferTable.map, ← List.map_flatten, List.flatMap_map, List.map_flatMap,
      Function.comp_def]
  | observed p | declared p =>
    simp [origins, RegionTransfer.read, TransferTable.map, Endpoint.read_map, List.zip_map,
      List.map_flatMap]

theorem RegionRouting.destination (r : RegionRouting) (t : TransferTable α β) {x y}
    (h : (y, x) ∈ r.origins t) : y ∈ t.outputs.flatten := by
  cases r with
  | positional =>
    obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp h
    have hy := (List.of_mem_zip mem).1
    cases eq : t.outputs <;> simp [eq] at hy ⊢
    exact Or.inl hy
  | pending =>
    obtain ⟨v, hv, row⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, eq⟩ := List.mem_map.mp row
    cases eq
    exact hv
  | observed p | declared p =>
    obtain ⟨a, _, mem⟩ := List.mem_flatMap.mp h
    exact a.target.mem_read t.outputs (List.of_mem_zip mem).1

abbrev FlowBindings (α β : Type) := Option (List β) × List (List α)

def TransferTable.ofBindings (operands : List α) (results : List β)
    (regions : List (FlowBindings α β)) : TransferTable α β :=
  ⟨operands :: regions.flatMap Prod.snd, results :: regions.map (fun r => r.1.getD [])⟩

theorem TransferTable.ofBindings_map (f : α → γ) (g : β → δ)
    (ins : List α) (outs : List β) (rs : List (FlowBindings α β)) :
    ofBindings (ins.map f) (outs.map g)
      (rs.map fun r => (r.1.map (List.map g), r.2.map (List.map f))) =
        (ofBindings ins outs rs).map f g := by
  have arg (a : Option (List β)) :
      (a.map (List.map g)).getD [] = (a.getD []).map g := by cases a <;> rfl
  simp [ofBindings, map, List.flatMap_map, List.map_flatMap, Function.comp_def, arg]

def RegionRouting.valid (r : RegionRouting) (t : TransferTable α β) : Bool :=
  match r with
  | .observed p | .declared p => p.fits t
  | _ => true

theorem RegionRouting.valid_map (r : RegionRouting) (t : TransferTable α β)
    (f : α → γ) (g : β → δ) : r.valid (t.map f g) = r.valid t := by
  cases r <;> simp [valid, RoutingPlan.fits, TransferTable.map, Function.comp_def]

#print axioms RoutingPlan.edge_length
#print axioms RegionRouting.origins_map
#print axioms RegionRouting.destination

end Essence
