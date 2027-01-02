module

public import Essence.Constraints.Transfer

/-! The solver works with two flat lists. Observers see an ordered product of
    slots. A correspondence must preserve the grouping within each sort. -/

@[expose] public section

namespace Essence

inductive SlotRole where
  | operand (arity : PortVariadicity)
  | result (arity : PortVariadicity)
  | property (key : String) (required : Bool) (defaultVal : Option Term)
      (subdivides : List Nat) (annotations : List (PortSide × Term))
  | region (arity : PortVariadicity) (kind : RegionKind) (singleBlock : Bool)
      (terminator : Option OpName)
  | successor (arity : PortVariadicity)
  deriving DecidableEq, Repr

structure SlotGroup (T R : Type) where
  role : SlotRole
  terms : List T
  ranges : List R

namespace SlotGroup

abbrev Bindings := SlotGroup VarId VarId

def shape (g : Bindings) := (g.role, g.terms.length, g.ranges.length)

def read (ρ : Env) (g : Bindings) : SlotGroup Term (List Term) :=
  ⟨g.role, g.terms.map ρ.tVal, g.ranges.map ρ.rVal⟩

/-- Decode a common suffix even when the preceding ports were remapped.
    Each range value stays intact, including empty and variadic groups. -/
theorem decode {xs ys : List Bindings} {ρ σ : Env} {ts us : List Term} {rs vs : List (List Term)}
    (layout : xs.map shape = ys.map shape)
    (t : ts ++ (xs.flatMap terms).map ρ.tVal = us ++ (ys.flatMap terms).map σ.tVal)
    (r : rs ++ (xs.flatMap ranges).map ρ.rVal = vs ++ (ys.flatMap ranges).map σ.rVal) :
    ts = us ∧ rs = vs ∧ xs.map (read ρ) = ys.map (read σ) := by
  have len (f : SlotRole × Nat × Nat → Nat) :=
    congrArg (fun zs => (zs.map f).sum) layout
  obtain ⟨ht, t'⟩ := List.append_inj' t (by
    simpa only [List.length_map, List.length_flatMap, List.map_map, Function.comp_def, shape]
      using len (·.2.1))
  obtain ⟨hr, r'⟩ := List.append_inj' r (by
    simpa only [List.length_map, List.length_flatMap, List.map_map, Function.comp_def, shape]
      using len (·.2.2))
  refine ⟨ht, hr, ?_⟩
  clear ht hr len t r
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at layout
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, shape, Prod.mk.injEq] at layout
      simp only [List.flatMap_cons, List.map_append] at t' r'
      obtain ⟨tx, ts⟩ := List.append_inj t' (by simpa only [List.length_map] using layout.1.2.1)
      obtain ⟨rx, rs⟩ := List.append_inj r' (by simpa only [List.length_map] using layout.1.2.2)
      simp only [List.map_cons, ih layout.2 ts rs, read, layout.1.1, tx, rx]

end SlotGroup

namespace OpSchema
open SlotGroup

def portGroups (s : OpSchema) : List Bindings :=
  let group (role : PortVariadicity → SlotRole) (p : PortSlot) : Bindings :=
    ⟨role p.variadicity, p.elemVar?.toList, [p.rangeVar]⟩
  s.operands.map (group .operand) ++ s.results.map (group .result)

/-- Keys participate in property lookup. Other slot names and local variables
    do not identify a position in the product. -/
def fixedGroups (s : OpSchema) : List Bindings :=
  let role (p : PropertySlot) := SlotRole.property p.name p.required p.defaultVal
    (s.mechanisms.segment.subdivisions.filterMap fun d => if d.field == p.name then some d.slot else none)
    (s.mechanisms.symbol.indexedFields.filterMap fun f =>
      if f.field == p.termVar then some (f.side, f.neutral) else none)
  s.properties.map (fun p => ⟨role p, p.variables, []⟩) ++
  s.regions.map (fun r => ⟨.region r.variadicity r.kind r.singleBlock r.implicitTerminator,
    [], [r.entryArgRange, r.yieldedRange]⟩) ++
  s.successors.map (fun x => ⟨.successor x.variadicity, [], [x.argRange]⟩)

private theorem singletons (xs : List α) (f : α → β) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

private theorem optional (xs : List α) (f : α → Option β) :
    xs.flatMap (fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

private theorem empty (xs : List α) : xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs <;> simp_all

/-- Recover all observations outside a port correspondence, with the same
    assignment for property payloads, types, region endpoints and symbol uses. -/
theorem fixed_read {a b : OpSchema} {uses : List SymbolUseSpec} {ps qs : List PortSlot} {ρ σ : Env}
    (layout : a.fixedGroups.map shape = b.fixedGroups.map shape)
    (eq : (a.contractOn uses ps).observe ρ = (b.contractOn uses qs).observe σ) :
    (ps.filterMap (·.elemVar?)).map ρ.tVal = (qs.filterMap (·.elemVar?)).map σ.tVal ∧
    (ps.map (·.rangeVar)).map ρ.rVal = (qs.map (·.rangeVar)).map σ.rVal ∧
    a.fixedGroups.map (read ρ) = b.fixedGroups.map (read σ) ∧
    ∀ v ∈ uses.filterMap (·.sigVar?), ρ.tVal v = σ.tVal v := by
  simp only [BoundaryContract.observe, contractOn, Prod.mk.injEq, List.map_append] at eq
  obtain ⟨t, use⟩ := List.append_inj' eq.1 (by simp only [List.length_map])
  obtain ⟨ht, hr, h⟩ := decode (ρ := ρ) (σ := σ) layout
    (ts := (ps.filterMap (·.elemVar?)).map ρ.tVal) (us := (qs.filterMap (·.elemVar?)).map σ.tVal)
    (rs := (ps.map (·.rangeVar)).map ρ.rVal) (vs := (qs.map (·.rangeVar)).map σ.rVal)
    (by simpa only [fixedGroups, List.flatMap_append, List.flatMap_map, Function.comp_def,
        empty, List.append_nil] using t)
    (by simpa only [fixedGroups, List.flatMap_append, List.flatMap_map, Function.comp_def,
        empty, List.nil_append, singletons, List.map_append, List.append_assoc] using eq.2)
  exact ⟨ht, hr, h, List.map_inj_left.mp use⟩

def SignatureRefines (a b : OpSchema) : Prop :=
  b.mechanisms.symbol.symbolUses ⊆ a.mechanisms.symbol.symbolUses ∧
  a.formula.Transfers b.formula (fun ρ σ =>
    a.portGroups.map (read ρ) = b.portGroups.map (read σ) ∧
    a.fixedGroups.map (read ρ) = b.fixedGroups.map (read σ) ∧
    ∀ v ∈ b.mechanisms.symbol.symbolUses.filterMap (·.sigVar?), ρ.tVal v = σ.tVal v) id

theorem signatureRefines_of_entails {a b : OpSchema}
    (ports : a.portGroups.map shape = b.portGroups.map shape)
    (fixed : a.fixedGroups.map shape = b.fixedGroups.map shape)
    (sub : b.mechanisms.symbol.symbolUses ⊆ a.mechanisms.symbol.symbolUses)
    (h : (a.contractOn b.mechanisms.symbol.symbolUses).Entails b.contract) :
    a.SignatureRefines b := by
  refine ⟨sub, fun ρ => ?_⟩
  obtain ⟨σ, eq, ok⟩ := h ρ
  obtain ⟨t, r, fields⟩ := fixed_read fixed eq
  refine ⟨σ, ⟨?_, fields⟩, ok⟩
  apply (decode (ρ := ρ) (σ := σ) (ts := []) (us := []) (rs := []) (vs := []) ports ?_ ?_).2.2
  · simpa only [portGroups, List.flatMap_append, List.flatMap_map, Function.comp_def,
      optional, List.nil_append, List.filterMap_append] using t
  · simpa only [portGroups, List.flatMap_append, List.flatMap_map, Function.comp_def,
      singletons, List.nil_append, List.map_append] using r

theorem SignatureRefines.refl (a : OpSchema) : a.SignatureRefines a :=
  ⟨List.Subset.refl _, fun ρ => ⟨ρ, ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ => ⟨id, id⟩⟩⟩

theorem SignatureRefines.trans {a b c : OpSchema} (ab : a.SignatureRefines b)
    (bc : b.SignatureRefines c) : a.SignatureRefines c :=
  ⟨bc.1.trans ab.1, ab.2.comp bc.2 fun _ _ _ h k =>
    ⟨h.1.trans k.1, h.2.1.trans k.2.1,
     fun v hv => (h.2.2 v (List.filterMap_subset _ bc.1 hv)).trans (k.2.2 v hv)⟩⟩

#print axioms fixed_read
#print axioms signatureRefines_of_entails
#print axioms SignatureRefines.trans

end OpSchema
end Essence
