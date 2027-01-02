module

public import Essence.IR.Slots
public import Essence.Property

/-! Transport boundary targets through a partial change of names. An
    unlinked slot stays unlinked. A lost target fails the whole mapping. -/

@[expose] public section

namespace Essence

namespace Binding

variable {K A B C : Type}

def transport (f : A → Option B) : List (K × Option A) → Option (List (K × Option B))
  | [] => some []
  | (k, none) :: xs => (transport f xs).map ((k, none) :: ·)
  | (k, some a) :: xs => do
    let b ← f a
    return (k, some b) :: (← transport f xs)

theorem transport_comp (f : A → Option B) (g : B → Option C) (xs : List (K × Option A)) :
    (transport f xs).bind (transport g) = transport (fun a => (f a).bind g) xs := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    rcases entry with ⟨k, _ | a⟩
    · cases h : transport f xs <;> simp [transport, ← ih, h]
    · cases ha : f a with
      | none => simp [transport, ha]
      | some b =>
        cases h : transport f xs <;> cases hb : g b <;> simp [transport, ← ih, ha, h, hb]

theorem transport_keys (f : A → Option B) {xs : List (K × Option A)} {ys}
    (h : transport f xs = some ys) : ys.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing ys with
  | nil => simp [transport] at h; subst ys; rfl
  | cons entry xs ih =>
    rcases entry with ⟨k, _ | a⟩
    · obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih ok]
    · cases ha : f a <;> cases hx : transport f xs <;> simp [transport, ha, hx] at h
      subst ys
      simp [ih hx]

theorem transport_congr {f g : A → Option B} (xs : List (K × Option A))
    (h : ∀ k a, (k, some a) ∈ xs → f a = g a) : transport f xs = transport g xs := by
  induction xs with
  | nil => rfl
  | cons entry xs ih =>
    have tail := ih fun k a ha => h k a (List.mem_cons_of_mem _ ha)
    rcases entry with ⟨k, _ | a⟩
    · rw [transport, transport, tail]
    · rw [transport, transport, tail, h k a List.mem_cons_self]

end Binding

abbrev PropertyLinks := List (PropertySlot × Option (NodeId × String))

namespace PropertyLinks

def exposed (host : PropertyLinks) (site : NodeId) (p : PropertySlot) : Bool :=
  host.any fun (_, target) => target.any fun (owner, field) =>
    owner == site && p.matchesField field

/-- Resolve by the declared field or its variable. Keep the original target
    spelling, which is known to be unambiguous inside the definition. -/
def through (links : PropertyLinks) (site pfx : NodeId) (target : NodeId × String) :
    Option (NodeId × String) := do
  if target.1 != site then return target
  let [(_, some (owner, key))] := links.filter (fun p => p.1.matchesField target.2)
    | none
  return (pfx ++ "_" ++ owner, key)

theorem untouched (links : PropertyLinks) (site pfx : NodeId) (target : NodeId × String)
    (other : target.1 ≠ site) : through links site pfx target = some target := by
  simp [through, other]

/-- Restricting the specialized definition to public fields cannot change
    any address observable by this host, even when several slots alias. -/
theorem through_exposed (host links : PropertyLinks) (site pfx : NodeId) :
    Binding.transport (through (links.filter fun p => host.exposed site p.1) site pfx) host =
      Binding.transport (through links site pfx) host := by
  apply Binding.transport_congr
  rintro slot ⟨owner, key⟩ mem
  by_cases same : owner = site
  · subst owner
    have keep (p : PropertySlot) (h : p.matchesField key) : host.exposed site p = true := by
      exact List.any_eq_true.mpr ⟨(slot, some (site, key)), mem, by simp [h]⟩
    have eq : ((links.filter fun p => host.exposed site p.1).filter
        (fun p => p.1.matchesField key)) = links.filter (fun p => p.1.matchesField key) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      cases k : p.1.matchesField key <;> simp [keep, k]
    simp only [through, eq]
  · exact (untouched _ _ _ _ same).trans (untouched _ _ _ _ same).symm

end PropertyLinks

#print axioms Binding.transport_comp
#print axioms Binding.transport_keys
#print axioms PropertyLinks.untouched
#print axioms PropertyLinks.through_exposed

end Essence
