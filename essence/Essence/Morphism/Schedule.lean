module

public import Essence.Morphism.Nodes
public import Mathlib.Data.List.Perm.Basic

/-! Choose a linear presentation of a free graph. A schedule witnesses SSA
    availability and fixes the subsequence without permission to move.
    It makes no claim about the execution semantics of a graph owner. -/

public section
namespace Essence.Schedule

def fixed (n : IRNode) : Bool :=
  !isNodeEffectivelyPure n

def ready (available : List ValueId) (n : IRNode) :=
  (collectFreeCapturesNodes [] [n]).all available.contains

def Ordered (available : List ValueId) : List IRNode → Prop
  | [] => True
  | n :: ns => ready available n ∧ Ordered (nodeAllResults n ++ available) ns

def Realizes (available : List ValueId) (src dst : List IRNode) : Prop :=
  src.Perm dst ∧ src.filter fixed = dst.filter fixed ∧ Ordered available dst

/-- Select the first ready node that can pass the skipped prefix. -/
private def pick (available : List ValueId) (blocked : Bool) :
    List IRNode → Option (IRNode × List IRNode)
  | [] => none
  | n :: ns =>
    if ready available n && !(blocked && fixed n) then some (n, ns)
    else (pick available (blocked || fixed n) ns).map fun (x, xs) => (x, n :: xs)

private theorem pick_sound {available blocked ns n rest}
    (h : pick available blocked ns = some (n, rest)) :
    ready available n ∧ (blocked → fixed n = false) ∧ ns.Perm (n :: rest) ∧
      ns.filter fixed = (n :: rest).filter fixed := by
  induction ns generalizing blocked rest with
  | nil => contradiction
  | cons a as ih =>
    rw [pick] at h
    split at h
    · rename_i cond
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at cond
      exact ⟨cond.1, cond.2, .refl _, rfl⟩
    · obtain ⟨⟨x, xs⟩, pick', eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨r, b, p, f⟩ := ih pick'
      refine ⟨r, fun h => b (by simp [h]), (p.cons a).trans (.swap ..), ?_⟩
      cases ha : fixed a
      · simp [List.filter_cons, ha, f]
      · simp [ha, f, b (by simp [ha])]

private def loop : Nat → List ValueId → List IRNode → Option (List IRNode)
  | 0, _, [] => some []
  | 0, _, _ :: _ => none
  | k + 1, available, ns => do
    let (n, rest) ← pick available false ns
    return n :: (← loop k (nodeAllResults n ++ available) rest)

def linearize (available : List ValueId) (ns : List IRNode) := loop ns.length available ns

private theorem loop_sound {k available ns out}
    (h : loop k available ns = some out) : Realizes available ns out := by
  induction k generalizing available ns out with
  | zero =>
    cases ns <;> simp [loop] at h
    subst out
    exact ⟨.refl _, rfl, trivial⟩
  | succ k ih =>
    simp only [loop, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨n, rest⟩, selected, tail, found, rfl⟩ := h
    obtain ⟨r, _, p, f⟩ := pick_sound selected
    obtain ⟨q, g, order⟩ := ih found
    exact ⟨p.trans (q.cons n), by simp [f, g, List.filter_cons], r, order⟩

theorem linearize_sound {args ns out} (h : linearize args ns = some out) :
    Realizes args ns out := loop_sound h

private theorem pick_exists {args x} (ok : ready args x) {ns blocked} (mem : x ∈ ns)
    (first : fixed x → blocked = false ∧ (ns.filter fixed).head? = some x) :
    (pick args blocked ns).isSome := by
  induction ns generalizing blocked with
  | nil => contradiction
  | cons a as ih =>
    rw [pick]
    split
    · rfl
    · rename_i skip
      have ne : a ≠ x := by
        rintro rfl
        cases h : fixed a <;> simp_all
      simp only [Option.isSome_map]
      apply ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
      intro pin
      have ⟨b, head⟩ := first pin
      cases h : fixed a <;> simp_all

private theorem ready_mono {a b x} (sub : a ⊆ b) (ok : ready a x) : ready b x := by
  simp only [ready, List.all_eq_true, List.contains_iff_mem] at *
  exact fun v hv => sub (ok v hv)

private theorem extend {a b : List ValueId} (s : a ⊆ b) (xs : List ValueId) :
    xs ++ a ⊆ xs ++ b := by
  intro v h
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun h => s h))

private theorem Ordered.mono {a b ns} (s : a ⊆ b) (ord : Ordered a ns) : Ordered b ns := by
  induction ns generalizing a b with
  | nil => trivial
  | cons _ _ ih => exact ⟨ready_mono s ord.1, ih (extend s _) ord.2⟩

/-- After any permissible first choice, every witness can supply a witness
    for the remainder. No equality test on operations is needed. -/
private theorem exchange {args x rest out}
    (mem : x ∈ out) (f : out.filter fixed = (x :: rest).filter fixed)
    (ord : Ordered args out) :
    ∃ ys, out.Perm (x :: ys) ∧ ys.filter fixed = rest.filter fixed ∧
      Ordered (nodeAllResults x ++ args) ys := by
  induction out generalizing args rest with
  | nil => contradiction
  | cons y ys ih =>
    by_cases same : y = x
    · subst y
      exact ⟨ys, .refl _, by cases h : fixed x <;> simpa [h] using f, ord.2⟩
    have later := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
    have rearrange : ∃ rs, ys.filter fixed = (x :: rs).filter fixed ∧
        (y :: rs).filter fixed = rest.filter fixed := by
      cases fy : fixed y
      · exact ⟨rest, by simpa [fy] using f, by simp [fy]⟩
      · cases fx : fixed x
        · exact ⟨ys, by simp [fx], by simpa [fx] using f⟩
        · simp [fy, fx, same] at f
    obtain ⟨rs, g, back⟩ := rearrange
    obtain ⟨zs, p, eq, ordered⟩ := ih later g ord.2
    refine ⟨y :: zs, (p.cons y).trans (.swap ..), by simpa [List.filter_cons, eq] using back,
      ready_mono (List.subset_append_right ..) ord.1, Ordered.mono ?_ ordered⟩
    intro v h
    simp only [List.mem_append] at *
    tauto

private theorem loop_complete {ns out args k} (len : ns.length = k)
    (ok : Realizes args ns out) : (loop k args ns).isSome := by
  induction k generalizing ns out args with
  | zero => simp at len; simp [len, loop]
  | succ k ih =>
    obtain ⟨perm, fixedEq, ord⟩ := ok
    cases out with
    | nil => simp [perm.length_eq] at len
    | cons a as =>
      obtain ⟨⟨n, rest⟩, found⟩ := Option.isSome_iff_exists.mp
        (pick_exists ord.1 (perm.mem_iff.mpr (List.mem_cons_self ..))
          (fun h => ⟨rfl, by simp [fixedEq, h]⟩))
      obtain ⟨_, _, p, f⟩ := pick_sound found
      have q := perm.symm.trans p
      obtain ⟨ys, q', g, next⟩ := exchange (q.mem_iff.mpr (List.mem_cons_self ..))
        (fixedEq.symm.trans f) ord
      have tail := ih (ns := rest) (by simpa [p.length_eq] using len)
        ⟨(q.symm.trans q').cons_inv, g.symm, next⟩
      obtain ⟨suffix, step⟩ := Option.isSome_iff_exists.mp tail
      simp [loop, found, step]

theorem linearize_iff (args ns) :
    (linearize args ns).isSome ↔ ∃ out, Realizes args ns out := by
  constructor
  · intro h
    obtain ⟨out, ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨out, linearize_sound ok⟩
  · rintro ⟨out, ok⟩
    exact loop_complete rfl ok

#print axioms linearize_sound
#print axioms linearize_iff

end Essence.Schedule
