module

public import Essence.Morphism.Transform
public import Essence.IR.Indexed

/-! Transport annotations along the same ordered images as a signature.
    Only a neutral annotation has an automatic image at a split or deletion. -/

@[expose] public section

namespace Essence.IndexedField

def expand (ws : List Nat) (xs : List α) :=
  (ws.zip xs).flatMap fun (w, x) => List.replicate w x

def Supported [DecidableEq α] (empty : α) (ws : List Nat) (xs : List α) : Prop :=
  ws.length = xs.length ∧ ∀ p ∈ ws.zip xs, p.1 = 1 ∨ p.2 = empty

theorem expand_length {xs : List α} {ws} (same : List.length ws = xs.length) :
    (expand ws xs).length = ws.sum := by
  induction ws generalizing xs with
  | nil => simp [expand]
  | cons w ws ih =>
    cases xs <;> simp_all [expand]

theorem expand_slice (ws : List Nat) (xs : List α) (i : Nat) {w x}
    (width : ws[i]? = some w) (value : xs[i]? = some x) :
    ((expand ws xs).drop (ws.take i).sum).take w = List.replicate w x := by
  induction i generalizing ws xs with
  | zero =>
    cases ws <;> cases xs <;> simp_all [expand]
  | succ i ih =>
    cases ws with
    | nil => contradiction
    | cons u us =>
      cases xs with
      | nil => contradiction
      | cons y ys =>
        have tail := ih us ys width value
        rw [show expand (u :: us) (y :: ys) = List.replicate u y ++ expand us ys by rfl]
        simp only [List.take_succ_cons, List.sum_cons, ← List.drop_drop]
        rw [show (List.replicate u y ++ expand us ys).drop u = expand us ys by simp]
        exact tail

theorem nonempty_preserved [DecidableEq α] {empty : α} {ws xs} (safe : Supported empty ws xs) :
    (expand ws xs).filter (· != empty) = xs.filter (· != empty) := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp_all [Supported, expand]
  | cons w ws ih =>
    cases xs with
    | nil => simp [Supported] at safe
    | cons x xs =>
      simp only [Supported, List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.forall_mem_cons] at safe
      have rest := ih ⟨safe.1, safe.2.2⟩
      rw [show expand (w :: ws) (x :: xs) = List.replicate w x ++ expand ws xs by rfl]
      rcases safe.2.1 with rfl | rfl <;> simp [List.filter_cons, rest]

structure Issue where
  field : String
  reason : String

def transport (f : IndexedField) (ws : List Nat) (n : IRNode) :
    Except Issue (String × Option Term) := do
  let some p := f.slot n.schema | throw ⟨f.field.spelling, "unbound indexed field"⟩
  let some t := p.payload n.propTerms | return (p.name, none)
  let .list xs := t | throw ⟨p.name, "expected a list of annotations"⟩
  unless ws.length == xs.length do throw ⟨p.name, "annotation count disagrees with signature"⟩
  match (ws.zip xs).find? (fun (w, x) => w != 1 && x != f.neutral) with
  | some (w, x) =>
    throw ⟨p.name, s!"position {(ws.zip xs).idxOf (w,x)} needs a transfer rule for {w} targets"⟩
  | none => return (p.name, some (.list (expand ws xs)))

theorem transport_sound {f : IndexedField} {ws n name value}
    (ok : f.transport ws n = .ok (name, some value)) :
    ∃ p xs, f.slot n.schema = some p ∧ p.payload n.propTerms = some (.list xs) ∧
      Supported f.neutral ws xs ∧ value = .list (expand ws xs) := by
  simp only [transport, bind, pure, Except.bind, Except.pure] at ok
  iterate 5 split at ok <;> try contradiction
  rename_i clean
  cases ok
  refine ⟨_, _, by assumption, by assumption, ⟨beq_iff_eq.mp (by assumption), ?_⟩, rfl⟩
  rintro ⟨w, x⟩ mem
  have h := List.find?_eq_none.mp clean (w,x) mem
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  by_cases yes : w = 1
  · exact .inl yes
  · exact .inr (Classical.byContradiction fun no => h ⟨yes,no⟩)
  all_goals cases ok

def update (widths : PortSide → List Nat) (n : IRNode) :=
  n.schema.mechanisms.symbol.indexedFields.foldl (fun node f =>
    match f.transport (widths f.side) n with
    | .ok (key, some value) => setNodeProp node key value
    | _ => node) n

def issues (widths : PortSide → List Nat) (n : IRNode) :=
  n.schema.mechanisms.symbol.indexedFields.filterMap fun f =>
    match f.transport (widths f.side) n with
    | .error e => some e
    | _ => none

def preserved (widths : PortSide → List Nat) (n out : IRNode) : Bool :=
  let fields := n.schema.mechanisms.symbol.indexedFields
  fields == out.schema.mechanisms.symbol.indexedFields && fields.all fun f =>
    match f.transport (widths f.side) n, f.slot out.schema with
    | .ok (_, value), some slot => slot.payload out.propTerms == value
    | _, _ => false

theorem preserved_sound {widths n out} (ok : preserved widths n out)
    {f : IndexedField} (role : f ∈ n.schema.mechanisms.symbol.indexedFields)
    {p xs} (atSource : f.slot n.schema = some p) (values : p.payload n.propTerms = some (.list xs)) :
    let ws := widths f.side
    Supported f.neutral ws xs ∧ ∃ q, f.slot out.schema = some q ∧
      q.payload out.propTerms = some (.list (expand ws xs)) := by
  simp only [preserved, Bool.and_eq_true] at ok
  have done := List.all_eq_true.mp ok.2 f role
  cases h : f.transport (widths f.side) n with
  | error e => simp [h] at done
  | ok pair =>
    rcases pair with ⟨key, _ | value⟩
    · simp only [transport, atSource, values, pure, Except.pure] at h
      split at h <;> try contradiction
      split at h <;> cases h
    · obtain ⟨_, _, found, given, ready, rfl⟩ := transport_sound h
      rw [atSource] at found
      cases found
      rw [values] at given
      cases given
      refine ⟨ready, ?_⟩
      cases e : f.slot out.schema <;> simp [h, e] at done ⊢
      exact done

def owners (widths : PortSide → List Nat) (a b : Option IRNode) :=
  match a, b with
  | none, none => true
  | some n, some out => preserved widths n out
  | _, _ => false

#print axioms expand_length
#print axioms expand_slice
#print axioms nonempty_preserved
#print axioms transport_sound
#print axioms preserved_sound

end Essence.IndexedField
