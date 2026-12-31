module

public import Essence.Term.Value
public import Essence.Term.Rows

/-! Ordered comparisons on actual values. Each projection records a partial
    tuple. Missing tuples and dynamic dimensions impose no equality. -/

@[expose] public section

namespace Essence

structure ShapedLayout where
  dialect : DialectName
  name : CtorName
  fields : List String
  deriving DecidableEq, Repr

def builtinLayouts : List ShapedLayout :=
  [⟨"builtin", "shape", ["dims"]⟩, ⟨"builtin", "unranked", []⟩,
   ⟨"builtin", "tensor", ["shape", "element", "encoding"]⟩,
   ⟨"builtin", "memref", ["shape", "element", "layout", "space"]⟩,
   ⟨"builtin", "vector", ["dims", "scalable", "element"]⟩]

inductive Aspect where
  | exact
  | fieldOrSelf (field : String)
  | whenSet (field : String)
  | shaped
  | scalable
  | rank
  | dimensions
  deriving DecidableEq, Repr

inductive ComparisonScope where
  | pairs
  | first
  deriving DecidableEq, Repr

structure GroupRelation where
  scope : ComparisonScope
  aspects : List Aspect
  layouts : List ShapedLayout := builtinLayouts
  /-- Ordered group indices per column. Empty means a single flat comparison. -/
  columns : List (List Nat) := []
  deriving DecidableEq, Repr

namespace GroupRelation

abbrev Fields := List (String × Term)

def fields (layouts : List ShapedLayout) : Term → Option Fields
  | .ctor d n ps =>
    (layouts.find? fun l => l.dialect == d && l.name == n).map fun l => l.fields.zip ps
  | _ => none

def dimensions (fs : Fields) : Option (List Term) :=
  match fs.lookup "shape", fs.lookup "dims" with
  | some (.ctor "builtin" "shape" [.list ds]), _ | _, some (.list ds) => some ds
  | _, _ => none

def scalable (fs : Fields) : Bool :=
  match fs.lookup "scalable" with
  | some (.list flags) => flags.contains (.atom (.bool true))
  | _ => false

def read (t : Term) (fs : Option Fields) : Aspect → Option (List Term)
  | .exact => some [.list [t]]
  | .fieldOrSelf k => some [.list [(fs.bind (·.lookup k)).getD t]]
  | .whenSet k => ((fs.bind (·.lookup k)).filter (· != Term.unitAttr)).map fun v => [.list [v]]
  | .shaped => some [.atom (.bool fs.isSome)]
  | .scalable => some [.atom (.bool (fs.any scalable))]
  | .rank => (fs.bind dimensions).map fun ds => [Term.intAtom ds.length]
  | .dimensions => fs.bind dimensions

def agrees : Option (List Term) → Option (List Term) → Bool
  | some xs, some ys => compatDimList xs ys
  | _, _ => true

def test (p : GroupRelation) (a b : Term) : Bool :=
  let x := fields p.layouts a
  let y := fields p.layouts b
  p.aspects.all fun k =>
    let u := read a x k
    let v := read b y k
    match k with
    | .whenSet _ => u.isNone || u == v
    | _ => agrees u v

def check (p : GroupRelation) (ts : List Term) : Bool :=
  match p.scope, ts with
  | _, [] => true
  | .first, t :: rest => rest.all (p.test t)
  | .pairs, t :: rest => decide ((t :: rest).Pairwise (fun x y => p.test x y = true))

def checkGroups (p : GroupRelation) (groups : List (List Term)) : Bool :=
  (Rows.make p.columns groups).any (·.all p.check)

theorem checkGroups_flat (p : GroupRelation) (h : p.columns = []) (gs : List (List Term)) :
    p.checkGroups gs = p.check gs.flatten := by simp [checkGroups, Rows.make, h]

end GroupRelation

def compatShapeTerm (a b : Term) : Bool :=
  GroupRelation.test { scope := .first, aspects := [.shaped, .dimensions] } a b

/-- An ordered sum of single terms and whole groups. Keep repeated reads. -/
inductive BindingRef where
  | term (v : VarId)
  | range (r : VarId)
  deriving DecidableEq, Repr

namespace BindingRef

def term? : BindingRef → Option VarId
  | .term v => some v
  | _ => none

def range? : BindingRef → Option VarId
  | .range r => some r
  | _ => none

def rename (t r : VarId → VarId) : BindingRef → BindingRef
  | .term v => .term (t v)
  | .range v => .range (r v)

def values (t : VarId → Term) (r : VarId → List Term) : BindingRef → List Term
  | .term v => [t v]
  | .range v => r v

theorem rename_values (xs : List BindingRef) (t r) (f g : VarId → VarId) :
    (xs.map (rename f g)).map (values t r) = xs.map (values (t ∘ f) (r ∘ g)) := by
  rw [List.map_map]
  congr 1
  funext b
  cases b <;> rfl

theorem values_congr (xs : List BindingRef) {t u r s}
    (ht : ∀ v ∈ xs.filterMap term?, t v = u v)
    (hr : ∀ v ∈ xs.filterMap range?, r v = s v) :
    xs.map (values t r) = xs.map (values u s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have sub : xs ⊆ x :: xs := fun _ h => List.mem_cons_of_mem _ h
    rw [List.map_cons, List.map_cons, ih
      (fun _ hv => ht _ (List.filterMap_subset _ sub hv))
      (fun _ hv => hr _ (List.filterMap_subset _ sub hv))]
    cases x with
    | term v => simp only [values, ht v (by simp [term?])]
    | range v => simp only [values, hr v (by simp [range?])]

end BindingRef

end Essence
