module

public import Essence.Term
public import Essence.Verdict

public section

/-! Static interface and effective layout requirements at a graph use site. -/

namespace Essence

/-- Generic open `DialectInterface` / `DialectExtension` registry parameterized over any
    interface model type `M` (generalizing `ShapedTypeRegistry` to arbitrary MLIR interfaces). -/
structure InterfaceRegistry (M : Type) where
  entries : List ((DialectName × CtorName) × M)
  deriving Repr

def InterfaceRegistry.empty {M : Type} : InterfaceRegistry M := ⟨[]⟩

def InterfaceRegistry.registerExtension {M : Type} (reg : InterfaceRegistry M)
    (d : DialectName) (n : CtorName) (model : M) : InterfaceRegistry M :=
  ⟨((d, n), model) :: reg.entries⟩

def InterfaceRegistry.lookup? {M : Type} (reg : InterfaceRegistry M)
    (d : DialectName) (n : CtorName) : Option M :=
  (reg.entries.find? (fun kv => kv.1.1 == d && kv.1.2 == n)).map (·.2)

/-- **Theorem (`DialectExtension` Non-Interference)**:
    Attaching an external interface model to `(d₁, n₁)` preserves all existing interface
    implementations for every distinct `(d₂, n₂)`. -/
theorem interfaceRegistry_register_preserves_other {M : Type} (reg : InterfaceRegistry M)
    (d₁ n₁ d₂ n₂ : String) (model : M)
    (hne : (d₁ == d₂ && n₁ == n₂) = false) :
    (reg.registerExtension d₁ n₁ model).lookup? d₂ n₂ = reg.lookup? d₂ n₂ := by
  simp [InterfaceRegistry.registerExtension, InterfaceRegistry.lookup?, hne]

/-- MLIR `DataLayoutSpecInterface` (`dlti.dl_spec`) entry for a type key. -/
structure DataLayoutEntry where
  typeKey            : Term
  sizeInBits         : Nat
  abiAlignment       : Nat
  preferredAlignment : Nat
  deriving DecidableEq, Repr

def DataLayoutEntry.isValid (e : DataLayoutEntry) : Bool :=
  decide (0 < e.abiAlignment) && decide (e.abiAlignment ≤ e.preferredAlignment)

structure DataLayoutSpec where
  entries : List DataLayoutEntry
  deriving DecidableEq, Repr

def DataLayoutSpec.isValid (dl : DataLayoutSpec) : Bool :=
  dl.entries.all DataLayoutEntry.isValid

def DataLayoutSpec.lookup? (dl : DataLayoutSpec) (ty : Term) : Option DataLayoutEntry :=
  dl.entries.find? (fun e => e.typeKey == ty)

/-- **Theorem (`DataLayout` Alignment Well-Formedness)**:
    In any valid `DataLayoutSpec`, every looked-up entry has strictly positive `abiAlignment`
    and `abiAlignment ≤ preferredAlignment`. -/
theorem dataLayout_valid_alignment_le (dl : DataLayoutSpec) (ty : Term) (e : DataLayoutEntry)
    (hvalid : dl.isValid = true)
    (hfind : dl.lookup? ty = some e) :
    0 < e.abiAlignment ∧ e.abiAlignment ≤ e.preferredAlignment := by
  unfold DataLayoutSpec.isValid at hvalid
  simp only [List.all_eq_true] at hvalid
  unfold DataLayoutSpec.lookup? at hfind
  have hmem : e ∈ dl.entries := List.mem_of_find?_eq_some hfind
  have he := hvalid e hmem
  unfold DataLayoutEntry.isValid at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact he

/-- Method names record declaration evidence only. Instance predicates stay in Formula. -/
structure InterfaceDecl where
  id : String
  methods : List String := []
  deriving DecidableEq, Repr

inductive ModelSource where
  | declared | attached | fallback | promise
  deriving DecidableEq, Repr

abbrev OpInterfaces := InterfaceRegistry (ModelSource × InterfaceDecl)

/-- One registry per context. A promise blocks fallback until a direct model
    is provided. Missing positive evidence leaves the lookup open. -/
def OpInterfaces.modelsFor (reg : OpInterfaces) (d n id : String) : List InterfaceDecl :=
  let matchesId := reg.entries.filter fun ((a, b), _, m) => a == d && b == n && m.id == id
  let tier := fun k => matchesId.filterMap fun (_, src, m) => if src == k then some m else none
  let direct := tier .declared
  let attached := tier .attached
  if !direct.isEmpty then direct else if !attached.isEmpty then attached
  else if (tier .promise).isEmpty then tier .fallback else []

def OpInterfaces.resolve (reg : OpInterfaces) (d n id : String) (method : Option String) : Verdict :=
  Verdict.agree ((reg.modelsFor d n id).map fun m =>
    if method.all m.methods.contains then .accept else .unknown)

theorem OpInterfaces.method_accept_iff (reg : OpInterfaces) (d n id method : String) :
    reg.resolve d n id (some method) = .accept ↔
    reg.modelsFor d n id ≠ [] ∧ ∀ m ∈ reg.modelsFor d n id, method ∈ m.methods := by
  simp [resolve, Verdict.agree_accept_iff, Option.all]

theorem OpInterfaces.register_other (reg : OpInterfaces) (d n id a b : String)
    (src : ModelSource) (m : InterfaceDecl) (method : Option String)
    (other : a ≠ d ∨ b ≠ n ∨ m.id ≠ id) :
    OpInterfaces.resolve (reg.registerExtension a b (src, m)) d n id method =
      reg.resolve d n id method := by
  have diff : (a == d && b == n && m.id == id) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    grind
  have same : OpInterfaces.modelsFor (reg.registerExtension a b (src, m)) d n id =
      reg.modelsFor d n id := by
    unfold modelsFor InterfaceRegistry.registerExtension
    simp only [List.filter_cons, diff, Bool.false_eq_true, ↓reduceIte]
  unfold resolve
  rw [same]

/-- One effective layout per explicit outer-to-inner path. Combining raw
    specifications and running layout hooks require separate evidence. -/
structure UseEnvironment where
  interfaces : OpInterfaces := .empty
  layouts : List (List String × DataLayoutSpec) := []
  deriving Repr

inductive EnvironmentUse where
  | interface (dialect name id : String) (method : Option String)
  | layout (expected : DataLayoutEntry) (scopes : List (Option String))
  deriving DecidableEq, Repr

namespace EnvironmentUse

def under (scope : Option String) : EnvironmentUse → EnvironmentUse
  | .layout e path => .layout e (scope :: path)
  | q => q

/-- A missing scope key cannot select the ambient layout. Conflicting
    evidence never depends on registration or entry order. -/
def resolve (env : UseEnvironment) : EnvironmentUse → Verdict
  | .interface d n id m => env.interfaces.resolve d n id m
  | .layout e path =>
    match path.mapM id with
    | none => .unknown
    | some keys =>
      let specs := env.layouts.filterMap fun (k, s) => if k == keys then some s else none
      Verdict.agree (specs.map fun s =>
        if !s.isValid then .unknown else
        let entries := s.entries.filter (·.typeKey == e.typeKey)
        match entries.eraseDups with
        | [v] => Verdict.ofBool (v == e)
        | _ => .unknown)

theorem unresolved_scope (env : UseEnvironment) (e : DataLayoutEntry) (path : List (Option String)) :
    resolve env (.layout e (none :: path)) = .unknown := by
  rfl

end EnvironmentUse

def UseEnvironment.check (env : UseEnvironment) (uses : List EnvironmentUse) :=
  Verdict.all (uses.map (EnvironmentUse.resolve env))

/-- Missing evidence cannot refute a lookup. -/
@[simp] theorem UseEnvironment.empty_not_rejected (qs : List EnvironmentUse) :
    ({} : UseEnvironment).check qs ≠ .reject := by
  simp only [ne_eq, check, Verdict.all_reject_iff, List.mem_map]
  rintro ⟨_, ⟨q, _, rfl⟩, he⟩
  cases q with
  | interface => contradiction
  | layout e path =>
    simp only [EnvironmentUse.resolve] at he
    split at he <;> contradiction

/-- A local replacement may discharge dependencies but cannot acquire any.
    Every common environment preserves both decided directions. -/
theorem UseEnvironment.check_mono {xs ys : List EnvironmentUse} (sub : ys ⊆ xs) :
    Verdict.Refines3 (fun e : UseEnvironment => e.check ys) (fun e => e.check xs) := by
  constructor
  · intro e h
    simp only [check, Verdict.all_accept_iff] at h ⊢
    exact fun v hv => h v (List.map_subset _ sub hv)
  · intro e h
    simp only [check, Verdict.all_reject_iff] at h ⊢
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨_, List.map_subset _ sub hv, rfl⟩

#print axioms interfaceRegistry_register_preserves_other
#print axioms dataLayout_valid_alignment_le
#print axioms OpInterfaces.method_accept_iff
#print axioms OpInterfaces.register_other
#print axioms EnvironmentUse.unresolved_scope
#print axioms UseEnvironment.empty_not_rejected
#print axioms UseEnvironment.check_mono

end Essence
