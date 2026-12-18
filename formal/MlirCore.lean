/-!
# Unified Dialect-Generic MLIR IR & Verified Pass Kernel (`formal/MlirCore.lean`)

Pure Lean 4 core (zero external dependencies, 0 `sorry`, 0 warnings).

Implements an MLIR-isomorphic, region-bearing Generic IR and proves universal
meta-theorems ONCE for ALL valid programs across arbitrarily nested regions:

1. **Generic Nested-Region MLIR AST** (`MlirType`, `MlirAttr`, `MlirOp`, `MlirRegion`, `MlirFunc`, `MlirModule`):
   Every dialect (`arith`, `scf`, `linalg`, `proof`, ...) shares the exact same
   `MlirOp` node `{ name, operands, results, attrs, regions }` — isomorphic to
   MLIR's Generic Assembly Form.
2. **Pluggable Dialect Semantics (`DialectSem V`)**:
   Semantics is parameterized by a `DialectSem` interface with both flat op
   evaluation (`evalOp`) and control-flow region selection (`selectRegion`, e.g. `scf.if`).
   `proof.*` ghost ops have zero computational effect (Lean 4 `Prop`-like erasure).
3. **First-Class Proof Obligations**:
   - Intra-function path-sensitive `@proof.assert_eq(%a, %b)` (`evalObligations` / `funcObligationsHold`)
     including inside nested `scf.if` branches.
   - Module-level inter-function `@proof.equiv {lhs = @f, rhs = @g}` (`moduleEquivsHold`).
4. **Universal Meta-Theorems (proved ONCE for ALL programs & ALL nesting depths)**:
   - `eraseProofs_sound`: Recursively erasing `@proof.*` ghost ops across all
     nested regions preserves exact semantics for ANY dialect.
   - `dceFunc_sound`: Recursive region-aware DCE eliminates all `@proof.*` ops
     AND all dead proof-witness computations (respecting captured outer SSA values)
     with exact semantic refinement.
   - `applyRule_sound` & `rewriteFixpoint_sound`: Any locally sound rewrite rule
     (or rule set) applied recursively across all nested regions for any fixpoint
     fuel preserves exact whole-function semantics.
5. **Executable Multi-Dialect Plugin (`arithScfDialect w`)**:
   Width-polymorphic `BitVec w` + `Bool` semantics for `arith.{constant, addi, subi,
   muli, andi, ori, xori, cmpi, select}` + `scf.if` + certified canonicalization rules.
-/

namespace MlirCore

/-! ## 1. Generic Nested-Region MLIR IR Data Structures -/

abbrev ValId := String

inductive MlirType where
  | int (width : Nat)
  | index
  | float (bits : Nat)
  | tensor (dims : List Nat) (elem : MlirType)
  | opaque (raw : String)
  deriving Repr, BEq, DecidableEq

inductive MlirAttr where
  | int (v : Int)
  | str (s : String)
  | sym (s : String)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq

mutual
  inductive MlirOp where
    | mk
        (name     : String)
        (operands : List ValId)
        (results  : List (ValId × MlirType))
        (attrs    : List (String × MlirAttr))
        (regions  : List MlirRegion)

  inductive MlirRegion where
    | mk
        (ops    : List MlirOp)
        (yields : List ValId)
end

def MlirOp.name : MlirOp → String
  | .mk n _ _ _ _ => n

def MlirOp.operands : MlirOp → List ValId
  | .mk _ os _ _ _ => os

def MlirOp.results : MlirOp → List (ValId × MlirType)
  | .mk _ _ rs _ _ => rs

def MlirOp.attrs : MlirOp → List (String × MlirAttr)
  | .mk _ _ _ ats _ => ats

def MlirOp.regions : MlirOp → List MlirRegion
  | .mk _ _ _ _ regs => regs

def MlirRegion.ops : MlirRegion → List MlirOp
  | .mk ops _ => ops

def MlirRegion.yields : MlirRegion → List ValId
  | .mk _ ys => ys

mutual
  def beqOp : MlirOp → MlirOp → Bool
    | .mk n1 o1 r1 a1 g1, .mk n2 o2 r2 a2 g2 =>
        n1 == n2 && o1 == o2 && r1 == r2 && a1 == a2 && beqRegionList g1 g2

  def beqOpList : List MlirOp → List MlirOp → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqOp x y && beqOpList xs ys
    | _, _ => false

  def beqRegion : MlirRegion → MlirRegion → Bool
    | .mk ops1 y1, .mk ops2 y2 => beqOpList ops1 ops2 && y1 == y2

  def beqRegionList : List MlirRegion → List MlirRegion → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqRegion x y && beqRegionList xs ys
    | _, _ => false
end

instance : BEq MlirOp := ⟨beqOp⟩
instance : BEq MlirRegion := ⟨beqRegion⟩

structure MlirFunc where
  symName : String
  args    : List (ValId × MlirType)
  retType : MlirType
  ops     : List MlirOp
  retVal  : ValId

structure EquivOblig where
  lhsSym : String
  rhsSym : String
  deriving Repr, BEq, DecidableEq

structure MlirModule where
  funcs  : List MlirFunc
  equivs : List EquivOblig := []

def MlirOp.isProofOp (op : MlirOp) : Bool :=
  op.name == "proof.assert_eq" || op.name == "proof.equiv" || op.name == "proof.budget"

def MlirOp.getIntAttr (op : MlirOp) (key : String) : Option Int :=
  match op.attrs.find? (fun kv => kv.1 == key) with
  | some (_, MlirAttr.int v) => some v
  | _ => none

def MlirOp.getStrAttr (op : MlirOp) (key : String) : Option String :=
  match op.attrs.find? (fun kv => kv.1 == key) with
  | some (_, MlirAttr.str s) => some s
  | _ => none

/-! ## 2. SSA Environment & Pluggable Region-Aware Dialect Semantics -/

abbrev Env (V : Type) := ValId → Option V

def Env.empty {V : Type} : Env V := fun _ => none

def Env.set {V : Type} (env : Env V) (k : ValId) (v : V) : Env V :=
  fun x => if x == k then some v else env x

/-- Pluggable dialect semantics for generic nested-region `MlirOp`s over value domain `V`. -/
structure DialectSem (V : Type) where
  isPure       : MlirOp → Bool
  evalOp       : MlirOp → List V → Option (List V)
  selectRegion : MlirOp → List V → Option Nat := fun _ _ => none
  valHasType   : V → MlirType → Prop := fun _ _ => True

def argsMatchTypes {V : Type} (D : DialectSem V) : List (ValId × MlirType) → List V → Prop
  | [], [] => True
  | (_, ty) :: ps, v :: vs => D.valHasType v ty ∧ argsMatchTypes D ps vs
  | _, _ => False

def lookupAll {V : Type} (env : Env V) : List ValId → Option (List V)
  | [] => some []
  | x :: xs =>
      match env x, lookupAll env xs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

def bindResults {V : Type} (env : Env V) : List (ValId × MlirType) → List V → Option (Env V)
  | [], [] => some env
  | (k, _) :: ks, v :: vs => bindResults (env.set k v) ks vs
  | _, _ => none

def getRegion? : List MlirRegion → Nat → Option MlirRegion
  | [], _ => none
  | r :: _, 0 => some r
  | _ :: rs, n + 1 => getRegion? rs n

theorem getRegion?_mem : ∀ {rs : List MlirRegion} {n : Nat} {r : MlirRegion},
    getRegion? rs n = some r → sizeOf r < sizeOf rs
  | [], _, _, h => by simp [getRegion?] at h
  | r0 :: rs, 0, r, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h
      simp only [List.cons.sizeOf_spec]; omega
  | r0 :: rs, n + 1, r, h => by
      simp only [getRegion?] at h
      have ih := getRegion?_mem h
      simp only [List.cons.sizeOf_spec]; omega

-- Evaluate a single `MlirOp` (flat or region-bearing) or a list of `MlirOp`s.
mutual
  def evalSingleOp {V : Type} (D : DialectSem V) (op : MlirOp) (env : Env V) : Option (Env V) :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          some env
        else
          match lookupAll env operands with
          | none => none
          | some args =>
              match regions with
              | [] =>
                  match D.evalOp op0 args with
                  | none => none
                  | some outs => bindResults env results outs
              | r0 :: rs =>
                  match D.selectRegion op0 args with
                  | none => none
                  | some ridx =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => none
                      | some (MlirRegion.mk rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match evalOps D rops env with
                          | none => none
                          | some envR =>
                              match lookupAll envR ryields with
                              | none => none
                              | some outs => bindResults env results outs
  termination_by sizeOf op

  def evalOps {V : Type} (D : DialectSem V) (ops : List MlirOp) (env : Env V) : Option (Env V) :=
    match ops with
    | [] => some env
    | op :: rest =>
        match evalSingleOp D op env with
        | none => none
        | some env' => evalOps D rest env'
  termination_by sizeOf ops
end

def evalFunc {V : Type} (D : DialectSem V) (fn : MlirFunc) (argVals : List V) : Option V :=
  match bindResults Env.empty fn.args argVals with
  | none => none
  | some env0 =>
      match evalOps D fn.ops env0 with
      | none => none
      | some envF => envF fn.retVal

theorem evalOps_append {V : Type} (D : DialectSem V) :
    ∀ (xs ys : List MlirOp) (env : Env V),
      evalOps D (xs ++ ys) env =
        match evalOps D xs env with
        | none => none
        | some env' => evalOps D ys env'
  | [], ys, env => by simp [evalOps]
  | x :: xs, ys, env => by
      simp only [List.cons_append]
      rw [evalOps.eq_def, evalOps.eq_def]
      dsimp only
      cases evalSingleOp D x env with
      | none => rfl
      | some env' => exact evalOps_append D xs ys env'

/-! ## 3. First-Class `@proof.assert_eq` & Module-Level `@proof.equiv` Obligations -/

-- Path-sensitive proof obligations across arbitrarily nested regions:
-- every `@proof.assert_eq(%a, %b)` encountered on a reachable path requires `env a = env b`.
mutual
  def evalSingleOblig {V : Type} (D : DialectSem V) (op : MlirOp) (env : Env V) : Prop :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          match name, operands with
          | "proof.assert_eq", [a, b] => env a = env b
          | _, _ => True
        else
          match lookupAll env operands with
          | none => True
          | some args =>
              match regions with
              | [] => True
              | r0 :: rs =>
                  match D.selectRegion op0 args with
                  | none => True
                  | some ridx =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => True
                      | some (MlirRegion.mk rops _) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          evalObligations D rops env
  termination_by sizeOf op

  def evalObligations {V : Type} (D : DialectSem V) (ops : List MlirOp) (env : Env V) : Prop :=
    match ops with
    | [] => True
    | op :: rest =>
        evalSingleOblig D op env ∧
        match evalSingleOp D op env with
        | none => True
        | some env' => evalObligations D rest env'
  termination_by sizeOf ops
end

def funcObligationsHold {V : Type} (D : DialectSem V) (fn : MlirFunc) : Prop :=
  ∀ (args : List V) (env0 : Env V),
    argsMatchTypes D fn.args args →
    bindResults Env.empty fn.args args = some env0 →
    evalObligations D fn.ops env0

def findFunc (mod : MlirModule) (sym : String) : Option MlirFunc :=
  mod.funcs.find? (fun f => f.symName == sym)

/-- Module-level `@proof.equiv` obligation: every declared equivalence `(lhsSym, rhsSym)`
    resolves to two functions in `mod` with identical input-output semantics for ALL
    well-typed inputs. -/
def moduleEquivsHold {V : Type} (D : DialectSem V) (mod : MlirModule) : Prop :=
  ∀ ob ∈ mod.equivs,
    ∃ fl fr,
      findFunc mod ob.lhsSym = some fl ∧
      findFunc mod ob.rhsSym = some fr ∧
      fl.args.map Prod.snd = fr.args.map Prod.snd ∧
      ∀ args : List V,
        argsMatchTypes D fl.args args →
        evalFunc D fl args = evalFunc D fr args

/-! ## 4. Universal Meta-Theorem 1: Recursive `@proof.*` Ghost Op Erasure (`Prop` Erasure) -/

mutual
  def eraseProofOp : MlirOp → MlirOp
    | .mk name operands results attrs regions =>
        .mk name operands results attrs (eraseProofRegions regions)

  def eraseProofOps : List MlirOp → List MlirOp
    | [] => []
    | op :: rest =>
        if op.isProofOp then
          eraseProofOps rest
        else
          eraseProofOp op :: eraseProofOps rest

  def eraseProofRegion : MlirRegion → MlirRegion
    | .mk ops yields => .mk (eraseProofOps ops) yields

  def eraseProofRegions : List MlirRegion → List MlirRegion
    | [] => []
    | r :: rs => eraseProofRegion r :: eraseProofRegions rs
end

def MlirFunc.eraseProofs (fn : MlirFunc) : MlirFunc :=
  { fn with ops := eraseProofOps fn.ops }

theorem getRegion?_eraseProofRegions :
    ∀ (rs : List MlirRegion) (idx : Nat),
      getRegion? (eraseProofRegions rs) idx = (getRegion? rs idx).map eraseProofRegion
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, n + 1 => getRegion?_eraseProofRegions rs n

/-- Structural property: dialect evaluation depends only on op name/attrs/operands, not regions
    (for flat ops `regions = []` unchanged; for region ops `selectRegion` checks name/attrs/args). -/
def DialectSem.RegionInvariant {V : Type} (D : DialectSem V) : Prop :=
  ∀ n o r a g1 g2 args,
    D.selectRegion (.mk n o r a g1) args = D.selectRegion (.mk n o r a g2) args

mutual
  theorem evalSingleOp_eraseProofOp {V : Type} (D : DialectSem V)
      (hinv : D.RegionInvariant) (op : MlirOp) (env : Env V) :
      evalSingleOp D (eraseProofOp op) env = evalSingleOp D op env := by
    cases op with
    | mk name operands results attrs regions =>
        simp only [eraseProofOp]
        rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
        dsimp only
        have hisp : (MlirOp.mk name operands results attrs (eraseProofRegions regions)).isProofOp =
                    (MlirOp.mk name operands results attrs regions).isProofOp := rfl
        rw [hisp]
        split
        · rfl
        · cases lookupAll env operands with
          | none => rfl
          | some args =>
              dsimp only
              cases regions with
              | nil => rfl
              | cons r0 rs =>
                  simp only [eraseProofRegions]
                  rw [hinv name operands results attrs (eraseProofRegion r0 :: eraseProofRegions rs) (r0 :: rs) args]
                  cases D.selectRegion (.mk name operands results attrs (r0 :: rs)) args with
                  | none => rfl
                  | some ridx =>
                      dsimp only
                      have hgr := getRegion?_eraseProofRegions (r0 :: rs) ridx
                      simp only [eraseProofRegions] at hgr
                      rw [hgr]
                      cases hget : getRegion? (r0 :: rs) ridx with
                      | none => rfl
                      | some reg =>
                          cases reg with
                          | mk rops ryields =>
                              have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                have h1 := getRegion?_mem hget
                                simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                omega
                              simp only [Option.map_some, eraseProofRegion]
                              rw [evalOps_eraseProofOps D hinv rops env]
  termination_by sizeOf op

  theorem evalOps_eraseProofOps {V : Type} (D : DialectSem V)
      (hinv : D.RegionInvariant) (ops : List MlirOp) (env : Env V) :
      evalOps D (eraseProofOps ops) env = evalOps D ops env := by
    cases ops with
    | nil => rfl
    | cons op rest =>
        simp only [eraseProofOps]
        cases hp : op.isProofOp
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalOps.eq_def, evalOps.eq_def]
          dsimp only
          rw [evalSingleOp_eraseProofOp D hinv op env]
          cases evalSingleOp D op env with
          | none => rfl
          | some env' => exact evalOps_eraseProofOps D hinv rest env'
        · simp only [↓reduceIte]
          have hnoop : evalSingleOp D op env = some env := by
            cases op with
            | mk n o r a g =>
                rw [evalSingleOp.eq_def]
                dsimp only
                simp only [hp, ↓reduceIte]
          have hrhs : evalOps D (op :: rest) env = evalOps D rest env := by
            rw [evalOps.eq_def]
            dsimp only
            rw [hnoop]
          rw [hrhs]
          exact evalOps_eraseProofOps D hinv rest env
  termination_by sizeOf ops
end

/-- Universal Nested-Region `Prop`-like Erasure Theorem: stripping all `@proof.*` ops
    at ALL nesting depths preserves exact runtime semantics for ANY region-invariant dialect. -/
theorem eraseProofs_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (fn : MlirFunc) (args : List V) :
    evalFunc D fn.eraseProofs args = evalFunc D fn args := by
  simp only [evalFunc, MlirFunc.eraseProofs]
  cases bindResults Env.empty fn.args args with
  | none => rfl
  | some env0 => dsimp only; rw [evalOps_eraseProofOps D hinv]

/-! ## 5. Universal Meta-Theorem 2: Recursive Region-Aware DCE (Eliminating Dead Proof Witnesses) -/

mutual
  def dceRegion (isPure : MlirOp → Bool) (r : MlirRegion) : MlirRegion × List ValId :=
    match r with
    | .mk ops yields =>
        let (ops', liveIn) := dceGo isPure ops yields
        (.mk ops' yields, liveIn)
  termination_by sizeOf r

  def dceRegions (isPure : MlirOp → Bool) (rs : List MlirRegion) : List MlirRegion × List ValId :=
    match rs with
    | [] => ([], [])
    | r :: rs' =>
        let (r', l1) := dceRegion isPure r
        let (rs'', l2) := dceRegions isPure rs'
        (r' :: rs'', l1 ++ l2)
  termination_by sizeOf rs

  def dceGo (isPure : MlirOp → Bool) (ops : List MlirOp) (live : List ValId) : List MlirOp × List ValId :=
    match ops with
    | [] => ([], live)
    | op :: rest =>
        let (rest', liveAfter) := dceGo isPure rest live
        if op.isProofOp then
          (rest', liveAfter)
        else if !isPure op || op.results.any (fun r => liveAfter.contains r.1) then
          match op with
          | .mk name operands results attrs regions =>
              let (regs', regLive) := dceRegions isPure regions
              (.mk name operands results attrs regs' :: rest', operands ++ regLive ++ liveAfter)
        else
          (rest', liveAfter)
  termination_by sizeOf ops
end

def dceOps (isPure : MlirOp → Bool) (ops : List MlirOp) (retVal : ValId) : List MlirOp :=
  (dceGo isPure ops [retVal]).1

def EnvAgreeOn {V : Type} (live : List ValId) (e1 e2 : Env V) : Prop :=
  ∀ v, live.contains v = true → e1 v = e2 v

theorem lookupAll_agree {V : Type} :
    ∀ (xs : List ValId) (e1 e2 : Env V),
      (∀ v, xs.contains v = true → e1 v = e2 v) →
      lookupAll e1 xs = lookupAll e2 xs
  | [], _, _, _ => rfl
  | x :: xs, e1, e2, hag => by
      simp only [lookupAll]
      have hx : e1 x = e2 x := hag x (by simp)
      have hxs : lookupAll e1 xs = lookupAll e2 xs :=
        lookupAll_agree xs e1 e2 (fun v hv => hag v (by
          rw [List.contains_iff_mem] at hv ⊢
          exact List.mem_cons_of_mem x hv))
      rw [hx, hxs]

theorem bindResults_agree {V : Type} :
    ∀ (res : List (ValId × MlirType)) (outs : List V) (live : List ValId)
      (e1 e2 e1' : Env V),
      EnvAgreeOn live e1 e2 →
      bindResults e1 res outs = some e1' →
      ∃ e2', bindResults e2 res outs = some e2' ∧ EnvAgreeOn live e1' e2'
  | [], [], _, e1, e2, e1', hag, h => by
      simp only [bindResults, Option.some.injEq] at h
      subst h
      exact ⟨e2, rfl, hag⟩
  | (k, _) :: ks, o :: os, live, e1, e2, e1', hag, h => by
      simp only [bindResults] at h
      have hag' : EnvAgreeOn live (e1.set k o) (e2.set k o) := by
        intro v hv
        simp only [Env.set]
        split
        · rfl
        · exact hag v hv
      exact bindResults_agree ks os live (e1.set k o) (e2.set k o) e1' hag' h
  | [], _ :: _, _, _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [bindResults] at h

theorem bindResults_preserves_other {V : Type} :
    ∀ (res : List (ValId × MlirType)) (outs : List V) (env env' : Env V) (v : ValId),
      bindResults env res outs = some env' →
      res.any (fun r => r.1 == v) = false →
      env' v = env v
  | [], [], env, env', _, h, _ => by
      simp only [bindResults, Option.some.injEq] at h
      subst h; rfl
  | (k, _) :: ks, o :: os, env, env', v, h, hnot => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
      have ih := bindResults_preserves_other ks os (env.set k o) env' v h hnot.2
      rw [ih]
      simp only [Env.set]
      have hvk : (v == k) = false := by
        cases h1 : (v == k)
        · rfl
        · have : v = k := eq_of_beq h1
          subst this
          simp at hnot
      simp [hvk]
  | [], _ :: _, _, _, _, h, _ => by simp [bindResults] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bindResults] at h

theorem evalSingleOp_preserves_other {V : Type} (D : DialectSem V)
    (op : MlirOp) (env env' : Env V) (v : ValId) :
    evalSingleOp D op env = some env' →
    op.results.any (fun r => r.1 == v) = false →
    env' v = env v := by
  cases op with
  | mk name operands results attrs regions =>
      intro h hnot
      rw [evalSingleOp.eq_def] at h
      dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · cases hlu : lookupAll env operands with
        | none => rw [hlu] at h; simp at h
        | some args =>
            rw [hlu] at h; dsimp only at h
            cases regions with
            | nil =>
                cases hev : D.evalOp (.mk name operands results attrs []) args with
                | none => rw [hev] at h; simp at h
                | some outs =>
                    rw [hev] at h; dsimp only at h
                    exact bindResults_preserves_other results outs env env' v h hnot
            | cons r0 rs =>
                cases hsel : D.selectRegion (.mk name operands results attrs (r0 :: rs)) args with
                | none => rw [hsel] at h; simp at h
                | some ridx =>
                    rw [hsel] at h; dsimp only at h
                    split at h
                    · simp at h
                    · rename_i rops ryields hgr
                      cases hevr : evalOps D rops env with
                      | none => rw [hevr] at h; simp at h
                      | some envR =>
                          rw [hevr] at h; dsimp only at h
                          cases hluy : lookupAll envR ryields with
                          | none => rw [hluy] at h; simp at h
                          | some outs =>
                              rw [hluy] at h; dsimp only at h
                              exact bindResults_preserves_other results outs env env' v h hnot

theorem getRegion?_dceRegions (isPure : MlirOp → Bool) :
    ∀ (rs : List MlirRegion) (idx : Nat) (r : MlirRegion),
      getRegion? rs idx = some r →
      getRegion? (dceRegions isPure rs).1 idx = some (dceRegion isPure r).1 ∧
      (∀ v, (dceRegion isPure r).2.contains v = true → (dceRegions isPure rs).2.contains v = true)
  | [], _, _, h => by simp [getRegion?] at h
  | r0 :: rs, 0, r, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h
      rw [dceRegions.eq_def]
      dsimp only [getRegion?]
      refine ⟨rfl, fun v hv => ?_⟩
      simp only [List.contains_append, hv, Bool.true_or]
  | r0 :: rs, n + 1, r, h => by
      simp only [getRegion?] at h
      rcases getRegion?_dceRegions isPure rs n r h with ⟨hget, hsub⟩
      rw [dceRegions.eq_def]
      dsimp only [getRegion?]
      refine ⟨hget, fun v hv => ?_⟩
      simp only [List.contains_append, hsub v hv, Bool.or_true]

theorem dceRegions_nil (isPure : MlirOp → Bool) :
    (dceRegions isPure []).1 = [] := by
  rw [dceRegions.eq_def]

theorem dceRegions_cons_nonempty (isPure : MlirOp → Bool) (r0 : MlirRegion) (rs : List MlirRegion) :
    (dceRegions isPure (r0 :: rs)).1 = (dceRegion isPure r0).1 :: (dceRegions isPure rs).1 := by
  rw [dceRegions.eq_def]

/-- Universal Recursive Region-Aware DCE Soundness (handles captured outer SSA vars & nested regions!). -/
theorem dceGo_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (ops : List MlirOp) (live : List ValId) (e1 e2 e1' : Env V) :
    EnvAgreeOn (dceGo isPure ops live).2 e1 e2 →
    evalOps D ops e1 = some e1' →
    ∃ e2', evalOps D (dceGo isPure ops live).1 e2 = some e2' ∧ EnvAgreeOn live e1' e2' := by
  cases ops with
  | nil =>
      intro hag h
      simp only [dceGo] at hag ⊢
      rw [evalOps.eq_def] at h ⊢
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨e2, rfl, hag⟩
  | cons op rest =>
      intro hag h
      simp only [dceGo] at hag ⊢
      rw [evalOps.eq_def] at h
      dsimp only at h
      cases hp : op.isProofOp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hag ⊢
        cases hso : evalSingleOp D op e1 with
        | none => rw [hso] at h; simp at h
        | some e1_1 =>
            rw [hso] at h; dsimp only at h
            cases hkeep : (!isPure op || op.results.any (fun r => (dceGo isPure rest live).2.contains r.1))
            · simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at hag ⊢
              simp only [Bool.or_eq_false_iff] at hkeep
              have hag1 : EnvAgreeOn (dceGo isPure rest live).2 e1_1 e2 := by
                intro v hv
                have hnot_def : op.results.any (fun r => r.1 == v) = false := by
                  cases hdef : op.results.any (fun r => r.1 == v)
                  · rfl
                  · rw [List.any_eq_true] at hdef
                    rcases hdef with ⟨r, hr, hrv⟩
                    have hreq : r.1 = v := eq_of_beq hrv
                    have hmem : (dceGo isPure rest live).2.contains r.1 = true := by rw [hreq]; exact hv
                    have htrue : op.results.any (fun r => (dceGo isPure rest live).2.contains r.1) = true :=
                      List.any_eq_true.mpr ⟨r, hr, hmem⟩
                    rw [htrue] at hkeep
                    simp at hkeep
                rw [evalSingleOp_preserves_other D op e1 e1_1 v hso hnot_def]
                exact hag v hv
              exact dceGo_sound D hinv isPure rest live e1_1 e2 e1' hag1 h
            · simp only [hkeep, ↓reduceIte] at hag ⊢
              cases op with
              | mk name operands results attrs regions =>
                  dsimp only at hag ⊢
                  have hag_ops : ∀ v, operands.contains v = true → e1 v = e2 v := by
                    intro v hv
                    apply hag v
                    simp only [List.contains_append, hv, Bool.true_or]
                  have hag_regs : EnvAgreeOn (dceRegions isPure regions).2 e1 e2 := by
                    intro v hv
                    apply hag v
                    simp only [List.contains_append, hv, Bool.or_true, Bool.true_or]
                  have hag_after : EnvAgreeOn (dceGo isPure rest live).2 e1 e2 := by
                    intro v hv
                    apply hag v
                    simp only [List.contains_append, hv, Bool.or_true]
                  have hlu_eq : lookupAll e2 operands = lookupAll e1 operands :=
                    (lookupAll_agree operands e1 e2 hag_ops).symm
                  rw [evalSingleOp.eq_def] at hso
                  dsimp only at hso
                  have hp' : (MlirOp.mk name operands results attrs regions).isProofOp = false := hp
                  simp only [hp', Bool.false_eq_true, ↓reduceIte] at hso
                  cases hlu : lookupAll e1 operands with
                  | none => rw [hlu] at hso; simp at hso
                  | some args =>
                      rw [hlu] at hso; dsimp only at hso
                      rw [evalOps.eq_def]; dsimp only
                      rw [evalSingleOp.eq_def]; dsimp only
                      have hp2 : (MlirOp.mk name operands results attrs (dceRegions isPure regions).1).isProofOp = false := hp'
                      simp only [hp2, Bool.false_eq_true, ↓reduceIte, hlu_eq, hlu]
                      cases regions with
                      | nil =>
                          simp only [dceRegions_nil]
                          cases hev : D.evalOp (.mk name operands results attrs []) args with
                          | none => rw [hev] at hso; simp at hso
                          | some outs =>
                              rw [hev] at hso; dsimp only at hso
                              rcases bindResults_agree results outs (dceGo isPure rest live).2 e1 e2 e1_1 hag_after hso with
                                ⟨e2_1, hbd2, hag1⟩
                              simp only [hbd2]
                              exact dceGo_sound D hinv isPure rest live e1_1 e2_1 e1' hag1 h
                      | cons r0 rs =>
                          simp only [dceRegions_cons_nonempty]
                          rw [hinv name operands results attrs
                                ((dceRegion isPure r0).1 :: (dceRegions isPure rs).1) (r0 :: rs) args]
                          cases hsel : D.selectRegion (.mk name operands results attrs (r0 :: rs)) args with
                          | none => rw [hsel] at hso; simp at hso
                          | some ridx =>
                              rw [hsel] at hso; dsimp only at hso
                              split at hso
                              · simp at hso
                              · rename_i rops ryields hgr
                                rcases getRegion?_dceRegions isPure (r0 :: rs) ridx (.mk rops ryields) hgr with ⟨hgr2, hsub⟩
                                simp only [dceRegions_cons_nonempty, dceRegion] at hgr2 hsub
                                have _hsz : sizeOf rops < 1 + (1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs)) + sizeOf rest := by
                                  have h1 := getRegion?_mem hgr
                                  simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                  omega
                                dsimp only
                                rw [hgr2]
                                dsimp only
                                cases hevr : evalOps D rops e1 with
                                | none => rw [hevr] at hso; simp at hso
                                | some envR1 =>
                                    rw [hevr] at hso; dsimp only at hso
                                    have hag_r : EnvAgreeOn (dceGo isPure rops ryields).2 e1 e2 := by
                                      intro v hv
                                      exact hag_regs v (hsub v hv)
                                    rcases dceGo_sound D hinv isPure rops ryields e1 e2 envR1 hag_r hevr with
                                      ⟨envR2, hevr2, hagR⟩
                                    rw [hevr2]; dsimp only
                                    have hluy_eq : lookupAll envR2 ryields = lookupAll envR1 ryields :=
                                      (lookupAll_agree ryields envR1 envR2 hagR).symm
                                    rw [hluy_eq]
                                    cases hluy : lookupAll envR1 ryields with
                                    | none => rw [hluy] at hso; simp at hso
                                    | some outs =>
                                        rw [hluy] at hso; dsimp only at hso
                                        rcases bindResults_agree results outs (dceGo isPure rest live).2 e1 e2 e1_1 hag_after hso with
                                          ⟨e2_1, hbd2, hag1⟩
                                        dsimp only
                                        rw [hbd2]; dsimp only
                                        exact dceGo_sound D hinv isPure rest live e1_1 e2_1 e1' hag1 h
      · simp only [hp, ↓reduceIte] at hag ⊢
        have hnoop : evalSingleOp D op e1 = some e1 := by
          cases op with
          | mk n o r a g =>
              rw [evalSingleOp.eq_def]; dsimp only; simp only [hp, ↓reduceIte]
        rw [hnoop] at h; dsimp only at h
        exact dceGo_sound D hinv isPure rest live e1 e2 e1' hag h
termination_by sizeOf ops

theorem dceOps_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (fn : MlirFunc) (args : List V) (v : V) :
    evalFunc D fn args = some v →
    evalFunc D { fn with ops := dceOps isPure fn.ops fn.retVal } args = some v := by
  intro h
  simp only [evalFunc, dceOps] at h ⊢
  cases hbind : bindResults Env.empty fn.args args with
  | none => rw [hbind] at h; simp at h
  | some env0 =>
      rw [hbind] at h; dsimp only at h ⊢
      cases hev : evalOps D fn.ops env0 with
      | none => rw [hev] at h; simp at h
      | some envF =>
          rw [hev] at h; dsimp only at h
          have hag0 : EnvAgreeOn (dceGo isPure fn.ops [fn.retVal]).2 env0 env0 := fun _ _ => rfl
          rcases dceGo_sound D hinv isPure fn.ops [fn.retVal] env0 env0 envF hag0 hev with ⟨envF', hev', hagF⟩
          rw [hev']; dsimp only
          have hret : envF fn.retVal = envF' fn.retVal := hagF fn.retVal (by simp)
          rw [← hret, h]

/-! ## 6. Universal Meta-Theorem 3: Recursive Region-Aware Local-to-Global Rewrite Engine -/

structure LocalRule where
  name    : String
  rewrite : MlirOp → Option MlirOp

/-- Context-independent local soundness: whenever `rule.rewrite op = some op'`,
    `op'` has identical single-op semantics to `op` in ALL environments `env`. -/
def LocalRule.Sound {V : Type} (D : DialectSem V) (rule : LocalRule) : Prop :=
  ∀ (op op' : MlirOp) (env : Env V),
    rule.rewrite op = some op' →
    evalSingleOp D op' env = evalSingleOp D op env

-- Recursively apply `rule` bottom-up across all nested regions and ops.
mutual
  def applyRuleOp (rule : LocalRule) : MlirOp → MlirOp
    | .mk name operands results attrs regions =>
        let op1 := MlirOp.mk name operands results attrs (applyRuleRegions rule regions)
        (rule.rewrite op1).getD op1

  def applyRuleOps (rule : LocalRule) : List MlirOp → List MlirOp
    | [] => []
    | op :: rest => applyRuleOp rule op :: applyRuleOps rule rest

  def applyRuleRegion (rule : LocalRule) : MlirRegion → MlirRegion
    | .mk ops yields => .mk (applyRuleOps rule ops) yields

  def applyRuleRegions (rule : LocalRule) : List MlirRegion → List MlirRegion
    | [] => []
    | r :: rs => applyRuleRegion rule r :: applyRuleRegions rule rs
end

theorem getRegion?_applyRuleRegions (rule : LocalRule) :
    ∀ (rs : List MlirRegion) (idx : Nat),
      getRegion? (applyRuleRegions rule rs) idx = (getRegion? rs idx).map (applyRuleRegion rule)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, n + 1 => getRegion?_applyRuleRegions rule rs n

mutual
  theorem applyRuleOp_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : LocalRule) (hsound : rule.Sound D) (op : MlirOp) (env : Env V) :
      evalSingleOp D (applyRuleOp rule op) env = evalSingleOp D op env := by
    cases op with
    | mk name operands results attrs regions =>
        simp only [applyRuleOp]
        let op1 := MlirOp.mk name operands results attrs (applyRuleRegions rule regions)
        have h1 : evalSingleOp D op1 env = evalSingleOp D (.mk name operands results attrs regions) env := by
          rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
          dsimp only [op1]
          have hisp : (MlirOp.mk name operands results attrs (applyRuleRegions rule regions)).isProofOp =
                      (MlirOp.mk name operands results attrs regions).isProofOp := rfl
          rw [hisp]
          split
          · rfl
          · cases lookupAll env operands with
            | none => rfl
            | some args =>
                dsimp only
                cases regions with
                | nil => rfl
                | cons r0 rs =>
                    simp only [applyRuleRegions]
                    rw [hinv name operands results attrs (applyRuleRegion rule r0 :: applyRuleRegions rule rs) (r0 :: rs) args]
                    cases D.selectRegion (.mk name operands results attrs (r0 :: rs)) args with
                    | none => rfl
                    | some ridx =>
                        dsimp only
                        have hgr := getRegion?_applyRuleRegions rule (r0 :: rs) ridx
                        simp only [applyRuleRegions] at hgr
                        rw [hgr]
                        cases hget : getRegion? (r0 :: rs) ridx with
                        | none => rfl
                        | some reg =>
                            cases reg with
                            | mk rops ryields =>
                                have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                  have hsz0 := getRegion?_mem hget
                                  simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at hsz0
                                  omega
                                simp only [Option.map_some, applyRuleRegion]
                                rw [applyRuleOps_sound D hinv rule hsound rops env]
        cases hrew : rule.rewrite op1 with
        | none =>
            simp only [Option.getD_none]
            exact h1
        | some op' =>
            simp only [Option.getD_some]
            rw [hsound op1 op' env hrew, h1]
  termination_by sizeOf op

  theorem applyRuleOps_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : LocalRule) (hsound : rule.Sound D) (ops : List MlirOp) (env : Env V) :
      evalOps D (applyRuleOps rule ops) env = evalOps D ops env := by
    cases ops with
    | nil => rfl
    | cons op rest =>
        simp only [applyRuleOps]
        rw [evalOps.eq_def, evalOps.eq_def]
        dsimp only
        rw [applyRuleOp_sound D hinv rule hsound op env]
        cases evalSingleOp D op env with
        | none => rfl
        | some env' => exact applyRuleOps_sound D hinv rule hsound rest env'
  termination_by sizeOf ops
end

def applyRulesOnce (rules : List LocalRule) (ops : List MlirOp) : List MlirOp :=
  rules.foldl (fun acc r => applyRuleOps r acc) ops

def rewriteFixpoint (rules : List LocalRule) : Nat → List MlirOp → List MlirOp
  | 0, ops => ops
  | fuel + 1, ops =>
      let ops' := applyRulesOnce rules ops
      if beqOpList ops' ops then ops else rewriteFixpoint rules fuel ops'

theorem applyRulesOnce_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant) :
    ∀ (rules : List LocalRule),
      (∀ r ∈ rules, r.Sound D) →
      ∀ (ops : List MlirOp) (env0 : Env V),
        evalOps D (applyRulesOnce rules ops) env0 = evalOps D ops env0
  | [], _, _, _ => rfl
  | r :: rs, hsound, ops, env0 => by
      simp only [applyRulesOnce, List.foldl_cons]
      have hr : r.Sound D := hsound r (by simp)
      have hrs : ∀ r' ∈ rs, r'.Sound D := fun r' hr' => hsound r' (by simp [hr'])
      have ih := applyRulesOnce_sound D hinv rs hrs (applyRuleOps r ops) env0
      simp only [applyRulesOnce] at ih
      rw [ih]
      exact applyRuleOps_sound D hinv r hr ops env0

theorem rewriteFixpoint_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (rules : List LocalRule) (hsound : ∀ r ∈ rules, r.Sound D) :
    ∀ (fuel : Nat) (ops : List MlirOp) (env0 : Env V),
      evalOps D (rewriteFixpoint rules fuel ops) env0 = evalOps D ops env0
  | 0, _, _ => rfl
  | fuel + 1, ops, env0 => by
      simp only [rewriteFixpoint]
      split
      · rfl
      · rw [rewriteFixpoint_sound D hinv rules hsound fuel (applyRulesOnce rules ops) env0]
        exact applyRulesOnce_sound D hinv rules hsound ops env0

/-- Full Verified Nested-Region Compiler:
    recursive fixpoint rewriting + recursive `@proof.*` erasure + recursive proof-witness DCE. -/
def compileVerifiedDCE (isPure : MlirOp → Bool) (rules : List LocalRule) (fuel : Nat)
    (fn : MlirFunc) : MlirFunc :=
  let ops1 := eraseProofOps (rewriteFixpoint rules fuel fn.ops)
  let ops2 := dceOps isPure ops1 fn.retVal
  { fn with ops := ops2 }

/-- Master Universal Refinement Theorem (Arbitrary Nesting Depth, ALL Functions, ALL Sound Rule Sets). -/
theorem compileVerifiedDCE_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (rules : List LocalRule) (hsound : ∀ r ∈ rules, r.Sound D)
    (fuel : Nat) (fn : MlirFunc) (args : List V) (v : V) :
    evalFunc D fn args = some v →
    evalFunc D (compileVerifiedDCE isPure rules fuel fn) args = some v := by
  intro h
  have h1 : evalFunc D { fn with ops := eraseProofOps (rewriteFixpoint rules fuel fn.ops) } args = some v := by
    simp only [evalFunc] at h ⊢
    cases hbind : bindResults Env.empty fn.args args with
    | none => rw [hbind] at h; simp at h
    | some env0 =>
        rw [hbind] at h; dsimp only at h ⊢
        rw [evalOps_eraseProofOps D hinv, rewriteFixpoint_sound D hinv rules hsound fuel fn.ops env0]
        exact h
  exact dceOps_sound D hinv isPure { fn with ops := eraseProofOps (rewriteFixpoint rules fuel fn.ops) } args v h1

/-! ## 7. Unified Multi-Dialect Plugin: `arith` + `scf.if` + `proof` (`∀ w : Nat`) -/

inductive ArithVal (w : Nat) where
  | bv (v : BitVec w)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq

def evalCmpi {w : Nat} (pred : String) (a b : BitVec w) : Option Bool :=
  match pred with
  | "eq"  => some (a == b)
  | "ne"  => some (a != b)
  | "slt" => some (BitVec.slt a b)
  | "sle" => some (BitVec.sle a b)
  | "sgt" => some (BitVec.slt b a)
  | "sge" => some (BitVec.sle b a)
  | "ult" => some (BitVec.ult a b)
  | "ule" => some (BitVec.ule a b)
  | "ugt" => some (BitVec.ult b a)
  | "uge" => some (BitVec.ule b a)
  | _     => none

def arithScfIsPure (op : MlirOp) : Bool :=
  op.isProofOp ||
  op.name == "arith.constant" || op.name == "arith.addi" ||
  op.name == "arith.subi" || op.name == "arith.muli" ||
  op.name == "arith.andi" || op.name == "arith.ori" || op.name == "arith.xori" ||
  op.name == "arith.cmpi" || op.name == "arith.select" || op.name == "scf.if"

/-- Flat operation evaluator for `arith` + `proof` over `ArithVal w`. -/
def evalArithOp (w : Nat) (op : MlirOp) (args : List (ArithVal w)) : Option (List (ArithVal w)) :=
  if op.isProofOp then
    some []
  else
    match op.name, args with
    | "arith.constant", [] =>
        match op.getIntAttr "value" with
        | some v => some [ArithVal.bv (BitVec.ofInt w v)]
        | none => none
    | "arith.addi", [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a + b)]
    | "arith.subi", [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a - b)]
    | "arith.muli", [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a * b)]
    | "arith.andi", [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a &&& b)]
    | "arith.ori",  [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a ||| b)]
    | "arith.xori", [ArithVal.bv a, ArithVal.bv b] => some [ArithVal.bv (a ^^^ b)]
    | "arith.cmpi", [ArithVal.bv a, ArithVal.bv b] =>
        match op.getStrAttr "predicate" with
        | some p => (evalCmpi p a b).map (fun c => [ArithVal.bool c])
        | none => none
    | "arith.select", [ArithVal.bool c, t, f] => some [if c then t else f]
    | _, _ => none

/-- Width-polymorphic `arith` + `scf.if` + `proof` dialect semantics over `ArithVal w`. -/
def arithScfDialect (w : Nat) : DialectSem (ArithVal w) where
  isPure := arithScfIsPure
  evalOp := evalArithOp w
  selectRegion := fun op args =>
    if op.name == "scf.if" then
      match args with
      | [ArithVal.bool b] => some (if b then 0 else 1)
      | _ => none
    else none
  valHasType := fun v ty =>
    match v, ty with
    | ArithVal.bool _, MlirType.int 1 => True
    | ArithVal.bv _, MlirType.int k => k ≠ 1
    | ArithVal.bv _, MlirType.index => True
    | _, _ => False

theorem arithScfDialect_regionInvariant (w : Nat) : (arithScfDialect w).RegionInvariant := by
  intro n o r a g1 g2 args
  rfl

/-! ## 8. Certified Universal Rewrite Rules (Work Inside Arbitrarily Nested `scf.if` Regions!) -/

def ruleAddCommCanon : LocalRule where
  name := "arith_add_comm_canon"
  rewrite := fun op =>
    match op with
    | .mk "arith.addi" [a, b] [(r, ty)] attrs [] =>
        if b < a then some (.mk "arith.addi" [b, a] [(r, ty)] attrs []) else none
    | _ => none

theorem ruleAddCommCanon_sound (w : Nat) : ruleAddCommCanon.Sound (arithScfDialect w) := by
  intro op op' env hrew
  simp only [ruleAddCommCanon] at hrew
  split at hrew
  · split at hrew
    · simp only [Option.some.injEq] at hrew
      subst hrew
      rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
      dsimp only
      simp only [MlirOp.isProofOp, MlirOp.name, lookupAll, arithScfDialect, evalArithOp]
      rename_i a b r ty _ _
      cases hva : env a <;> cases hvb : env b
      · rfl
      · rfl
      · rfl
      · rename_i va vb
        cases va <;> cases vb
        · simp [BitVec.add_comm]
        · rfl
        · rfl
        · rfl
    · simp at hrew
  · simp at hrew

def ruleMulCommCanon : LocalRule where
  name := "arith_mul_comm_canon"
  rewrite := fun op =>
    match op with
    | .mk "arith.muli" [a, b] [(r, ty)] attrs [] =>
        if b < a then some (.mk "arith.muli" [b, a] [(r, ty)] attrs []) else none
    | _ => none

theorem ruleMulCommCanon_sound (w : Nat) : ruleMulCommCanon.Sound (arithScfDialect w) := by
  intro op op' env hrew
  simp only [ruleMulCommCanon] at hrew
  split at hrew
  · split at hrew
    · simp only [Option.some.injEq] at hrew
      subst hrew
      rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
      dsimp only
      simp only [MlirOp.isProofOp, MlirOp.name, lookupAll, arithScfDialect, evalArithOp]
      rename_i a b r ty _ _
      cases hva : env a <;> cases hvb : env b
      · rfl
      · rfl
      · rfl
      · rename_i va vb
        cases va <;> cases vb
        · simp [BitVec.mul_comm]
        · rfl
        · rfl
        · rfl
    · simp at hrew
  · simp at hrew

def arithScfCanonRules : List LocalRule := [ruleAddCommCanon, ruleMulCommCanon]

/-- Universal Master Compiler Theorem for Nested-Region `arith + scf.if + proof`:
    For ALL bitwidths `w`, ALL fuel, ALL nested-region `MlirFunc`s, and ALL inputs,
    `compileVerifiedDCE arithScfIsPure arithScfCanonRules fuel fn` preserves exact semantics! -/
theorem arithScfCompiler_sound (w : Nat) (fuel : Nat) (fn : MlirFunc)
    (args : List (ArithVal w)) (v : ArithVal w) :
    evalFunc (arithScfDialect w) fn args = some v →
    evalFunc (arithScfDialect w) (compileVerifiedDCE arithScfIsPure arithScfCanonRules fuel fn) args = some v := by
  apply compileVerifiedDCE_sound (arithScfDialect w) (arithScfDialect_regionInvariant w)
  intro r hr
  simp only [arithScfCanonRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ruleAddCommCanon_sound w
  · exact ruleMulCommCanon_sound w

/-! ## 9. Symbolic Execution Lemmas (Keep `arithScfDialect w` Folded Across `scf.if` Regions) -/

theorem evalSingleOp_arithFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (ArithVal w)) :
    evalSingleOp (arithScfDialect w) (.mk name operands results attrs []) env =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      some env
    else
      match lookupAll env operands with
      | none => none
      | some args =>
          match evalArithOp w (.mk name operands results attrs []) args with
          | none => none
          | some outs => bindResults env results outs := by
  rw [evalSingleOp.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands with
    | none => rfl
    | some args =>
        dsimp only [arithScfDialect]
        cases evalArithOp w (.mk name operands results attrs []) args <;> rfl

theorem evalSingleOblig_arithFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (ArithVal w)) :
    evalSingleOblig (arithScfDialect w) (.mk name operands results attrs []) env =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      match name, operands with
      | "proof.assert_eq", [a, b] => env a = env b
      | _, _ => True
    else
      True := by
  rw [evalSingleOblig.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands <;> rfl

theorem evalSingleOp_scfIf {w : Nat} (cond : ValId) (res : List (ValId × MlirType))
    (attrs : List (String × MlirAttr)) (rThen rElse : MlirRegion) (env : Env (ArithVal w)) :
    evalSingleOp (arithScfDialect w) (.mk "scf.if" [cond] res attrs [rThen, rElse]) env =
    match env cond with
    | some (ArithVal.bool b) =>
        if b then
          match evalOps (arithScfDialect w) rThen.ops env with
          | none => none
          | some envR =>
              match lookupAll envR rThen.yields with
              | none => none
              | some outs => bindResults env res outs
        else
          match evalOps (arithScfDialect w) rElse.ops env with
          | none => none
          | some envR =>
              match lookupAll envR rElse.yields with
              | none => none
              | some outs => bindResults env res outs
    | _ => none := by
  cases rThen with | mk o1 y1 =>
  cases rElse with | mk o2 y2 =>
  rw [evalSingleOp.eq_def]
  simp only [MlirOp.isProofOp, MlirOp.name, lookupAll]
  cases hc : env cond with
  | none => rfl
  | some v =>
      cases v with
      | bv _ => simp [arithScfDialect]
      | bool b =>
          have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
          have hsel : (arithScfDialect w).selectRegion
              (.mk "scf.if" [cond] res attrs [MlirRegion.mk o1 y1, MlirRegion.mk o2 y2])
              [ArithVal.bool b] = some (if b then 0 else 1) := rfl
          cases b with
          | false =>
              simp only [hnp, hsel, Bool.false_eq_true, ↓reduceIte, getRegion?, MlirRegion.ops, MlirRegion.yields]
              cases evalOps (arithScfDialect w) o2 env with
              | none => rfl
              | some envR => dsimp only; cases lookupAll envR y2 <;> rfl
          | true =>
              simp only [hnp, hsel, Bool.false_eq_true, ↓reduceIte, getRegion?, MlirRegion.ops, MlirRegion.yields]
              cases evalOps (arithScfDialect w) o1 env with
              | none => rfl
              | some envR => dsimp only; cases lookupAll envR y1 <;> rfl

theorem evalSingleOblig_scfIf {w : Nat} (cond : ValId) (res : List (ValId × MlirType))
    (attrs : List (String × MlirAttr)) (rThen rElse : MlirRegion) (env : Env (ArithVal w)) :
    evalSingleOblig (arithScfDialect w) (.mk "scf.if" [cond] res attrs [rThen, rElse]) env =
    match env cond with
    | some (ArithVal.bool b) =>
        if b then evalObligations (arithScfDialect w) rThen.ops env
        else evalObligations (arithScfDialect w) rElse.ops env
    | _ => True := by
  cases rThen with | mk o1 y1 =>
  cases rElse with | mk o2 y2 =>
  rw [evalSingleOblig.eq_def]
  simp only [MlirOp.isProofOp, MlirOp.name, lookupAll]
  cases hc : env cond with
  | none => rfl
  | some v =>
      cases v with
      | bv _ => simp [arithScfDialect]
      | bool b =>
          have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
          have hsel : (arithScfDialect w).selectRegion
              (.mk "scf.if" [cond] res attrs [MlirRegion.mk o1 y1, MlirRegion.mk o2 y2])
              [ArithVal.bool b] = some (if b then 0 else 1) := rfl
          cases b <;> simp only [hnp, hsel, Bool.false_eq_true, ↓reduceIte, getRegion?, MlirRegion.ops]

theorem evalOps_nil_eq {V : Type} (D : DialectSem V) (env : Env V) :
    evalOps D [] env = some env := by
  rw [evalOps.eq_def]

theorem evalOps_cons_eq_bind {V : Type} (D : DialectSem V) (op : MlirOp)
    (rest : List MlirOp) (env : Env V) :
    evalOps D (op :: rest) env = (evalSingleOp D op env).bind (evalOps D rest) := by
  rw [evalOps.eq_def]; dsimp only
  cases evalSingleOp D op env <;> rfl

theorem evalFunc_eq_bind {V : Type} (D : DialectSem V) (fn : MlirFunc) (args : List V) :
    evalFunc D fn args =
      (bindResults Env.empty fn.args args).bind fun env0 =>
        (evalOps D fn.ops env0).bind fun envF => envF fn.retVal := by
  simp only [evalFunc]
  cases bindResults Env.empty fn.args args with
  | none => rfl
  | some env0 => simp only [Option.bind_some]; cases evalOps D fn.ops env0 <;> rfl

theorem option_bind_ite {α β : Type} (c : Prop) [Decidable c]
    (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  by_cases hc : c <;> simp [hc]

def optHold {α : Type} (o : Option α) (P : α → Prop) : Prop :=
  match o with
  | none => True
  | some x => P x

theorem evalObligations_nil_eq {V : Type} (D : DialectSem V) (env : Env V) :
    evalObligations D [] env = True := by
  rw [evalObligations.eq_def]

theorem evalObligations_cons_eq {V : Type} (D : DialectSem V) (op : MlirOp)
    (rest : List MlirOp) (env : Env V) :
    evalObligations D (op :: rest) env =
      (evalSingleOblig D op env ∧ optHold (evalSingleOp D op env) (evalObligations D rest)) := by
  rw [evalObligations.eq_def]; dsimp only
  cases evalSingleOp D op env <;> rfl

theorem optHold_ite {α : Type} (c : Prop) [Decidable c]
    (a b : Option α) (P : α → Prop) :
    optHold (if c then a else b) P = if c then optHold a P else optHold b P := by
  by_cases hc : c <;> simp [hc]

end MlirCore
