import MlirCore

/-!
# Stateful Multi-Dialect MLIR Memory & LICM Kernel (`formal/MlirMemCore.lean`)

Pure Lean 4 core (zero external dependencies, 0 `sorry`, 0 warnings), importing `MlirCore`
AST types (`MlirOp`, `MlirRegion`, `MlirFunc`, `MlirType`, `MlirAttr`, `Env`, `ValId`)
so pure and stateful/memory dialects share the **exact same MLIR-isomorphic IR**.

Extends `MlirCore` with **explicit mutable memory state `M` + effect-aware transformations**:

1. **Stateful Dialect Semantics (`StateDialectSem V M`)**:
   - `evalOp : MlirOp → List V → M → Option (List V × M)` (supports `memref.alloc`,
     `memref.load`, `memref.store`, as well as pure `arith.*` ops with `m' = m`).
   - `controlRegion : MlirOp → List V → Option (RegionControl V)` (`scf.if`, `scf.for`).
   - `PureSpec` contract: every op marked `isPure op = true` is **memory-independent and
     memory-preserving** (`evalOp op args m = some (outs, m') → m' = m` and produces the
     exact same `outs` for any other memory state `m2`).
2. **Stateful Proof Obligations & Universal Meta-Theorems (proved ONCE for ALL programs
   and ALL nesting depths)**:
   - `evalSingleOpS` / `evalOpsS` / `evalFuncS` threading `(env, mem)`.
   - `eraseProofsS_sound`: Recursively erasing `@proof.*` ghost ops across all nested
     `branch` and `loop` regions preserves exact `(retVal, finalMem)` semantics.
   - `dceOpsS_sound`: **Effect-aware recursive region-aware DCE** eliminates `@proof.*`
     ops AND dead **pure** ops (like dead proof witnesses), while **strictly preserving**
     all effectful ops (`memref.store`, `memref.alloc`, and any `scf.if`/`scf.for` whose
     body contains an effectful op!).
   - **`licmOpsS_sound` (Loop-Invariant Code Motion!)**:
     For ANY `scf.for` loop whose body has leading pure, total, loop-invariant ops
     (ops that are `isPure`, have no regions, do not reference loop block args `%iv` /
     `iter_args`, and whose operands are all defined in the enclosing scope `defined`
     and whose result names are fresh w.r.t. `defined` and loop args), hoisting them
     out of the loop BEFORE the `scf.for` preserves exact `(retVal, finalMem)` semantics
     — **even when the loop executes 0 times (via `PureTotal`) or mutates `memref` memory
     on every iteration (via `PureSpec` memory-independence)!**
   - `compileVerifiedState_sound`: Master stateful pipeline combining:
     1. Ghost `@proof.*` erasure (`eraseProofOps`),
     2. Effect-aware recursive DCE (`dceOps`),
     3. Certified Loop-Invariant Code Motion (`licmOpsS`).
3. **Executable `arith + scf + memref + proof` Multi-Dialect Plugin (`memArithDialect w`)**:
   - Concrete heap `MemHeap w` with typed 1D `memref<N x iW>` buffers (`alloc`, `load`,
     `store` with bounds checking), `BitVec w`, `Bool`, `Index`, `RefId`.
   - Proves `memArithDialect_pureSpec`, `memArithDialect_regionInvariant`, and
     `memArithCompiler_sound` for ALL bitwidths `w : Nat`, ALL programs, and ALL loop bounds!
-/

namespace MlirMemCore
open MlirCore

/-! ## 1. Stateful Dialect Semantics & Effect Soundness Contracts -/

/-- Stateful pluggable dialect semantics over value domain `V` and memory state `M`. -/
structure StateDialectSem (V M : Type) where
  initMem       : M
  isPure        : MlirOp → Bool
  evalOp        : MlirOp → List V → M → Option (List V × M)
  controlRegion : MlirOp → List V → Option (RegionControl V) := fun _ _ => none
  valHasType    : V → MlirType → Prop := fun _ _ => True

def argsMatchTypesS {V M : Type} (D : StateDialectSem V M) :
    List (ValId × MlirType) → List V → Prop
  | [], [] => True
  | (_, ty) :: ps, v :: vs => D.valHasType v ty ∧ argsMatchTypesS D ps vs
  | _, _ => False

def StateDialectSem.RegionInvariant {V M : Type} (D : StateDialectSem V M) : Prop :=
  ∀ n o r a g1 g2 args,
    D.controlRegion (.mk n o r a g1) args = D.controlRegion (.mk n o r a g2) args

/-- Soundness contract for `D.isPure`:
    1. Every pure flat op leaves memory unchanged AND yields the same results in any memory.
    2. A region-bearing op can only be marked `isPure` if every op inside its regions is `isPure`.
    (For simplicity and zero false-hoisting, `isHoistable` ops are flat pure ops.) -/
structure StateDialectSem.EffectSound {V M : Type} (D : StateDialectSem V M) : Prop where
  pure_flat_mem : ∀ op args m outs m',
    D.isPure op = true →
    op.regions = [] →
    D.evalOp op args m = some (outs, m') →
    m' = m ∧ ∀ m2, D.evalOp op args m2 = some (outs, m2)
  pure_region_body : ∀ n o r a gs,
    D.isPure (.mk n o r a gs) = true →
    ∀ reg ∈ gs, ∀ inner ∈ reg.ops, D.isPure inner = true

/-! ## 2. Stateful Nested-Region Operational Semantics `(Env V × M)` -/

/-- Stateful loop runner threading both `acc : List V` and mutable memory `m : M`. -/
def runLoopS {V M : Type} (step : Env V → M → Option (Env V × M))
    (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (outerEnv : Env V) : List V → List V → M → Option (List V × M)
  | [], acc, m => some (acc, m)
  | iv :: rest, acc, m =>
      match bindResults outerEnv rargs (iv :: acc) with
      | none => none
      | some envB =>
          match step envB m with
          | none => none
          | some (envR, m1) =>
              match lookupAll envR ryields with
              | none => none
              | some nextAcc => runLoopS step rargs ryields outerEnv rest nextAcc m1

theorem runLoopS_congr {V M : Type} (s1 s2 : Env V → M → Option (Env V × M))
    (heq : ∀ e m, s1 e m = s2 e m)
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (outerEnv : Env V) :
    ∀ iters acc m,
      runLoopS s1 rargs ryields outerEnv iters acc m =
      runLoopS s2 rargs ryields outerEnv iters acc m
  | [], _, _ => rfl
  | iv :: rest, acc, m => by
      simp only [runLoopS]
      cases bindResults outerEnv rargs (iv :: acc) with
      | none => rfl
      | some envB =>
          dsimp only
          rw [heq envB m]
          cases s2 envB m with
          | none => rfl
          | some res =>
              rcases res with ⟨envR, m1⟩
              dsimp only
              cases lookupAll envR ryields with
              | none => rfl
              | some nextAcc =>
                  exact runLoopS_congr s1 s2 heq rargs ryields outerEnv rest nextAcc m1

mutual
  def evalSingleOpS {V M : Type} (D : StateDialectSem V M)
      (op : MlirOp) (env : Env V) (m : M) : Option (Env V × M) :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          some (env, m)
        else
          match lookupAll env operands with
          | none => none
          | some args =>
              match regions with
              | [] =>
                  match D.evalOp op0 args m with
                  | none => none
                  | some (outs, m') =>
                      match bindResults env results outs with
                      | none => none
                      | some env' => some (env', m')
              | r0 :: rs =>
                  match D.controlRegion op0 args with
                  | none => none
                  | some (.branch ridx bargs) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => none
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match bindResults env rargs bargs with
                          | none => none
                          | some envB =>
                              match evalOpsS D rops envB m with
                              | none => none
                              | some (envR, m') =>
                                  match lookupAll envR ryields with
                                  | none => none
                                  | some outs =>
                                      match bindResults env results outs with
                                      | none => none
                                      | some env' => some (env', m')
                  | some (.loop ridx iters initAcc) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => none
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields env iters initAcc m with
                          | none => none
                          | some (outs, m') =>
                              match bindResults env results outs with
                              | none => none
                              | some env' => some (env', m')
  termination_by sizeOf op

  def evalOpsS {V M : Type} (D : StateDialectSem V M)
      (ops : List MlirOp) (env : Env V) (m : M) : Option (Env V × M) :=
    match ops with
    | [] => some (env, m)
    | op :: rest =>
        match evalSingleOpS D op env m with
        | none => none
        | some (env', m') => evalOpsS D rest env' m'
  termination_by sizeOf ops
end

def evalFuncS {V M : Type} (D : StateDialectSem V M) (fn : MlirFunc) (args : List V) : Option V :=
  match bindResults Env.empty fn.args args with
  | none => none
  | some env0 =>
      match evalOpsS D fn.ops env0 D.initMem with
      | none => none
      | some (envF, _) => envF fn.retVal

theorem evalOpsS_append {V M : Type} (D : StateDialectSem V M) :
    ∀ (xs ys : List MlirOp) (env : Env V) (m : M),
      evalOpsS D (xs ++ ys) env m =
      match evalOpsS D xs env m with
      | none => none
      | some (env', m') => evalOpsS D ys env' m'
  | [], ys, env, m => by
      have h0 : evalOpsS D [] env m = some (env, m) := by rw [evalOpsS.eq_def]
      simp only [List.nil_append, h0]
  | x :: xs, ys, env, m => by
      simp only [List.cons_append]
      rw [evalOpsS.eq_def, evalOpsS.eq_def]
      dsimp only
      cases evalSingleOpS D x env m with
      | none => rfl
      | some res =>
          rcases res with ⟨env', m'⟩
          exact evalOpsS_append D xs ys env' m'

/-! ## 3. Stateful Path- & Iteration-Sensitive Proof Obligations -/

def runLoopObligsS {V M : Type} (step : Env V → M → Option (Env V × M))
    (check : Env V → M → Prop)
    (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (outerEnv : Env V) : List V → List V → M → Prop
  | [], _, _ => True
  | iv :: rest, acc, m =>
      match bindResults outerEnv rargs (iv :: acc) with
      | none => True
      | some envB =>
          check envB m ∧
          match step envB m with
          | none => True
          | some (envR, m1) =>
              match lookupAll envR ryields with
              | none => True
              | some nextAcc => runLoopObligsS step check rargs ryields outerEnv rest nextAcc m1

theorem runLoopObligsS_of_invariant {V M : Type}
    (step : Env V → M → Option (Env V × M)) (check : Env V → M → Prop)
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (outerEnv : Env V)
    (Inv : List V → M → Prop)
    (hstep : ∀ iv acc m envB, Inv acc m → bindResults outerEnv rargs (iv :: acc) = some envB →
               check envB m ∧
               ∀ envR m1 nextAcc, step envB m = some (envR, m1) →
                 lookupAll envR ryields = some nextAcc → Inv nextAcc m1) :
    ∀ iters acc m, Inv acc m → runLoopObligsS step check rargs ryields outerEnv iters acc m
  | [], _, _, _ => trivial
  | iv :: rest, acc, m, hinv => by
      simp only [runLoopObligsS]
      cases hbd : bindResults outerEnv rargs (iv :: acc) with
      | none => trivial
      | some envB =>
          dsimp only
          rcases hstep iv acc m envB hinv hbd with ⟨hchk, hnext⟩
          refine ⟨hchk, ?_⟩
          cases hst : step envB m with
          | none => trivial
          | some res =>
              rcases res with ⟨envR, m1⟩
              dsimp only
              cases hlu : lookupAll envR ryields with
              | none => trivial
              | some nextAcc =>
                  dsimp only
                  exact runLoopObligsS_of_invariant step check rargs ryields outerEnv Inv hstep
                    rest nextAcc m1 (hnext envR m1 nextAcc hst hlu)

mutual
  def evalSingleObligS {V M : Type} (D : StateDialectSem V M)
      (op : MlirOp) (env : Env V) (m : M) : Prop :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          match name, operands with
          | "proof.assert_eq", [a, b] => env a = env b
          | "proof.budget", _ => budgetOblig op0
          | _, _ => True
        else
          match lookupAll env operands with
          | none => True
          | some args =>
              match regions with
              | [] => True
              | r0 :: rs =>
                  match D.controlRegion op0 args with
                  | none => True
                  | some (.branch ridx bargs) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => True
                      | some (MlirRegion.mk rargs rops _) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match bindResults env rargs bargs with
                          | none => True
                          | some envB => evalObligationsS D rops envB m
                  | some (.loop ridx iters initAcc) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => True
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          runLoopObligsS (fun e mem => evalOpsS D rops e mem)
                            (fun e mem => evalObligationsS D rops e mem)
                            rargs ryields env iters initAcc m
  termination_by sizeOf op

  def evalObligationsS {V M : Type} (D : StateDialectSem V M)
      (ops : List MlirOp) (env : Env V) (m : M) : Prop :=
    match ops with
    | [] => True
    | op :: rest =>
        evalSingleObligS D op env m ∧
        match evalSingleOpS D op env m with
        | none => True
        | some (env', m') => evalObligationsS D rest env' m'
  termination_by sizeOf ops
end

def funcObligationsHoldS {V M : Type} (D : StateDialectSem V M) (fn : MlirFunc) : Prop :=
  ∀ (args : List V) (env0 : Env V),
    argsMatchTypesS D fn.args args →
    bindResults Env.empty fn.args args = some env0 →
    evalObligationsS D fn.ops env0 D.initMem

/-! ## 4. Stateful Universal Meta-Theorem 1: Ghost `@proof.*` Erasure -/

mutual
  theorem evalSingleOpS_eraseProofOp {V M : Type} (D : StateDialectSem V M)
      (hinv : D.RegionInvariant) (op : MlirOp) (env : Env V) (m : M) :
      evalSingleOpS D (eraseProofOp op) env m = evalSingleOpS D op env m := by
    cases op with
    | mk name operands results attrs regions =>
        simp only [eraseProofOp]
        rw [evalSingleOpS.eq_def, evalSingleOpS.eq_def]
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
                  cases D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                  | none => rfl
                  | some ctrl =>
                      cases ctrl with
                      | branch ridx bargs =>
                          dsimp only
                          have hgr := getRegion?_eraseProofRegions (r0 :: rs) ridx
                          simp only [eraseProofRegions] at hgr
                          rw [hgr]
                          cases hget : getRegion? (r0 :: rs) ridx with
                          | none => rfl
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                    have h1 := getRegion?_mem hget
                                    simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                    omega
                                  simp only [Option.map_some, eraseProofRegion]
                                  cases bindResults env rargs bargs with
                                  | none => rfl
                                  | some envB =>
                                      dsimp only
                                      rw [evalOpsS_eraseProofOps D hinv rops envB m]
                      | loop ridx iters initAcc =>
                          dsimp only
                          have hgr := getRegion?_eraseProofRegions (r0 :: rs) ridx
                          simp only [eraseProofRegions] at hgr
                          rw [hgr]
                          cases hget : getRegion? (r0 :: rs) ridx with
                          | none => rfl
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                    have h1 := getRegion?_mem hget
                                    simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                    omega
                                  simp only [Option.map_some, eraseProofRegion]
                                  have hloop := runLoopS_congr
                                    (fun e mem => evalOpsS D (eraseProofOps rops) e mem)
                                    (fun e mem => evalOpsS D rops e mem)
                                    (fun e mem => evalOpsS_eraseProofOps D hinv rops e mem)
                                    rargs ryields env iters initAcc m
                                  rw [hloop]
  termination_by sizeOf op

  theorem evalOpsS_eraseProofOps {V M : Type} (D : StateDialectSem V M)
      (hinv : D.RegionInvariant) (ops : List MlirOp) (env : Env V) (m : M) :
      evalOpsS D (eraseProofOps ops) env m = evalOpsS D ops env m := by
    cases ops with
    | nil => rfl
    | cons op rest =>
        simp only [eraseProofOps]
        cases hp : op.isProofOp
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalOpsS.eq_def, evalOpsS.eq_def]
          dsimp only
          rw [evalSingleOpS_eraseProofOp D hinv op env m]
          cases evalSingleOpS D op env m with
          | none => rfl
          | some res =>
              rcases res with ⟨env', m'⟩
              exact evalOpsS_eraseProofOps D hinv rest env' m'
        · simp only [↓reduceIte]
          have hnoop : evalSingleOpS D op env m = some (env, m) := by
            cases op with
            | mk n o r a g =>
                rw [evalSingleOpS.eq_def]; dsimp only; simp only [hp, ↓reduceIte]
          have hrhs : evalOpsS D (op :: rest) env m = evalOpsS D rest env m := by
            rw [evalOpsS.eq_def]; dsimp only; rw [hnoop]
          rw [hrhs]
          exact evalOpsS_eraseProofOps D hinv rest env m
  termination_by sizeOf ops
end

/-! ## 5. Stateful Universal Meta-Theorem 2: Effect-Aware Recursive Region DCE -/

theorem runLoopS_pure_mem {V M : Type} (step : Env V → M → Option (Env V × M))
    (hstep : ∀ e m e' m', step e m = some (e', m') → m' = m)
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (outerEnv : Env V) :
    ∀ iters acc m outs m',
      runLoopS step rargs ryields outerEnv iters acc m = some (outs, m') →
      m' = m
  | [], _, _, _, _, h => by
      simp only [runLoopS, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | iv :: rest, acc, m, outs, m', h => by
      simp only [runLoopS] at h
      cases hbd : bindResults outerEnv rargs (iv :: acc) with
      | none => rw [hbd] at h; simp at h
      | some envB =>
          rw [hbd] at h; dsimp only at h
          cases hst : step envB m with
          | none => rw [hst] at h; simp at h
          | some res =>
              rcases res with ⟨envR, m1⟩
              rw [hst] at h; dsimp only at h
              have hm1 : m1 = m := hstep envB m envR m1 hst
              rw [hm1] at h
              cases hlu : lookupAll envR ryields with
              | none => rw [hlu] at h; simp at h
              | some nextAcc =>
                  rw [hlu] at h; dsimp only at h
                  exact runLoopS_pure_mem step hstep rargs ryields outerEnv rest nextAcc m outs m' h

theorem getRegion?_in_list :
    ∀ (rs : List MlirRegion) (i : Nat) (r : MlirRegion),
      getRegion? rs i = some r → r ∈ rs
  | [], _, _, h => by simp [getRegion?] at h
  | x :: _, 0, _, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h; exact List.Mem.head _
  | _ :: xs, k + 1, r, h => by
      simp only [getRegion?] at h
      exact List.Mem.tail _ (getRegion?_in_list xs k r h)

mutual
  theorem evalSingleOpS_pure_preserves_mem {V M : Type} (D : StateDialectSem V M)
      (heff : D.EffectSound) (op : MlirOp) (env env' : Env V) (m m' : M)
      (hpure : D.isPure op = true)
      (h : evalSingleOpS D op env m = some (env', m')) :
      m' = m := by
    cases op with
    | mk name operands results attrs regions =>
        rw [evalSingleOpS.eq_def] at h
        dsimp only at h
        cases hp : (MlirOp.mk name operands results attrs regions).isProofOp
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          cases hlu : lookupAll env operands with
          | none => rw [hlu] at h; simp at h
          | some args =>
              rw [hlu] at h; dsimp only at h
              cases regions with
              | nil =>
                  cases hev : D.evalOp (.mk name operands results attrs []) args m with
                  | none => rw [hev] at h; simp at h
                  | some res =>
                      rcases res with ⟨outs, m1⟩
                      rw [hev] at h; dsimp only at h
                      have hm1 := (heff.pure_flat_mem _ args m outs m1 hpure rfl hev).1
                      cases hbd : bindResults env results outs with
                      | none => rw [hbd] at h; simp at h
                      | some e1 =>
                          rw [hbd] at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          rw [← h.2, hm1]
              | cons r0 rs =>
                  cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                  | none => rw [hctrl] at h; simp at h
                  | some ctrl =>
                      rw [hctrl] at h; dsimp only at h
                      cases ctrl with
                      | branch ridx bargs =>
                          dsimp only at h
                          cases hgr : getRegion? (r0 :: rs) ridx with
                          | none => rw [hgr] at h; simp at h
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  rw [hgr] at h; dsimp only at h
                                  have _hsz : sizeOf rops < sizeOf (MlirOp.mk name operands results attrs (r0 :: rs)) := by
                                    have h1 := getRegion?_mem hgr
                                    simp only [MlirOp.mk.sizeOf_spec, List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1 ⊢
                                    omega
                                  have hreg_mem : MlirRegion.mk rargs rops ryields ∈ (r0 :: rs) :=
                                    getRegion?_in_list (r0 :: rs) ridx _ hgr
                                  have hall := heff.pure_region_body name operands results attrs (r0 :: rs) hpure _ hreg_mem
                                  cases hbd : bindResults env rargs bargs with
                                  | none => rw [hbd] at h; simp at h
                                  | some envB =>
                                      rw [hbd] at h; dsimp only at h
                                      cases hevr : evalOpsS D rops envB m with
                                      | none => rw [hevr] at h; simp at h
                                      | some res =>
                                          rcases res with ⟨envR, m1⟩
                                          rw [hevr] at h; dsimp only at h
                                          have hm1 := evalOpsS_pure_preserves_mem D heff rops envB envR m m1 hall hevr
                                          cases hluy : lookupAll envR ryields with
                                          | none => rw [hluy] at h; simp at h
                                          | some outs =>
                                              rw [hluy] at h; dsimp only at h
                                              cases hbdr : bindResults env results outs with
                                              | none => rw [hbdr] at h; simp at h
                                              | some e1 =>
                                                  rw [hbdr] at h
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                  rw [← h.2, hm1]
                      | loop ridx iters initAcc =>
                          dsimp only at h
                          cases hgr : getRegion? (r0 :: rs) ridx with
                          | none => rw [hgr] at h; simp at h
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  rw [hgr] at h; dsimp only at h
                                  have _hsz : sizeOf rops < sizeOf (MlirOp.mk name operands results attrs (r0 :: rs)) := by
                                    have h1 := getRegion?_mem hgr
                                    simp only [MlirOp.mk.sizeOf_spec, List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1 ⊢
                                    omega
                                  have hreg_mem : MlirRegion.mk rargs rops ryields ∈ (r0 :: rs) :=
                                    getRegion?_in_list (r0 :: rs) ridx _ hgr
                                  have hall := heff.pure_region_body name operands results attrs (r0 :: rs) hpure _ hreg_mem
                                  cases hlp : runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields env iters initAcc m with
                                  | none => rw [hlp] at h; simp at h
                                  | some res =>
                                      rcases res with ⟨outs, m1⟩
                                      rw [hlp] at h; dsimp only at h
                                      have hm1 := runLoopS_pure_mem
                                        (fun e mem => evalOpsS D rops e mem)
                                        (fun e mem e' m' hev => evalOpsS_pure_preserves_mem D heff rops e e' mem m' hall hev)
                                        rargs ryields env iters initAcc m outs m1 hlp
                                      cases hbdr : bindResults env results outs with
                                      | none => rw [hbdr] at h; simp at h
                                      | some e1 =>
                                          rw [hbdr] at h
                                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                                          rw [← h.2, hm1]
        · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
  termination_by sizeOf op

  theorem evalOpsS_pure_preserves_mem {V M : Type} (D : StateDialectSem V M)
      (heff : D.EffectSound) (ops : List MlirOp) (env env' : Env V) (m m' : M)
      (hall : ∀ op ∈ ops, D.isPure op = true)
      (h : evalOpsS D ops env m = some (env', m')) :
      m' = m := by
    cases ops with
    | nil =>
        rw [evalOpsS.eq_def] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.symm
    | cons op rest =>
        rw [evalOpsS.eq_def] at h
        dsimp only at h
        cases hso : evalSingleOpS D op env m with
        | none => rw [hso] at h; simp at h
        | some res =>
            rcases res with ⟨e1, m1⟩
            rw [hso] at h; dsimp only at h
            have hm1 := evalSingleOpS_pure_preserves_mem D heff op env e1 m m1
              (hall op (List.Mem.head _)) hso
            rw [hm1] at h
            exact evalOpsS_pure_preserves_mem D heff rest e1 env' m m'
              (fun o ho => hall o (List.Mem.tail _ ho)) h
  termination_by sizeOf ops
end

theorem evalSingleOpS_preserves_other {V M : Type} (D : StateDialectSem V M)
    (op : MlirOp) (env env' : Env V) (m m' : M) (v : ValId)
    (h : evalSingleOpS D op env m = some (env', m'))
    (hnot : op.results.any (fun r => r.1 == v) = false) :
    env' v = env v := by
  cases op with
  | mk name operands results attrs regions =>
      rw [evalSingleOpS.eq_def] at h
      dsimp only [MlirOp.results] at h hnot
      cases hp : (MlirOp.mk name operands results attrs regions).isProofOp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        cases hlu : lookupAll env operands with
        | none => rw [hlu] at h; simp at h
        | some args =>
            rw [hlu] at h; dsimp only at h
            cases regions with
            | nil =>
                cases hev : D.evalOp (.mk name operands results attrs []) args m with
                | none => rw [hev] at h; simp at h
                | some res =>
                    rcases res with ⟨outs, m1⟩
                    rw [hev] at h; dsimp only at h
                    cases hbd : bindResults env results outs with
                    | none => rw [hbd] at h; simp at h
                    | some e1 =>
                        rw [hbd] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rw [← h.1]
                        exact bindResults_preserves_other results outs env e1 v hbd hnot
            | cons r0 rs =>
                cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                | none => rw [hctrl] at h; simp at h
                | some ctrl =>
                    rw [hctrl] at h; dsimp only at h
                    cases ctrl with
                    | branch ridx bargs =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hbd : bindResults env rargs bargs with
                          | none => rw [hbd] at h; simp at h
                          | some envB =>
                              rw [hbd] at h; dsimp only at h
                              cases hevr : evalOpsS D rops envB m with
                              | none => rw [hevr] at h; simp at h
                              | some res =>
                                  rcases res with ⟨envR, m1⟩
                                  rw [hevr] at h; dsimp only at h
                                  cases hluy : lookupAll envR ryields with
                                  | none => rw [hluy] at h; simp at h
                                  | some outs =>
                                      rw [hluy] at h; dsimp only at h
                                      cases hbdr : bindResults env results outs with
                                      | none => rw [hbdr] at h; simp at h
                                      | some e1 =>
                                          rw [hbdr] at h
                                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                                          rw [← h.1]
                                          exact bindResults_preserves_other results outs env e1 v hbdr hnot
                    | loop ridx iters initAcc =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hlp : runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields env iters initAcc m with
                          | none => rw [hlp] at h; simp at h
                          | some res =>
                              rcases res with ⟨outs, m1⟩
                              rw [hlp] at h; dsimp only at h
                              cases hbdr : bindResults env results outs with
                              | none => rw [hbdr] at h; simp at h
                              | some e1 =>
                                  rw [hbdr] at h
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                  rw [← h.1]
                                  exact bindResults_preserves_other results outs env e1 v hbdr hnot
      · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]

theorem runLoopS_dce_sound {V M : Type}
    (step1 step2 : Env V → M → Option (Env V × M))
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (liveIn : List ValId)
    (hstep : ∀ eb1 eb2 er1 m m1,
      EnvAgreeOn liveIn eb1 eb2 →
      step1 eb1 m = some (er1, m1) →
      ∃ er2, step2 eb2 m = some (er2, m1) ∧ EnvAgreeOn ryields er1 er2)
    (e1 e2 : Env V)
    (hag_free : EnvAgreeOn (liveIn.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2) :
    ∀ iters acc m outs m',
      runLoopS step1 rargs ryields e1 iters acc m = some (outs, m') →
      runLoopS step2 rargs ryields e2 iters acc m = some (outs, m')
  | [], _, _, _, _, h => h
  | iv :: rest, acc, m, outs, m', h => by
      simp only [runLoopS] at h ⊢
      cases hbd1 : bindResults e1 rargs (iv :: acc) with
      | none => rw [hbd1] at h; simp at h
      | some eb1 =>
          rw [hbd1] at h; dsimp only at h
          rcases bindResults_agree_filtered rargs (iv :: acc) liveIn e1 e2 eb1 hag_free hbd1 with
            ⟨eb2, hbd2, hagB⟩
          rw [hbd2]; dsimp only
          cases hs1 : step1 eb1 m with
          | none => rw [hs1] at h; simp at h
          | some res =>
              rcases res with ⟨er1, m1⟩
              rw [hs1] at h; dsimp only at h
              rcases hstep eb1 eb2 er1 m m1 hagB hs1 with ⟨er2, hs2, hagR⟩
              rw [hs2]; dsimp only
              have hlu_eq : lookupAll er2 ryields = lookupAll er1 ryields :=
                (lookupAll_agree ryields er1 er2 hagR).symm
              rw [hlu_eq]
              cases hlu : lookupAll er1 ryields with
              | none => rw [hlu] at h; simp at h
              | some nextAcc =>
                  rw [hlu] at h; dsimp only at h
                  exact runLoopS_dce_sound step1 step2 rargs ryields liveIn hstep e1 e2 hag_free
                    rest nextAcc m1 outs m' h

theorem dceGoS_sound {V M : Type} (D : StateDialectSem V M)
    (hinv : D.RegionInvariant) (heff : D.EffectSound)
    (ops : List MlirOp) (live : List ValId) (e1 e2 e1' : Env V) (m m' : M) :
    EnvAgreeOn (dceGo D.isPure ops live).2 e1 e2 →
    evalOpsS D ops e1 m = some (e1', m') →
    ∃ e2', evalOpsS D (dceGo D.isPure ops live).1 e2 m = some (e2', m') ∧ EnvAgreeOn live e1' e2' := by
  cases ops with
  | nil =>
      intro hag h
      rw [dceGo.eq_def] at hag ⊢
      rw [evalOpsS.eq_def] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨e2, rfl, hag⟩
  | cons op rest =>
      cases op with
      | mk name operands results attrs regions =>
          intro hag h
          let op := MlirOp.mk name operands results attrs regions
          change EnvAgreeOn (dceGo D.isPure (op :: rest) live).2 e1 e2 at hag
          change evalOpsS D (op :: rest) e1 m = some (e1', m') at h
          change ∃ e2', evalOpsS D (dceGo D.isPure (op :: rest) live).1 e2 m = some (e2', m') ∧ EnvAgreeOn live e1' e2'
          rw [dceGo.eq_def] at hag ⊢
          rw [evalOpsS.eq_def] at h
          dsimp only at hag h ⊢
          cases hp : op.isProofOp
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hag ⊢
            cases hso : evalSingleOpS D op e1 m with
            | none => rw [hso] at h; simp at h
            | some res =>
                rcases res with ⟨e1_1, m1⟩
                rw [hso] at h; dsimp only at h
                cases hkeep : (!D.isPure op || op.results.any (fun r => (dceGo D.isPure rest live).2.contains r.1))
                · simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at hag ⊢
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hkeep
                  have hm1 : m1 = m := evalSingleOpS_pure_preserves_mem D heff op e1 e1_1 m m1 hkeep.1 hso
                  rw [hm1] at hso h
                  have hnot_any : ∀ v, (dceGo D.isPure rest live).2.contains v = true →
                      op.results.any (fun r => r.1 == v) = false := by
                    intro v hv
                    have hno := hkeep.2
                    cases hres : op.results.any (fun r => r.1 == v)
                    · rfl
                    · rw [List.any_eq_true] at hres
                      rcases hres with ⟨r, hr_mem, hr_eq⟩
                      have hrv : r.1 = v := eq_of_beq hr_eq
                      subst hrv
                      have htrue : op.results.any (fun r => (dceGo D.isPure rest live).2.contains r.1) = true :=
                        List.any_eq_true.mpr ⟨r, hr_mem, hv⟩
                      rw [htrue] at hno
                      simp at hno
                  have hag1 : EnvAgreeOn (dceGo D.isPure rest live).2 e1_1 e2 := by
                    intro v hv
                    rw [evalSingleOpS_preserves_other D op e1 e1_1 m m v hso (hnot_any v hv)]
                    exact hag v hv
                  exact dceGoS_sound D hinv heff rest live e1_1 e2 e1' m m' hag1 h
                · simp only [hkeep, ↓reduceIte] at hag ⊢
                  dsimp only [op] at hag hso ⊢
                  have hag_ops : ∀ v, operands.contains v = true → e1 v = e2 v := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.true_or])
                  have hag_regs : EnvAgreeOn (dceRegions D.isPure regions).2 e1 e2 := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.or_true, Bool.true_or])
                  have hag_after : EnvAgreeOn (dceGo D.isPure rest live).2 e1 e2 := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.or_true])
                  have hlu_eq : lookupAll e2 operands = lookupAll e1 operands :=
                    (lookupAll_agree operands e1 e2 hag_ops).symm
                  rw [evalSingleOpS.eq_def] at hso
                  dsimp only at hso
                  have hp' : (MlirOp.mk name operands results attrs regions).isProofOp = false := hp
                  simp only [hp', Bool.false_eq_true, ↓reduceIte] at hso
                  cases hlu : lookupAll e1 operands with
                  | none => rw [hlu] at hso; simp at hso
                  | some args =>
                      rw [hlu] at hso; dsimp only at hso
                      rw [evalOpsS.eq_def]; dsimp only
                      rw [evalSingleOpS.eq_def]; dsimp only
                      have hp2 : (MlirOp.mk name operands results attrs (dceRegions D.isPure regions).1).isProofOp = false := hp'
                      simp only [hp2, Bool.false_eq_true, ↓reduceIte, hlu_eq, hlu]
                      cases regions with
                      | nil =>
                          simp only [dceRegions_nil]
                          cases hev : D.evalOp (.mk name operands results attrs []) args m with
                          | none => rw [hev] at hso; simp at hso
                          | some resEv =>
                              rcases resEv with ⟨outs, m2⟩
                              rw [hev] at hso; dsimp only at hso
                              cases hbd1 : bindResults e1 results outs with
                              | none => rw [hbd1] at hso; simp at hso
                              | some eb1 =>
                                  rw [hbd1] at hso
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hso
                                  rcases hso with ⟨heq1, heq2⟩
                                  rw [← heq1, ← heq2] at h
                                  rcases bindResults_agree results outs (dceGo D.isPure rest live).2 e1 e2 eb1 hag_after hbd1 with
                                    ⟨e2_1, hbd2, hag1⟩
                                  simp only [hbd2]
                                  exact dceGoS_sound D hinv heff rest live eb1 e2_1 e1' m2 m' hag1 h
                      | cons r0 rs =>
                          simp only [dceRegions_cons_nonempty]
                          rw [hinv name operands results attrs
                                ((dceRegion D.isPure r0).1 :: (dceRegions D.isPure rs).1) (r0 :: rs) args]
                          cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                          | none => rw [hctrl] at hso; simp at hso
                          | some ctrl =>
                              rw [hctrl] at hso; dsimp only at hso
                              cases ctrl with
                              | branch ridx bargs =>
                                  dsimp only at hso
                                  cases hgr : getRegion? (r0 :: rs) ridx with
                                  | none => rw [hgr] at hso; simp at hso
                                  | some reg =>
                                      cases reg with
                                      | mk rargs rops ryields =>
                                          rw [hgr] at hso; dsimp only at hso
                                          rcases getRegion?_dceRegions D.isPure (r0 :: rs) ridx (.mk rargs rops ryields) hgr with ⟨hgr2, hsub⟩
                                          simp only [dceRegions_cons_nonempty, dceRegion] at hgr2 hsub
                                          have _hsz : sizeOf rops < 1 + (1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs)) + sizeOf rest := by
                                            have h1 := getRegion?_mem hgr
                                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                            omega
                                          dsimp only
                                          rw [hgr2]
                                          dsimp only
                                          cases hbdB1 : bindResults e1 rargs bargs with
                                          | none => rw [hbdB1] at hso; simp at hso
                                          | some envB1 =>
                                              rw [hbdB1] at hso; dsimp only at hso
                                              have hag_free : EnvAgreeOn ((dceGo D.isPure rops ryields).2.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2 := by
                                                intro v hv; exact hag_regs v (hsub v hv)
                                              rcases bindResults_agree_filtered rargs bargs (dceGo D.isPure rops ryields).2 e1 e2 envB1 hag_free hbdB1 with
                                                ⟨envB2, hbdB2, hagB⟩
                                              rw [hbdB2]; dsimp only
                                              cases hevr : evalOpsS D rops envB1 m with
                                              | none => rw [hevr] at hso; simp at hso
                                              | some resR =>
                                                  rcases resR with ⟨envR1, m2⟩
                                                  rw [hevr] at hso; dsimp only at hso
                                                  rcases dceGoS_sound D hinv heff rops ryields envB1 envB2 envR1 m m2 hagB hevr with
                                                    ⟨envR2, hevr2, hagR⟩
                                                  rw [hevr2]; dsimp only
                                                  have hluy_eq : lookupAll envR2 ryields = lookupAll envR1 ryields :=
                                                    (lookupAll_agree ryields envR1 envR2 hagR).symm
                                                  rw [hluy_eq]
                                                  cases hluy : lookupAll envR1 ryields with
                                                  | none => rw [hluy] at hso; simp at hso
                                                  | some outs =>
                                                      rw [hluy] at hso; dsimp only at hso
                                                      cases hbd1 : bindResults e1 results outs with
                                                      | none => rw [hbd1] at hso; simp at hso
                                                      | some eb1 =>
                                                          rw [hbd1] at hso
                                                          simp only [Option.some.injEq, Prod.mk.injEq] at hso
                                                          rcases hso with ⟨heq1, heq2⟩
                                                          rw [← heq1, ← heq2] at h
                                                          rcases bindResults_agree results outs (dceGo D.isPure rest live).2 e1 e2 eb1 hag_after hbd1 with
                                                            ⟨e2_1, hbd2, hag1⟩
                                                          dsimp only
                                                          rw [hbd2]; dsimp only
                                                          exact dceGoS_sound D hinv heff rest live eb1 e2_1 e1' m2 m' hag1 h
                              | loop ridx iters initAcc =>
                                  dsimp only at hso
                                  cases hgr : getRegion? (r0 :: rs) ridx with
                                  | none => rw [hgr] at hso; simp at hso
                                  | some reg =>
                                      cases reg with
                                      | mk rargs rops ryields =>
                                          rw [hgr] at hso; dsimp only at hso
                                          rcases getRegion?_dceRegions D.isPure (r0 :: rs) ridx (.mk rargs rops ryields) hgr with ⟨hgr2, hsub⟩
                                          simp only [dceRegions_cons_nonempty, dceRegion] at hgr2 hsub
                                          have _hsz : sizeOf rops < 1 + (1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs)) + sizeOf rest := by
                                            have h1 := getRegion?_mem hgr
                                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                            omega
                                          dsimp only
                                          rw [hgr2]
                                          dsimp only
                                          cases hlp1 : runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields e1 iters initAcc m with
                                          | none => rw [hlp1] at hso; simp at hso
                                          | some resL =>
                                              rcases resL with ⟨outs, m2⟩
                                              rw [hlp1] at hso; dsimp only at hso
                                              have hag_free : EnvAgreeOn ((dceGo D.isPure rops ryields).2.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2 := by
                                                intro v hv; exact hag_regs v (hsub v hv)
                                              have hlp2 : runLoopS (fun e mem => evalOpsS D (dceGo D.isPure rops ryields).1 e mem) rargs ryields e2 iters initAcc m = some (outs, m2) :=
                                                runLoopS_dce_sound
                                                  (fun e mem => evalOpsS D rops e mem)
                                                  (fun e mem => evalOpsS D (dceGo D.isPure rops ryields).1 e mem)
                                                  rargs ryields (dceGo D.isPure rops ryields).2
                                                  (fun eb1 eb2 er1 mem m1' hagb hev => dceGoS_sound D hinv heff rops ryields eb1 eb2 er1 mem m1' hagb hev)
                                                  e1 e2 hag_free iters initAcc m outs m2 hlp1
                                              rw [hlp2]; dsimp only
                                              cases hbd1 : bindResults e1 results outs with
                                              | none => rw [hbd1] at hso; simp at hso
                                              | some eb1 =>
                                                  rw [hbd1] at hso
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at hso
                                                  rcases hso with ⟨heq1, heq2⟩
                                                  rw [← heq1, ← heq2] at h
                                                  rcases bindResults_agree results outs (dceGo D.isPure rest live).2 e1 e2 eb1 hag_after hbd1 with
                                                    ⟨e2_1, hbd2, hag1⟩
                                                  rw [hbd2]; dsimp only
                                                  exact dceGoS_sound D hinv heff rest live eb1 e2_1 e1' m2 m' hag1 h
          · simp only [hp, ↓reduceIte] at hag ⊢
            have hp' : (MlirOp.mk name operands results attrs regions).isProofOp = true := hp
            have hnoop : evalSingleOpS D op e1 m = some (e1, m) := by
              rw [evalSingleOpS.eq_def]; dsimp only [op]; simp only [hp', ↓reduceIte]
            rw [hnoop] at h; dsimp only at h
            exact dceGoS_sound D hinv heff rest live e1 e2 e1' m m' hag h
termination_by sizeOf ops

theorem dceOpsS_sound {V M : Type} (D : StateDialectSem V M)
    (hinv : D.RegionInvariant) (heff : D.EffectSound)
    (fn : MlirFunc) (args : List V) (v : V) :
    evalFuncS D fn args = some v →
    evalFuncS D { fn with ops := dceOps D.isPure fn.ops fn.retVal } args = some v := by
  intro h
  simp only [evalFuncS, dceOps] at h ⊢
  cases hbind : bindResults Env.empty fn.args args with
  | none => rw [hbind] at h; simp at h
  | some env0 =>
      rw [hbind] at h; dsimp only at h ⊢
      cases hev : evalOpsS D fn.ops env0 D.initMem with
      | none => rw [hev] at h; simp at h
      | some res =>
          rcases res with ⟨envF, mF⟩
          rw [hev] at h; dsimp only at h
          have hag0 : EnvAgreeOn (dceGo D.isPure fn.ops [fn.retVal]).2 env0 env0 := fun _ _ => rfl
          rcases dceGoS_sound D hinv heff fn.ops [fn.retVal] env0 env0 envF D.initMem mF hag0 hev with
            ⟨envF', hev', hagF⟩
          rw [hev']; dsimp only
          have hret : envF fn.retVal = envF' fn.retVal := hagF fn.retVal (by simp)
          rw [← hret, h]

/-! ## 6. Stateful Universal Meta-Theorem 3: Certified Loop-Invariant Code Motion (LICM)

Hoists leading loop-invariant pure ops out of `scf.for` bodies (including loops that
mutate `memref` memory on every iteration, or execute 0 times!), proved universally for ALL programs!
-/

def EnvTyped {V M : Type} (D : StateDialectSem V M) (tenv : List (ValId × MlirType)) (env : Env V) : Prop :=
  ∀ x ty, (x, ty) ∈ tenv → ∃ v, env x = some v ∧ D.valHasType v ty

def lookupType (tenv : List (ValId × MlirType)) (v : ValId) : Option MlirType :=
  match tenv.find? (fun p => p.1 == v) with
  | some (_, ty) => some ty
  | none => none

/-- Type-checked LICM hoistability: an op is hoistable iff `isHoistable op`, its operands
    exist in `tenv` with matching `MlirType`s (and are not shadowed by `rargs`), and its
    result names are fresh w.r.t. `tenv`, `rargs`, and `forbidden`. -/
def canHoistTyped (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool)
    (rargs : List (ValId × MlirType)) (tenv : List (ValId × MlirType))
    (forbidden : List ValId) (op : MlirOp) : Bool :=
  isHoistableTyped op (lookupType tenv) &&
  op.operands.all (fun v => tenv.any (fun p => p.1 == v) && !rargs.any (fun a => a.1 == v)) &&
  op.results.all (fun r =>
    !tenv.any (fun p => p.1 == r.1) &&
    !rargs.any (fun a => a.1 == r.1) &&
    !forbidden.contains r.1)

def splitHoistTyped (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool)
    (rargs : List (ValId × MlirType)) (forbidden : List ValId) :
    List (ValId × MlirType) → List MlirOp → List MlirOp × List MlirOp
  | _, [] => ([], [])
  | tenv, op :: rest =>
      if canHoistTyped isHoistableTyped rargs tenv forbidden op then
        let (hRest, bodyRest) := splitHoistTyped isHoistableTyped rargs forbidden (op.results ++ tenv) rest
        (op :: hRest, bodyRest)
      else
        ([], op :: rest)

/- Collect all operand & yield names referenced in an op list (used to guarantee hoisted
    result names never shadow any name used after the loop). -/
mutual
  def opMentionedVars : MlirOp → List ValId
    | .mk _ operands results _ regions =>
        operands ++ results.map Prod.fst ++ regionsMentionedVars regions
  termination_by op => sizeOf op

  def opsMentionedVars : List MlirOp → List ValId
    | [] => []
    | op :: rest => opMentionedVars op ++ opsMentionedVars rest
  termination_by ops => sizeOf ops

  def regionMentionedVars : MlirRegion → List ValId
    | .mk rargs rops ryields => rargs.map Prod.fst ++ opsMentionedVars rops ++ ryields
  termination_by r => sizeOf r

  def regionsMentionedVars : List MlirRegion → List ValId
    | [] => []
    | r :: rs => regionMentionedVars r ++ regionsMentionedVars rs
  termination_by rs => sizeOf rs
end

/-- Update static type environment after `op` executes:
    - For flat non-proof ops, record `op.results` and drop any shadowed names;
    - For proof ops, keep `tenv` unchanged;
    - For region-bearing ops, drop any names shadowed by `op.results`. -/
def updateTenv (op : MlirOp) (tenv : List (ValId × MlirType)) : List (ValId × MlirType) :=
  let kept := tenv.filter (fun p => !op.results.any (fun r => r.1 == p.1))
  if op.isProofOp then tenv
  else if op.regions.isEmpty then op.results ++ kept
  else kept

/-- Certified Loop-Invariant Code Motion pass over a function's top-level ops.
    For each `scf.for` loop, hoists its leading type-safe loop-invariant pure ops
    directly before the `scf.for`! -/
def licmOps (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool)
    (retVal : ValId) (tenv : List (ValId × MlirType)) : List MlirOp → List MlirOp
  | [] => []
  | op :: rest =>
      let forbidden := retVal :: opsMentionedVars rest ++ op.operands ++ op.results.map Prod.fst
      match op with
      | .mk name operands results attrs [.mk rargs rops ryields] =>
          if name == "scf.for" then
            let (hoisted, body') := splitHoistTyped isHoistableTyped rargs forbidden tenv rops
            let loop' := MlirOp.mk "scf.for" operands results attrs [.mk rargs body' ryields]
            let tenv' := tenv.filter (fun p => !results.any (fun r => r.1 == p.1))
            hoisted ++ [loop'] ++ licmOps isHoistableTyped retVal tenv' rest
          else
            op :: licmOps isHoistableTyped retVal (updateTenv op tenv) rest
      | _ =>
          op :: licmOps isHoistableTyped retVal (updateTenv op tenv) rest

/-- Soundness contract for `isHoistableTyped`:
    Whenever `isHoistableTyped op (lookupType tenv) = true` and `EnvTyped D tenv env`,
    evaluating `op` in `(env, m)` ALWAYS succeeds, preserves `m`, is independent of `m`,
    produces values matching `op.results` types, and `op` is flat & non-proof! -/
structure HoistableSound {V M : Type} (D : StateDialectSem V M)
    (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool) : Prop where
  flat_nonproof : ∀ op tyOf,
    isHoistableTyped op tyOf = true →
    op.isProofOp = false ∧ op.regions = []
  eval_total : ∀ op tenv env m,
    isHoistableTyped op (lookupType tenv) = true →
    (∀ r ∈ op.results, !tenv.any (fun p => p.1 == r.1) = true) →
    EnvTyped D tenv env →
    ∃ outs env',
      lookupAll env op.operands ≠ none ∧
      (∀ args, lookupAll env op.operands = some args →
        D.evalOp op args m = some (outs, m) ∧
        ∀ m2, D.evalOp op args m2 = some (outs, m2)) ∧
      bindResults env op.results outs = some env' ∧
      EnvTyped D (op.results ++ tenv) env'

/-- Flat dialect type preservation contract: evaluating any flat non-proof op produces
    result values matching `op.results` types. -/
def FlatTypePreserving {V M : Type} (D : StateDialectSem V M) : Prop :=
  ∀ op args m outs m' env env',
    op.isProofOp = false →
    op.regions = [] →
    D.evalOp op args m = some (outs, m') →
    bindResults env op.results outs = some env' →
    ∀ x ty, (x, ty) ∈ op.results → ∃ v, env' x = some v ∧ D.valHasType v ty

theorem lookupAll_agree_not_in {V : Type} :
    ∀ (xs : List ValId) (e1 e2 : Env V),
      (∀ v, xs.contains v = true → e1 v = e2 v) →
      lookupAll e1 xs = lookupAll e2 xs
  | [], _, _, _ => rfl
  | x :: xs, e1, e2, h => by
      simp only [lookupAll]
      have hx : e1 x = e2 x := h x (by simp)
      have hxs : lookupAll e1 xs = lookupAll e2 xs :=
        lookupAll_agree_not_in xs e1 e2 (fun v hv => h v (by
          rw [List.contains_iff_mem] at hv ⊢
          exact List.mem_cons_of_mem x hv))
      rw [hx, hxs]

theorem bindResults_eq_self_of_match {V : Type} :
    ∀ (ks : List (ValId × MlirType)) (vs : List V) (e1 e1' e2 : Env V),
      bindResults e1 ks vs = some e1' →
      (∀ v, ks.any (fun r => r.1 == v) = true → e2 v = e1' v) →
      bindResults e2 ks vs = some e2 := by
  intro ks
  induction ks with
  | nil =>
      intro vs e1 e1' e2 h1 _
      cases vs with
      | nil => rfl
      | cons _ _ => simp [bindResults] at h1
  | cons p ks ih =>
      rcases p with ⟨k, ty⟩
      intro vs e1 e1' e2 h1 hmatch
      cases vs with
      | nil => simp [bindResults] at h1
      | cons v vs =>
          simp only [bindResults] at h1 ⊢
          have hsub : ∃ e2', bindResults (e2.set k v) ks vs = some e2' ∧ e2' = e2 := by
            have hstep : ∀ (ks' : List (ValId × MlirType)) (vs' : List V) (ea ea' eb : Env V),
                bindResults ea ks' vs' = some ea' →
                ∃ eb', bindResults eb ks' vs' = some eb' ∧
                  ∀ w, (ks'.any (fun r => r.1 == w) = true → eb' w = ea' w) ∧
                       (ks'.any (fun r => r.1 == w) = false → eb' w = eb w) := by
              intro ks'
              induction ks' with
              | nil =>
                  intro vs' ea ea' eb h
                  cases vs' with
                  | nil =>
                      simp only [bindResults, Option.some.injEq] at h
                      exact ⟨eb, rfl, fun w => ⟨by simp, fun _ => rfl⟩⟩
                  | cons _ _ => simp [bindResults] at h
              | cons q qs ihq =>
                  rcases q with ⟨qk, qty⟩
                  intro vs' ea ea' eb h
                  cases vs' with
                  | nil => simp [bindResults] at h
                  | cons qv qvs =>
                      simp only [bindResults] at h ⊢
                      rcases ihq qvs (ea.set qk qv) ea' (eb.set qk qv) h with ⟨eb', hbd', hspec⟩
                      refine ⟨eb', hbd', fun w => ⟨?_, ?_⟩⟩
                      · intro hany
                        simp only [List.any_cons, Bool.or_eq_true] at hany
                        cases hqs : qs.any (fun r => r.1 == w)
                        · rcases hany with hwk | hq
                          · have h1' := (hspec w).2 hqs
                            have h2' := bindResults_preserves_other qs qvs (ea.set qk qv) ea' w h hqs
                            have heq : qk = w := eq_of_beq hwk
                            subst heq
                            rw [h1', h2']; simp [Env.set]
                          · rw [hq] at hqs; simp at hqs
                        · exact (hspec w).1 hqs
                      · intro hno
                        simp only [List.any_cons, Bool.or_eq_false_iff] at hno
                        have hwk : (w == qk) = false := by
                          cases h1 : (w == qk)
                          · rfl
                          · have : w = qk := eq_of_beq h1; subst this; simp at hno
                        have h1' := (hspec w).2 hno.2
                        rw [h1']
                        simp only [Env.set, hwk, Bool.false_eq_true, ↓reduceIte]
            rcases hstep ks vs (e1.set k v) e1' (e2.set k v) h1 with ⟨e2', hbd2, hspec⟩
            refine ⟨e2', hbd2, ?_⟩
            funext w
            cases hks : ks.any (fun r => r.1 == w)
            · have hw1 := (hspec w).2 hks
              rw [hw1]
              simp only [Env.set]
              cases hwk : (w == k)
              · rfl
              · have heq : w = k := eq_of_beq hwk
                subst heq
                have h2' := bindResults_preserves_other ks vs (e1.set w v) e1' w h1 hks
                have hm := hmatch w (by simp)
                rw [hm, h2']
                simp [Env.set]
            · rw [(hspec w).1 hks]
              exact (hmatch w (by simp [hks])).symm
          rcases hsub with ⟨e2', hbd2, rfl⟩
          exact hbd2

theorem evalSingleOpS_eval_hoisted {V M : Type} (D : StateDialectSem V M)
    {isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool}
    (hhs : HoistableSound D isHoistableTyped)
    (op : MlirOp) (tenv : List (ValId × MlirType)) (env : Env V) (m : M)
    (hcan : isHoistableTyped op (lookupType tenv) = true)
    (hfresh : ∀ r ∈ op.results, !tenv.any (fun p => p.1 == r.1) = true)
    (htyp : EnvTyped D tenv env) :
    ∃ args outs env',
      op.isProofOp = false ∧
      op.regions = [] ∧
      lookupAll env op.operands = some args ∧
      (∀ m2, D.evalOp op args m2 = some (outs, m2)) ∧
      evalSingleOpS D op env m = some (env', m) ∧
      bindResults env op.results outs = some env' ∧
      EnvTyped D (op.results ++ tenv) env' ∧
      (∀ m2, evalSingleOpS D op env m2 = some (env', m2)) := by
  cases op with
  | mk name operands results attrs regions =>
      rcases hhs.flat_nonproof (.mk name operands results attrs regions) (lookupType tenv) hcan with ⟨hnp, hregs⟩
      simp only [MlirOp.regions] at hregs; subst hregs
      rcases hhs.eval_total (.mk name operands results attrs []) tenv env m hcan hfresh htyp with
        ⟨outs, env', hlu_ne, hev_all, hbd, htyp'⟩
      cases hlu : lookupAll env operands with
      | none => exact absurd hlu hlu_ne
      | some args =>
          rcases hev_all args hlu with ⟨hev_m, hev_any⟩
          refine ⟨args, outs, env', hnp, rfl, hlu, hev_any, ?_, hbd, htyp', ?_⟩
          · rw [evalSingleOpS.eq_def]; dsimp only
            simp only [MlirOp.results] at hbd
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, hlu, hev_m, hbd]
          · intro m2
            rw [evalSingleOpS.eq_def]; dsimp only
            simp only [MlirOp.results] at hbd
            simp only [hnp, Bool.false_eq_true, ↓reduceIte, hlu, hev_any m2, hbd]

/-- Key LICM Lemma: executing a hoisted prefix `hoisted` BEFORE the loop produces an
    extended environment `envH` that:
    1. Leaves memory unchanged (`m`);
    2. Agrees with `env` on every variable NOT in `hoisted.flatMap MlirOp.results`;
    3. For every loop iteration `envB` extending `envH` with `rargs`, evaluating `hoisted`
       in `(envB, m1)` is a pure no-op returning `(envB, m1)`! -/
theorem splitHoistTyped_sound {V M : Type} (D : StateDialectSem V M)
    {isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool}
    (hhs : HoistableSound D isHoistableTyped)
    (rargs : List (ValId × MlirType)) (forbidden : List ValId) :
    ∀ (rops : List MlirOp) (tenv : List (ValId × MlirType)) (env : Env V) (m : M),
      EnvTyped D tenv env →
      let (hoisted, _body') := splitHoistTyped isHoistableTyped rargs forbidden tenv rops
      ∃ envH,
        evalOpsS D hoisted env m = some (envH, m) ∧
        EnvTyped D (hoisted.flatMap MlirOp.results ++ tenv) envH ∧
        (∀ v, (tenv.any (fun p => p.1 == v) = true ∨ rargs.any (fun a => a.1 == v) = true ∨ forbidden.contains v = true) →
              envH v = env v) ∧
        (∀ r ∈ hoisted.flatMap MlirOp.results, !rargs.any (fun a => a.1 == r.1) = true ∧ !forbidden.contains r.1 = true) ∧
        (∀ bvals envB m1,
          bindResults envH rargs bvals = some envB →
          evalOpsS D hoisted envB m1 = some (envB, m1))
  | [], tenv, env, m, htyp => by
      simp only [splitHoistTyped, List.flatMap_nil, List.nil_append]
      exact ⟨env, by rw [evalOpsS.eq_def], htyp, (fun _ _ => rfl), (fun _ h => nomatch h), (fun _ _ _ _ => by rw [evalOpsS.eq_def])⟩
  | op :: rest, tenv, env, m, htyp => by
      simp only [splitHoistTyped]
      cases hcan : canHoistTyped isHoistableTyped rargs tenv forbidden op
      · simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
        exact ⟨env, by rw [evalOpsS.eq_def], htyp, (fun _ _ => rfl), (fun _ h => nomatch h), (fun _ _ _ _ => by rw [evalOpsS.eq_def])⟩
      · simp only [↓reduceIte]
        have hcan_parts := hcan
        simp only [canHoistTyped, Bool.and_eq_true, List.all_eq_true] at hcan_parts
        rcases hcan_parts with ⟨⟨hht, hops_no_rargs⟩, hres_fresh⟩
        have hfresh_tenv : ∀ r ∈ op.results, !tenv.any (fun p => p.1 == r.1) = true :=
          fun r hr => (hres_fresh r hr).1.1
        rcases evalSingleOpS_eval_hoisted D hhs op tenv env m hht hfresh_tenv htyp with
          ⟨args, outs, env1, hnp, hregs, hlu, hev_any, hev1, hbd1, htyp1, hev1_any⟩
        have ih := splitHoistTyped_sound D hhs rargs forbidden rest (op.results ++ tenv) env1 m htyp1
        dsimp only at ih ⊢
        rcases ih with ⟨envH, hevH, htypH, hagH, hfreshH, hnoopH⟩
        have h_env1_eq : ∀ v, (tenv.any (fun p => p.1 == v) = true ∨ rargs.any (fun a => a.1 == v) = true ∨ forbidden.contains v = true) →
            env1 v = env v := by
          intro v hv
          apply bindResults_preserves_other op.results outs env env1 v hbd1
          cases hany : op.results.any (fun r => r.1 == v)
          · rfl
          · rw [List.any_eq_true] at hany
            rcases hany with ⟨r, hr_mem, hr_eq⟩
            have hrv : r.1 = v := eq_of_beq hr_eq
            subst hrv
            have hfr := hres_fresh r hr_mem
            simp only [Bool.not_eq_true'] at hfr
            rcases hv with h1 | h2 | h3
            · rw [h1] at hfr; simp at hfr
            · rw [h2] at hfr; simp at hfr
            · rw [h3] at hfr; simp at hfr
        have h_envH_eq : ∀ v, (tenv.any (fun p => p.1 == v) = true ∨ rargs.any (fun a => a.1 == v) = true ∨ forbidden.contains v = true) →
            envH v = env v := by
          intro v hv
          have h1 : envH v = env1 v := by
            apply hagH v
            rcases hv with h1 | h2 | h3
            · left; simp only [List.any_append, h1, Bool.or_true]
            · right; left; exact h2
            · right; right; exact h3
          rw [h1, h_env1_eq v hv]
        refine ⟨envH, ?_, ?_, h_envH_eq, ?_, ?_⟩
        · rw [evalOpsS.eq_def]; dsimp only; rw [hev1]; exact hevH
        · have hflat : (op :: (splitHoistTyped isHoistableTyped rargs forbidden (op.results ++ tenv) rest).1).flatMap MlirOp.results ++ tenv =
              (op.results ++ (splitHoistTyped isHoistableTyped rargs forbidden (op.results ++ tenv) rest).1.flatMap MlirOp.results) ++ tenv := by
            simp [List.flatMap_cons]
          intro x ty hmem
          rw [hflat] at hmem
          apply htypH x ty
          simp only [List.mem_append] at hmem ⊢
          rcases hmem with (h1 | h2) | h3
          · right; left; exact h1
          · left; exact h2
          · right; right; exact h3
        · intro r hr
          simp only [List.flatMap_cons, List.mem_append] at hr
          rcases hr with hr1 | hr2
          · have hfr := hres_fresh r hr1
            exact ⟨hfr.1.2, hfr.2⟩
          · exact hfreshH r hr2
        · intro bvals envB m1 hbdB
          rw [evalOpsS.eq_def]; dsimp only
          have hnoop_op : evalSingleOpS D op envB m1 = some (envB, m1) := by
            have hop_lu : lookupAll envB op.operands = lookupAll env op.operands := by
              apply lookupAll_agree_not_in
              intro v hv
              have hv_mem : v ∈ op.operands := List.contains_iff_mem.mp hv
              have hop_cond := hops_no_rargs v hv_mem
              have hpresB : envB v = envH v :=
                bindResults_preserves_other rargs bvals envH envB v hbdB (by simpa [Bool.not_eq_true'] using hop_cond.2)
              rw [hpresB]
              exact h_envH_eq v (Or.inl hop_cond.1)
            have hbd_self : bindResults envB op.results outs = some envB := by
              apply bindResults_eq_self_of_match op.results outs env env1 envB hbd1
              intro v hv
              rw [List.any_eq_true] at hv
              rcases hv with ⟨r, hr_mem, hr_eq⟩
              have hrv : r.1 = v := eq_of_beq hr_eq
              subst hrv
              have hfr := hres_fresh r hr_mem
              have hpresB : envB r.1 = envH r.1 :=
                bindResults_preserves_other rargs bvals envH envB r.1 hbdB (by simpa [Bool.not_eq_true'] using hfr.1.2)
              rw [hpresB]
              apply hagH r.1
              left
              simp only [List.any_append, Bool.or_eq_true]
              left
              exact List.any_eq_true.mpr ⟨r, hr_mem, beq_self_eq_true r.1⟩
            cases op with
            | mk name operands results attrs regions =>
                simp only [MlirOp.regions] at hregs; subst hregs
                dsimp only [MlirOp.operands, MlirOp.results] at hop_lu hlu hbd_self
                rw [evalSingleOpS.eq_def]; dsimp only
                simp only [hnp, Bool.false_eq_true, ↓reduceIte, hop_lu, hlu, hev_any m1, hbd_self]
          rw [hnoop_op]
          exact hnoopH bvals envB m1 hbdB

/-! ### 6b. Connecting `splitHoistTyped_sound` to `licmOps_sound` -/

/-- Helper: `evalOpsS` agrees on environments that agree on every variable OUTSIDE `ignored`
    (when `ignored` does not intersect `opsMentionedVars ops`). -/
def EnvAgreeExcept {V : Type} (ignored : List ValId) (e1 e2 : Env V) : Prop :=
  ∀ v, !ignored.contains v = true → e1 v = e2 v

theorem bindResults_agree_except {V : Type} :
    ∀ (ks : List (ValId × MlirType)) (vs : List V) (ignored : List ValId) (e1 e2 e1' : Env V),
      EnvAgreeExcept ignored e1 e2 →
      bindResults e1 ks vs = some e1' →
      ∃ e2', bindResults e2 ks vs = some e2' ∧ EnvAgreeExcept ignored e1' e2'
  | [], [], _, _, e2, _, hag, h => by
      simp only [bindResults, Option.some.injEq] at h
      subst h; exact ⟨e2, rfl, hag⟩
  | (k, _) :: ks, v :: vs, ignored, e1, e2, e1', hag, h => by
      simp only [bindResults] at h ⊢
      have hag1 : EnvAgreeExcept ignored (e1.set k v) (e2.set k v) := by
        intro w hw
        simp only [Env.set]
        cases (w == k)
        · exact hag w hw
        · rfl
      exact bindResults_agree_except ks vs ignored (e1.set k v) (e2.set k v) e1' hag1 h
  | [], _ :: _, _, _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [bindResults] at h

theorem runLoopS_agree_except {V M : Type}
    (step : Env V → M → Option (Env V × M))
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (ignored : List ValId)
    (hstep : ∀ eb1 eb2 er1 m m1,
      EnvAgreeExcept ignored eb1 eb2 →
      step eb1 m = some (er1, m1) →
      ∃ er2, step eb2 m = some (er2, m1) ∧ EnvAgreeExcept ignored er1 er2)
    (hy_disj : ∀ y ∈ ryields, !ignored.contains y = true)
    (e1 e2 : Env V) (hag : EnvAgreeExcept ignored e1 e2) :
    ∀ iters acc m outs m',
      runLoopS step rargs ryields e1 iters acc m = some (outs, m') →
      runLoopS step rargs ryields e2 iters acc m = some (outs, m')
  | [], _, _, _, _, h => h
  | iv :: rest, acc, m, outs, m', h => by
      simp only [runLoopS] at h ⊢
      cases hbd1 : bindResults e1 rargs (iv :: acc) with
      | none => rw [hbd1] at h; simp at h
      | some eb1 =>
          rw [hbd1] at h; dsimp only at h
          rcases bindResults_agree_except rargs (iv :: acc) ignored e1 e2 eb1 hag hbd1 with ⟨eb2, hbd2, hagB⟩
          rw [hbd2]; dsimp only
          cases hs1 : step eb1 m with
          | none => rw [hs1] at h; simp at h
          | some res =>
              rcases res with ⟨er1, m1⟩
              rw [hs1] at h; dsimp only at h
              rcases hstep eb1 eb2 er1 m m1 hagB hs1 with ⟨er2, hs2, hagR⟩
              rw [hs2]; dsimp only
              have hlu_eq : lookupAll er2 ryields = lookupAll er1 ryields := by
                apply lookupAll_agree_not_in
                intro v hv
                have hv_mem : v ∈ ryields := List.contains_iff_mem.mp hv
                exact (hagR v (hy_disj v hv_mem)).symm
              rw [hlu_eq]
              cases hlu : lookupAll er1 ryields with
              | none => rw [hlu] at h; simp at h
              | some nextAcc =>
                  rw [hlu] at h; dsimp only at h
                  exact runLoopS_agree_except step rargs ryields ignored hstep hy_disj e1 e2 hag
                    rest nextAcc m1 outs m' h

theorem getRegion?_mentioned_subset :
    ∀ (rs : List MlirRegion) (idx : Nat) (r : MlirRegion),
      getRegion? rs idx = some r →
      ∀ v, (regionMentionedVars r).contains v = true → (regionsMentionedVars rs).contains v = true
  | [], _, _, h => by simp [getRegion?] at h
  | r0 :: rs, 0, r, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h
      intro v hv
      rw [regionsMentionedVars.eq_def]
      simp only [List.contains_append, hv, Bool.true_or]
  | r0 :: rs, n + 1, r, h => by
      simp only [getRegion?] at h
      intro v hv
      rw [regionsMentionedVars.eq_def]
      simp only [List.contains_append, getRegion?_mentioned_subset rs n r h v hv, Bool.or_true]

mutual
  theorem evalSingleOpS_agree_except {V M : Type} (D : StateDialectSem V M)
      (ignored : List ValId) (op : MlirOp) (e1 e2 e1' : Env V) (m m' : M)
      (hdisj : ∀ v, (opMentionedVars op).contains v = true → !ignored.contains v = true)
      (hag : EnvAgreeExcept ignored e1 e2)
      (h : evalSingleOpS D op e1 m = some (e1', m')) :
      ∃ e2', evalSingleOpS D op e2 m = some (e2', m') ∧ EnvAgreeExcept ignored e1' e2' := by
    cases op with
    | mk name operands results attrs regions =>
        rw [evalSingleOpS.eq_def] at h ⊢
        dsimp only at h ⊢
        cases hp : (MlirOp.mk name operands results attrs regions).isProofOp
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hlu_eq : lookupAll e2 operands = lookupAll e1 operands := by
            apply lookupAll_agree_not_in
            intro v hv
            have hm : (opMentionedVars (.mk name operands results attrs regions)).contains v = true := by
              rw [opMentionedVars.eq_def]
              simp only [List.contains_append, hv, Bool.true_or]
            exact (hag v (hdisj v hm)).symm
          rw [hlu_eq]
          cases hlu : lookupAll e1 operands with
          | none => rw [hlu] at h; simp at h
          | some args =>
              rw [hlu] at h; dsimp only at h ⊢
              cases regions with
              | nil =>
                  cases hev : D.evalOp (.mk name operands results attrs []) args m with
                  | none => rw [hev] at h; simp at h
                  | some res =>
                      rcases res with ⟨outs, m1⟩
                      rw [hev] at h; dsimp only at h ⊢
                      cases hbd1 : bindResults e1 results outs with
                      | none => rw [hbd1] at h; simp at h
                      | some eb1 =>
                          rw [hbd1] at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          rcases bindResults_agree_except results outs ignored e1 e2 eb1 hag hbd1 with ⟨eb2, hbd2, hag'⟩
                          rw [hbd2]; exact ⟨eb2, rfl, hag'⟩
              | cons r0 rs =>
                  cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                  | none => rw [hctrl] at h; simp at h
                  | some ctrl =>
                      rw [hctrl] at h; dsimp only at h ⊢
                      cases ctrl with
                      | branch ridx bargs =>
                          dsimp only at h ⊢
                          cases hgr : getRegion? (r0 :: rs) ridx with
                          | none => rw [hgr] at h; simp at h
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  rw [hgr] at h; dsimp only at h ⊢
                                  have _hsz : sizeOf rops < sizeOf (MlirOp.mk name operands results attrs (r0 :: rs)) := by
                                    have h1 := getRegion?_mem hgr
                                    simp only [MlirOp.mk.sizeOf_spec, List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1 ⊢
                                    omega
                                  have hreg_disj : ∀ v, (regionMentionedVars (.mk rargs rops ryields)).contains v = true → !ignored.contains v = true := by
                                    intro v hv
                                    apply hdisj v
                                    rw [opMentionedVars.eq_def]
                                    simp only [List.contains_append, getRegion?_mentioned_subset (r0 :: rs) ridx _ hgr v hv, Bool.or_true]
                                  have hops_disj : ∀ v, (opsMentionedVars rops).contains v = true → !ignored.contains v = true := by
                                    intro v hv
                                    apply hreg_disj v
                                    rw [regionMentionedVars.eq_def]
                                    simp only [List.contains_append, hv, Bool.or_true, Bool.true_or]
                                  cases hbdB1 : bindResults e1 rargs bargs with
                                  | none => rw [hbdB1] at h; simp at h
                                  | some envB1 =>
                                      rw [hbdB1] at h; dsimp only at h
                                      rcases bindResults_agree_except rargs bargs ignored e1 e2 envB1 hag hbdB1 with ⟨envB2, hbdB2, hagB⟩
                                      rw [hbdB2]; dsimp only
                                      cases hevr : evalOpsS D rops envB1 m with
                                      | none => rw [hevr] at h; simp at h
                                      | some resR =>
                                          rcases resR with ⟨envR1, m1⟩
                                          rw [hevr] at h; dsimp only at h
                                          rcases evalOpsS_agree_except D ignored rops envB1 envB2 envR1 m m1 hops_disj hagB hevr with
                                            ⟨envR2, hevr2, hagR⟩
                                          rw [hevr2]; dsimp only
                                          have hluy_eq : lookupAll envR2 ryields = lookupAll envR1 ryields := by
                                            apply lookupAll_agree_not_in
                                            intro v hv
                                            have hy : (regionMentionedVars (.mk rargs rops ryields)).contains v = true := by
                                              rw [regionMentionedVars.eq_def]
                                              simp only [List.contains_append, hv, Bool.or_true]
                                            exact (hagR v (hreg_disj v hy)).symm
                                          rw [hluy_eq]
                                          cases hluy : lookupAll envR1 ryields with
                                          | none => rw [hluy] at h; simp at h
                                          | some outs =>
                                              rw [hluy] at h; dsimp only at h ⊢
                                              cases hbdr1 : bindResults e1 results outs with
                                              | none => rw [hbdr1] at h; simp at h
                                              | some eb1 =>
                                                  rw [hbdr1] at h
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                                  rcases h with ⟨rfl, rfl⟩
                                                  rcases bindResults_agree_except results outs ignored e1 e2 eb1 hag hbdr1 with ⟨eb2, hbdr2, hag'⟩
                                                  rw [hbdr2]; exact ⟨eb2, rfl, hag'⟩
                      | loop ridx iters initAcc =>
                          dsimp only at h ⊢
                          cases hgr : getRegion? (r0 :: rs) ridx with
                          | none => rw [hgr] at h; simp at h
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  rw [hgr] at h; dsimp only at h ⊢
                                  have _hsz : sizeOf rops < sizeOf (MlirOp.mk name operands results attrs (r0 :: rs)) := by
                                    have h1 := getRegion?_mem hgr
                                    simp only [MlirOp.mk.sizeOf_spec, List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1 ⊢
                                    omega
                                  have hreg_disj : ∀ v, (regionMentionedVars (.mk rargs rops ryields)).contains v = true → !ignored.contains v = true := by
                                    intro v hv
                                    apply hdisj v
                                    rw [opMentionedVars.eq_def]
                                    simp only [List.contains_append, getRegion?_mentioned_subset (r0 :: rs) ridx _ hgr v hv, Bool.or_true]
                                  have hops_disj : ∀ v, (opsMentionedVars rops).contains v = true → !ignored.contains v = true := by
                                    intro v hv
                                    apply hreg_disj v
                                    rw [regionMentionedVars.eq_def]
                                    simp only [List.contains_append, hv, Bool.or_true, Bool.true_or]
                                  have hy_disj : ∀ y ∈ ryields, !ignored.contains y = true := by
                                    intro y hy
                                    apply hreg_disj y
                                    rw [regionMentionedVars.eq_def]
                                    simp only [List.contains_append, Bool.or_eq_true]
                                    right
                                    exact List.elem_eq_true_of_mem hy
                                  cases hlp1 : runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields e1 iters initAcc m with
                                  | none => rw [hlp1] at h; simp at h
                                  | some resL =>
                                      rcases resL with ⟨outs, m1⟩
                                      rw [hlp1] at h; dsimp only at h
                                      have hlp2 := runLoopS_agree_except
                                        (fun e mem => evalOpsS D rops e mem) rargs ryields ignored
                                        (fun eb1 eb2 er1 mem m1' hagb hev => evalOpsS_agree_except D ignored rops eb1 eb2 er1 mem m1' hops_disj hagb hev)
                                        hy_disj e1 e2 hag iters initAcc m outs m1 hlp1
                                      rw [hlp2]; dsimp only
                                      cases hbdr1 : bindResults e1 results outs with
                                      | none => rw [hbdr1] at h; simp at h
                                      | some eb1 =>
                                          rw [hbdr1] at h
                                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                                          rcases h with ⟨rfl, rfl⟩
                                          rcases bindResults_agree_except results outs ignored e1 e2 eb1 hag hbdr1 with ⟨eb2, hbdr2, hag'⟩
                                          rw [hbdr2]; exact ⟨eb2, rfl, hag'⟩
        · simp only [hp, ↓reduceIte] at h ⊢
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨e2, rfl, hag⟩
  termination_by sizeOf op

  theorem evalOpsS_agree_except {V M : Type} (D : StateDialectSem V M)
      (ignored : List ValId) (ops : List MlirOp) (e1 e2 e1' : Env V) (m m' : M)
      (hdisj : ∀ v, (opsMentionedVars ops).contains v = true → !ignored.contains v = true)
      (hag : EnvAgreeExcept ignored e1 e2)
      (h : evalOpsS D ops e1 m = some (e1', m')) :
      ∃ e2', evalOpsS D ops e2 m = some (e2', m') ∧ EnvAgreeExcept ignored e1' e2' := by
    cases ops with
    | nil =>
        rw [evalOpsS.eq_def] at h ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨e2, rfl, hag⟩
    | cons op rest =>
        rw [evalOpsS.eq_def] at h ⊢
        dsimp only at h ⊢
        have hop_disj : ∀ v, (opMentionedVars op).contains v = true → !ignored.contains v = true := by
          intro v hv
          apply hdisj v
          rw [opsMentionedVars.eq_def]
          simp only [List.contains_append, hv, Bool.true_or]
        have hrest_disj : ∀ v, (opsMentionedVars rest).contains v = true → !ignored.contains v = true := by
          intro v hv
          apply hdisj v
          rw [opsMentionedVars.eq_def]
          simp only [List.contains_append, hv, Bool.or_true]
        cases hso : evalSingleOpS D op e1 m with
        | none => rw [hso] at h; simp at h
        | some res =>
            rcases res with ⟨e1_1, m1⟩
            rw [hso] at h; dsimp only at h
            rcases evalSingleOpS_agree_except D ignored op e1 e2 e1_1 m m1 hop_disj hag hso with ⟨e2_1, hso2, hag1⟩
            rw [hso2]; dsimp only
            exact evalOpsS_agree_except D ignored rest e1_1 e2_1 e1' m1 m' hrest_disj hag1 h
  termination_by sizeOf ops
end

theorem splitHoistTyped_reconstruct (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool)
    (rargs : List (ValId × MlirType)) (forbidden : List ValId) :
    ∀ (rops : List MlirOp) (tenv : List (ValId × MlirType)),
      let (hoisted, body') := splitHoistTyped isHoistableTyped rargs forbidden tenv rops
      hoisted ++ body' = rops
  | [], _ => rfl
  | op :: rest, tenv => by
      simp only [splitHoistTyped]
      cases canHoistTyped isHoistableTyped rargs tenv forbidden op
      · rfl
      · simp only [↓reduceIte, List.cons_append]
        exact congrArg (op :: ·) (splitHoistTyped_reconstruct isHoistableTyped rargs forbidden rest (op.results ++ tenv))

theorem runLoopS_licm_step {V M : Type} (D : StateDialectSem V M)
    (hoisted body' : List MlirOp) (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (env envH : Env V)
    (h_same_outer : ∀ bvals envB envBH,
      bindResults env rargs bvals = some envB →
      bindResults envH rargs bvals = some envBH →
      ∀ m, evalOpsS D hoisted envB m = some (envBH, m))
    (h_noop : ∀ bvals envBH m,
      bindResults envH rargs bvals = some envBH →
      evalOpsS D hoisted envBH m = some (envBH, m))
    (h_bds : ∀ bvals envB,
      bindResults env rargs bvals = some envB →
      ∃ envBH, bindResults envH rargs bvals = some envBH) :
    ∀ iters acc m outs m',
      runLoopS (fun e mem => evalOpsS D (hoisted ++ body') e mem) rargs ryields env iters acc m = some (outs, m') →
      runLoopS (fun e mem => evalOpsS D body' e mem) rargs ryields envH iters acc m = some (outs, m')
  | [], _, _, _, _, h => h
  | iv :: rest, acc, m, outs, m', h => by
      simp only [runLoopS] at h ⊢
      cases hbd : bindResults env rargs (iv :: acc) with
      | none => rw [hbd] at h; simp at h
      | some envB =>
          rw [hbd] at h; dsimp only at h
          rcases h_bds (iv :: acc) envB hbd with ⟨envBH, hbdH⟩
          rw [hbdH]; dsimp only
          rw [evalOpsS_append] at h
          rw [h_same_outer (iv :: acc) envB envBH hbd hbdH m] at h
          dsimp only at h
          cases hbody : evalOpsS D body' envBH m with
          | none => rw [hbody] at h; simp at h
          | some res =>
              rcases res with ⟨envR, m1⟩
              rw [hbody] at h; dsimp only at h ⊢
              cases hlu : lookupAll envR ryields with
              | none => rw [hlu] at h; simp at h
              | some nextAcc =>
                  rw [hlu] at h; dsimp only at h ⊢
                  exact runLoopS_licm_step D hoisted body' rargs ryields env envH
                    h_same_outer h_noop h_bds rest nextAcc m1 outs m' h

/-- Helper: running `hoisted` from `envB = bindResults env rargs bvals` reaches the EXACT
    same environment `envBH = bindResults envH rargs bvals`! -/
theorem splitHoistTyped_commutes_rargs {V M : Type} (D : StateDialectSem V M)
    {isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool}
    (hhs : HoistableSound D isHoistableTyped)
    (rargs : List (ValId × MlirType)) (forbidden : List ValId) :
    ∀ (rops : List MlirOp) (tenv : List (ValId × MlirType)) (env envH : Env V) (m : M),
      EnvTyped D tenv env →
      evalOpsS D (splitHoistTyped isHoistableTyped rargs forbidden tenv rops).1 env m = some (envH, m) →
      ∀ bvals envB envBH m1,
        bindResults env rargs bvals = some envB →
        bindResults envH rargs bvals = some envBH →
        evalOpsS D (splitHoistTyped isHoistableTyped rargs forbidden tenv rops).1 envB m1 = some (envBH, m1)
  | [], tenv, env, envH, m, _, hev, bvals, envB, envBH, m1, hbd, hbdH => by
      simp only [splitHoistTyped] at hev ⊢
      rw [evalOpsS.eq_def] at hev ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, _⟩
      rw [hbd] at hbdH
      simp only [Option.some.injEq] at hbdH
      subst hbdH; rfl
  | op :: rest, tenv, env, envH, m, htyp, hev, bvals, envB, envBH, m1, hbd, hbdH => by
      simp only [splitHoistTyped] at hev ⊢
      cases hcan : canHoistTyped isHoistableTyped rargs tenv forbidden op
      · simp only [hcan, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        rw [evalOpsS.eq_def] at hev ⊢
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, _⟩
        rw [hbd] at hbdH
        simp only [Option.some.injEq] at hbdH
        subst hbdH; rfl
      · simp only [hcan, ↓reduceIte] at hev ⊢
        have hcan_parts := hcan
        simp only [canHoistTyped, Bool.and_eq_true, List.all_eq_true] at hcan_parts
        rcases hcan_parts with ⟨⟨hht, hops_cond⟩, hres_fresh⟩
        have hfresh_tenv : ∀ r ∈ op.results, !tenv.any (fun p => p.1 == r.1) = true :=
          fun r hr => (hres_fresh r hr).1.1
        rcases evalSingleOpS_eval_hoisted D hhs op tenv env m hht hfresh_tenv htyp with
          ⟨args, outs, env1, hnp, hregs, hlu, hev_any, hev1, hbd1, htyp1, hev1_any⟩
        rw [evalOpsS.eq_def] at hev ⊢
        dsimp only at hev ⊢
        rw [hev1] at hev; dsimp only at hev
        -- Show `bindResults env1 rargs bvals = some envB1` AND `evalSingleOpS D op envB m1 = some (envB1, m1)`
        have hbd1_rargs : ∃ envB1, bindResults env1 rargs bvals = some envB1 ∧
            bindResults envB op.results outs = some envB1 := by
          -- Because `op.results` and `rargs` are disjoint, binding in either order yields the exact same `Env V`!
          have hdisj : ∀ r ∈ op.results, rargs.any (fun a => a.1 == r.1) = false :=
            fun r hr => by simpa [Bool.not_eq_true'] using (hres_fresh r hr).1.2
          have hcomm : ∀ (ks1 ks2 : List (ValId × MlirType)) (vs1 vs2 : List V) (e0 e1 e2 : Env V),
              (∀ r ∈ ks1, ks2.any (fun a => a.1 == r.1) = false) →
              bindResults e0 ks1 vs1 = some e1 →
              bindResults e0 ks2 vs2 = some e2 →
              ∃ e12, bindResults e1 ks2 vs2 = some e12 ∧ bindResults e2 ks1 vs1 = some e12 := by
            intro ks1 ks2 vs1 vs2 e0 e1 e2 hd h1 h2
            have hlen : ∀ (ks : List (ValId × MlirType)) (vs : List V) (ea eb e' : Env V),
                bindResults ea ks vs = some e' →
                ∃ eb', bindResults eb ks vs = some eb' ∧
                  ∀ w, (ks.any (fun r => r.1 == w) = true → eb' w = e' w) ∧
                       (ks.any (fun r => r.1 == w) = false → eb' w = eb w) := by
              intro ks
              induction ks with
              | nil =>
                  intro vs ea eb e' h
                  cases vs with
                  | nil =>
                      simp only [bindResults, Option.some.injEq] at h
                      exact ⟨eb, rfl, fun _ => ⟨by simp, fun _ => rfl⟩⟩
                  | cons _ _ => simp [bindResults] at h
              | cons q qs ih =>
                  rcases q with ⟨qk, _⟩
                  intro vs ea eb e' h
                  cases vs with
                  | nil => simp [bindResults] at h
                  | cons qv qvs =>
                      simp only [bindResults] at h ⊢
                      rcases ih qvs (ea.set qk qv) (eb.set qk qv) e' h with ⟨eb', hbd', hsp⟩
                      refine ⟨eb', hbd', fun w => ⟨?_, ?_⟩⟩
                      · intro hany
                        simp only [List.any_cons, Bool.or_eq_true] at hany
                        cases hqs : qs.any (fun r => r.1 == w)
                        · rcases hany with hwk | hq
                          · have h1' := (hsp w).2 hqs
                            have h2' := bindResults_preserves_other qs qvs (ea.set qk qv) e' w h hqs
                            have heq : qk = w := eq_of_beq hwk
                            subst heq
                            rw [h1', h2']; simp [Env.set]
                          · rw [hq] at hqs; simp at hqs
                        · exact (hsp w).1 hqs
                      · intro hno
                        simp only [List.any_cons, Bool.or_eq_false_iff] at hno
                        have hwk : (w == qk) = false := by
                          cases h1 : (w == qk)
                          · rfl
                          · have : w = qk := eq_of_beq h1; subst this; simp at hno
                        rw [(hsp w).2 hno.2]; simp only [Env.set, hwk, Bool.false_eq_true, ↓reduceIte]
            rcases hlen ks2 vs2 e0 e1 e2 h2 with ⟨e12, h12, hsp12⟩
            rcases hlen ks1 vs1 e0 e2 e1 h1 with ⟨e21, h21, hsp21⟩
            have heq : e12 = e21 := by
              funext w
              cases h2w : ks2.any (fun r => r.1 == w)
              · rw [(hsp12 w).2 h2w]
                cases h1w : ks1.any (fun r => r.1 == w)
                · rw [(hsp21 w).2 h1w]
                  rw [bindResults_preserves_other ks1 vs1 e0 e1 w h1 h1w,
                      bindResults_preserves_other ks2 vs2 e0 e2 w h2 h2w]
                · rw [(hsp21 w).1 h1w]
              · rw [(hsp12 w).1 h2w]
                have h1w : ks1.any (fun r => r.1 == w) = false := by
                  cases h1c : ks1.any (fun r => r.1 == w)
                  · rfl
                  · rw [List.any_eq_true] at h1c
                    rcases h1c with ⟨r, hr, hreq⟩
                    have hrw : r.1 = w := eq_of_beq hreq
                    subst hrw
                    have hc := hd r hr
                    rw [h2w] at hc; simp at hc
                rw [(hsp21 w).2 h1w]
            subst heq
            exact ⟨e12, h12, h21⟩
          exact hcomm op.results rargs outs bvals env env1 envB hdisj hbd1 hbd
        rcases hbd1_rargs with ⟨envB1, hbd_env1, hbd_envB⟩
        have hev_opB : evalSingleOpS D op envB m1 = some (envB1, m1) := by
          have hop_lu : lookupAll envB op.operands = lookupAll env op.operands := by
            apply lookupAll_agree_not_in
            intro v hv
            have hv_mem : v ∈ op.operands := List.contains_iff_mem.mp hv
            have hc := hops_cond v hv_mem
            simp only [Bool.not_eq_true'] at hc
            exact bindResults_preserves_other rargs bvals env envB v hbd hc.2
          cases op with
          | mk name operands results attrs regions =>
              simp only [MlirOp.regions] at hregs; subst hregs
              dsimp only [MlirOp.operands, MlirOp.results] at hop_lu hlu hbd_envB
              rw [evalSingleOpS.eq_def]; dsimp only
              simp only [hnp, Bool.false_eq_true, ↓reduceIte, hop_lu, hlu, hev_any m1, hbd_envB]
        rw [hev_opB]; dsimp only
        exact splitHoistTyped_commutes_rargs D hhs rargs forbidden rest (op.results ++ tenv) env1 envH m htyp1 hev bvals envB1 envBH m1 hbd_env1 hbdH

/-! ### 6c. `licmOps_sound` & Master Stateful Pipeline `compileVerifiedState_sound` -/

theorem bindResults_exists_of_some {V : Type} :
    ∀ (ks : List (ValId × MlirType)) (vs : List V) (e1 e1' e2 : Env V),
      bindResults e1 ks vs = some e1' →
      ∃ e2', bindResults e2 ks vs = some e2'
  | [], [], _, _, e2, _ => ⟨e2, rfl⟩
  | (k, _) :: ks, v :: vs, e1, e1', e2, h =>
      bindResults_exists_of_some ks vs (e1.set k v) e1' (e2.set k v) h
  | [], _ :: _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, h => by simp [bindResults] at h

theorem evalOpsS_agree_except_self {V M : Type} (D : StateDialectSem V M) :
    ∀ (ops : List MlirOp) (env env' : Env V) (m m' : M),
      evalOpsS D ops env m = some (env', m') →
      EnvAgreeExcept ((ops.flatMap MlirOp.results).map Prod.fst) env env'
  | [], env, env', m, m', h => by
      rw [evalOpsS.eq_def] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro _ _; rfl
  | op :: rest, env, env', m, m', h => by
      rw [evalOpsS.eq_def] at h; dsimp only at h
      cases hso : evalSingleOpS D op env m with
      | none => rw [hso] at h; simp at h
      | some res =>
          rcases res with ⟨env1, m1⟩
          rw [hso] at h; dsimp only at h
          have ih := evalOpsS_agree_except_self D rest env1 env' m1 m' h
          intro v hv
          simp only [Bool.not_eq_true', List.flatMap_cons, List.map_append, List.contains_append,
            decide_eq_false_iff_not, Bool.or_eq_true, not_or] at hv
          have hv1 : (op.results.map Prod.fst).contains v = false := by
            cases hc : (op.results.map Prod.fst).contains v
            · rfl
            · exact absurd hc hv.1
          have hv2 : ((rest.flatMap MlirOp.results).map Prod.fst).contains v = false := by
            cases hc : ((rest.flatMap MlirOp.results).map Prod.fst).contains v
            · rfl
            · exact absurd hc hv.2
          have hnot_op : op.results.any (fun r => r.1 == v) = false := by
            cases hany : op.results.any (fun r => r.1 == v)
            · rfl
            · rw [List.any_eq_true] at hany
              rcases hany with ⟨r, hr_mem, hr_eq⟩
              have hrv : r.1 = v := eq_of_beq hr_eq
              subst hrv
              have hmem : r.1 ∈ op.results.map Prod.fst := List.mem_map.mpr ⟨r, hr_mem, rfl⟩
              have hcont : (op.results.map Prod.fst).contains r.1 = true := List.elem_eq_true_of_mem hmem
              rw [hcont] at hv1; simp at hv1
          have h1 := evalSingleOpS_preserves_other D op env env1 m m1 v hso hnot_op
          have h2 := ih v (by rw [hv2]; rfl)
          rw [← h1, h2]

theorem updateTenv_sound {V M : Type} (D : StateDialectSem V M)
    (hftp : FlatTypePreserving D)
    (op : MlirOp) (tenv : List (ValId × MlirType)) (env env' : Env V) (m m' : M)
    (htyp : EnvTyped D tenv env)
    (hev : evalSingleOpS D op env m = some (env', m')) :
    EnvTyped D (updateTenv op tenv) env' := by
  simp only [updateTenv]
  cases hp : op.isProofOp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hkept : EnvTyped D (tenv.filter (fun p => !op.results.any (fun r => r.1 == p.1))) env' := by
      intro x ty hmem
      rw [List.mem_filter] at hmem
      have hnot : op.results.any (fun r => r.1 == x) = false := by
        simpa [Bool.not_eq_true'] using hmem.2
      rw [evalSingleOpS_preserves_other D op env env' m m' x hev hnot]
      exact htyp x ty hmem.1
    cases hreg : op.regions with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        intro x ty hmem
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · cases op with
          | mk name operands results attrs regions =>
              simp only [MlirOp.regions] at hreg; subst hreg
              rw [evalSingleOpS.eq_def] at hev; dsimp only at hev
              simp only [hp, Bool.false_eq_true, ↓reduceIte] at hev
              cases hlu : lookupAll env operands with
              | none => rw [hlu] at hev; simp at hev
              | some args =>
                  rw [hlu] at hev; dsimp only at hev
                  cases hevo : D.evalOp (.mk name operands results attrs []) args m with
                  | none => rw [hevo] at hev; simp at hev
                  | some res =>
                      rcases res with ⟨outs, m1⟩
                      rw [hevo] at hev; dsimp only at hev
                      cases hbd : bindResults env results outs with
                      | none => rw [hbd] at hev; simp at hev
                      | some eb =>
                          rw [hbd] at hev
                          simp only [Option.some.injEq, Prod.mk.injEq] at hev
                          rcases hev with ⟨rfl, rfl⟩
                          exact hftp _ args m outs m1 env eb hp rfl hevo hbd x ty h1
        · exact hkept x ty h2
    | cons r0 rs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact hkept
  · simp only [↓reduceIte]
    cases op with
    | mk name operands results attrs regions =>
        rw [evalSingleOpS.eq_def] at hev; dsimp only at hev
        simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        exact htyp

theorem licmOps_sound {V M : Type} (D : StateDialectSem V M)
    (hinv : D.RegionInvariant)
    (hftp : FlatTypePreserving D)
    {isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool}
    (hhs : HoistableSound D isHoistableTyped)
    (retVal : ValId) :
    ∀ (ops : List MlirOp) (tenv : List (ValId × MlirType)) (env envF : Env V) (m mF : M),
      EnvTyped D tenv env →
      evalOpsS D ops env m = some (envF, mF) →
      ∃ envF', evalOpsS D (licmOps isHoistableTyped retVal tenv ops) env m = some (envF', mF) ∧
        envF' retVal = envF retVal
  | [], _, env, envF, m, mF, _, h => by
      simp only [licmOps]
      rw [evalOpsS.eq_def] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨env, rfl, rfl⟩
  | op :: rest, tenv, env, envF, m, mF, htyp, h => by
      rw [evalOpsS.eq_def] at h; dsimp only at h
      cases hso : evalSingleOpS D op env m with
      | none => rw [hso] at h; simp at h
      | some res =>
          rcases res with ⟨env1, m1⟩
          rw [hso] at h; dsimp only at h
          cases op with
          | mk name operands results attrs regions =>
              by_cases hfor : (name = "scf.for" ∧ ∃ r0, regions = [r0])
              · rcases hfor with ⟨rfl, ⟨r0, rfl⟩⟩
                cases r0 with
                | mk rargs rops ryields =>
                    simp only [licmOps, beq_self_eq_true, ↓reduceIte, MlirOp.operands, MlirOp.results]
                    let forbidden := retVal :: opsMentionedVars rest ++ operands ++ results.map Prod.fst
                    let split := splitHoistTyped isHoistableTyped rargs forbidden tenv rops
                    have hrecon := splitHoistTyped_reconstruct isHoistableTyped rargs forbidden rops tenv
                    have hsound := splitHoistTyped_sound D hhs rargs forbidden rops tenv env m htyp
                    dsimp only [split] at hrecon hsound ⊢
                    rcases hsound with ⟨envH, hevH, htypH, hagH, hfreshH, hnoopH⟩
                    rw [evalOpsS_append, evalOpsS_append]
                    change ∃ envF', (match (match evalOpsS D split.1 env m with
                      | none => none
                      | some (env', m') => evalOpsS D [.mk "scf.for" operands results attrs [.mk rargs split.2 ryields]] env' m') with
                      | none => none
                      | some (env', m') => evalOpsS D (licmOps isHoistableTyped retVal (tenv.filter (fun p => !results.any (fun r => r.1 == p.1))) rest) env' m') = some (envF', mF) ∧ envF' retVal = envF retVal
                    rw [hevH]; dsimp only
                    -- Step 1: evaluate the hoisted loop in `(envH, m)`
                    have hloop'_eval : ∃ env1H,
                        evalSingleOpS D (.mk "scf.for" operands results attrs [.mk rargs split.2 ryields]) envH m = some (env1H, m1) ∧
                        EnvAgreeExcept ((split.1.flatMap MlirOp.results).map Prod.fst) env1 env1H := by
                      have hag_hoist : EnvAgreeExcept ((split.1.flatMap MlirOp.results).map Prod.fst) env envH :=
                        evalOpsS_agree_except_self D split.1 env envH m m hevH
                      have h_forb_disj : ∀ v, forbidden.contains v = true →
                          !((split.1.flatMap MlirOp.results).map Prod.fst).contains v = true := by
                        intro v hv
                        cases hc : ((split.1.flatMap MlirOp.results).map Prod.fst).contains v
                        · rfl
                        · have hmem : v ∈ (split.1.flatMap MlirOp.results).map Prod.fst :=
                            List.contains_iff_mem.mp hc
                          rw [List.mem_map] at hmem
                          rcases hmem with ⟨r, hr_mem, rfl⟩
                          have hf := (hfreshH r hr_mem).2
                          rw [hv] at hf; simp at hf
                      have hlu_eq : lookupAll envH operands = lookupAll env operands := by
                        apply lookupAll_agree_not_in
                        intro v hv
                        have hfv : forbidden.contains v = true := by
                          simp only [forbidden, List.contains_cons, List.contains_append, hv, Bool.or_true, Bool.true_or]
                        exact (hag_hoist v (h_forb_disj v hfv)).symm
                      rw [evalSingleOpS.eq_def] at hso ⊢
                      dsimp only at hso ⊢
                      have hnp : ("scf.for" == "proof.assert_eq" || "scf.for" == "proof.equiv" || "scf.for" == "proof.budget") = false := by decide
                      simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte, hlu_eq] at hso ⊢
                      cases hlu : lookupAll env operands with
                      | none => rw [hlu] at hso; simp at hso
                      | some args =>
                          rw [hlu] at hso; dsimp only at hso ⊢
                          rw [hinv "scf.for" operands results attrs [.mk rargs split.2 ryields] [.mk rargs rops ryields] args]
                          cases hctrl : D.controlRegion (.mk "scf.for" operands results attrs [.mk rargs rops ryields]) args with
                          | none => rw [hctrl] at hso; simp at hso
                          | some ctrl =>
                              rw [hctrl] at hso; try dsimp only at hso ⊢
                              cases ctrl with
                              | branch ridx bargs =>
                                  dsimp only at hso ⊢
                                  cases ridx with
                                  | succ k => simp [getRegion?] at hso
                                  | zero =>
                                      simp only [getRegion?] at hso ⊢
                                      cases hbd1 : bindResults env rargs bargs with
                                      | none => rw [hbd1] at hso; simp at hso
                                      | some envB =>
                                          rw [hbd1] at hso; dsimp only at hso
                                          rcases bindResults_exists_of_some rargs bargs env envB envH hbd1 with ⟨envBH, hbdH⟩
                                          rw [hbdH]; dsimp only
                                          have hcomm := splitHoistTyped_commutes_rargs D hhs rargs forbidden rops tenv env envH m htyp hevH bargs envB envBH m hbd1 hbdH
                                          rw [← hrecon, evalOpsS_append, hcomm] at hso
                                          dsimp only at hso
                                          cases hevb : evalOpsS D split.2 envBH m with
                                          | none => rw [hevb] at hso; simp at hso
                                          | some resB =>
                                              rcases resB with ⟨envR, m2⟩
                                              rw [hevb] at hso; dsimp only at hso ⊢
                                              cases hluy : lookupAll envR ryields with
                                              | none => rw [hluy] at hso; simp at hso
                                              | some outs =>
                                                  rw [hluy] at hso; dsimp only at hso ⊢
                                                  cases hbdr1 : bindResults env results outs with
                                                  | none => rw [hbdr1] at hso; simp at hso
                                                  | some eb1 =>
                                                      rw [hbdr1] at hso
                                                      simp only [Option.some.injEq, Prod.mk.injEq] at hso
                                                      rcases hso with ⟨rfl, rfl⟩
                                                      rcases bindResults_agree_except results outs ((split.1.flatMap MlirOp.results).map Prod.fst) env envH eb1 hag_hoist hbdr1 with
                                                        ⟨ebH, hbdrH, hag1⟩
                                                      rw [hbdrH]; exact ⟨ebH, rfl, hag1⟩
                              | loop ridx iters initAcc =>
                                  dsimp only at hso ⊢
                                  cases ridx with
                                  | succ k => simp [getRegion?] at hso
                                  | zero =>
                                      simp only [getRegion?] at hso ⊢
                                      cases hlp1 : runLoopS (fun e mem => evalOpsS D rops e mem) rargs ryields env iters initAcc m with
                                      | none => rw [hlp1] at hso; simp at hso
                                      | some resL =>
                                          rcases resL with ⟨outs, m2⟩
                                          rw [hlp1] at hso; dsimp only at hso
                                          have hlp1' : runLoopS (fun e mem => evalOpsS D (split.1 ++ split.2) e mem) rargs ryields env iters initAcc m = some (outs, m2) := by
                                            rw [hrecon]; exact hlp1
                                          have hlp2 : runLoopS (fun e mem => evalOpsS D split.2 e mem) rargs ryields envH iters initAcc m = some (outs, m2) :=
                                            runLoopS_licm_step D split.1 split.2 rargs ryields env envH
                                              (fun bvals envB envBH hbd hbdH m' =>
                                                splitHoistTyped_commutes_rargs D hhs rargs forbidden rops tenv env envH m htyp hevH bvals envB envBH m' hbd hbdH)
                                              hnoopH
                                              (fun bvals envB hbd => bindResults_exists_of_some rargs bvals env envB envH hbd)
                                              iters initAcc m outs m2 hlp1'
                                          rw [hlp2]; dsimp only
                                          cases hbdr1 : bindResults env results outs with
                                          | none => rw [hbdr1] at hso; simp at hso
                                          | some eb1 =>
                                              rw [hbdr1] at hso
                                              simp only [Option.some.injEq, Prod.mk.injEq] at hso
                                              rcases hso with ⟨rfl, rfl⟩
                                              rcases bindResults_agree_except results outs ((split.1.flatMap MlirOp.results).map Prod.fst) env envH eb1 hag_hoist hbdr1 with
                                                ⟨ebH, hbdrH, hag1⟩
                                              rw [hbdrH]; exact ⟨ebH, rfl, hag1⟩
                    rcases hloop'_eval with ⟨env1H, hlp'_ev, hag1⟩
                    have hsingleton : evalOpsS D [.mk "scf.for" operands results attrs [.mk rargs split.2 ryields]] envH m = some (env1H, m1) := by
                      rw [evalOpsS.eq_def]; dsimp only; rw [hlp'_ev]; dsimp only; rw [evalOpsS.eq_def]
                    rw [hsingleton]; dsimp only
                    -- Step 2: `rest` on `env1H` agrees with `rest` on `env1` because hoisted defs are disjoint from `opsMentionedVars rest` and `retVal`!
                    have hrest_disj : ∀ v, (opsMentionedVars rest).contains v = true →
                        !((split.1.flatMap MlirOp.results).map Prod.fst).contains v = true := by
                      intro v hv
                      cases hc : ((split.1.flatMap MlirOp.results).map Prod.fst).contains v
                      · rfl
                      · have hmem : v ∈ (split.1.flatMap MlirOp.results).map Prod.fst :=
                          List.contains_iff_mem.mp hc
                        rw [List.mem_map] at hmem
                        rcases hmem with ⟨r, hr_mem, rfl⟩
                        have hf := (hfreshH r hr_mem).2
                        have hfv : forbidden.contains r.1 = true := by
                          simp only [forbidden, List.contains_cons, List.contains_append, hv, Bool.or_true, Bool.true_or]
                        rw [hfv] at hf; simp at hf
                    rcases evalOpsS_agree_except D ((split.1.flatMap MlirOp.results).map Prod.fst) rest env1 env1H envF m1 mF hrest_disj hag1 h with
                      ⟨envFH, hrestH, hagF⟩
                    have htenv' : EnvTyped D (tenv.filter (fun p => !results.any (fun r => r.1 == p.1))) env1H := by
                      intro x ty hmem
                      rw [List.mem_filter] at hmem
                      have hnot : results.any (fun r => r.1 == x) = false := by
                        simpa [Bool.not_eq_true'] using hmem.2
                      rw [evalSingleOpS_preserves_other D _ envH env1H m m1 x hlp'_ev hnot]
                      have hxt : tenv.any (fun p => p.1 == x) = true :=
                        List.any_eq_true.mpr ⟨(x, ty), hmem.1, beq_self_eq_true x⟩
                      rw [hagH x (Or.inl hxt)]
                      exact htyp x ty hmem.1
                    rcases licmOps_sound D hinv hftp hhs retVal rest (tenv.filter (fun p => !results.any (fun r => r.1 == p.1))) env1H envFH m1 mF htenv' hrestH with
                      ⟨envF', hlicmRest, hretRest⟩
                    refine ⟨envF', hlicmRest, ?_⟩
                    rw [hretRest]
                    have hret_disj : !((split.1.flatMap MlirOp.results).map Prod.fst).contains retVal = true := by
                      cases hc : ((split.1.flatMap MlirOp.results).map Prod.fst).contains retVal
                      · rfl
                      · have hmem : retVal ∈ (split.1.flatMap MlirOp.results).map Prod.fst :=
                          List.contains_iff_mem.mp hc
                        rw [List.mem_map] at hmem
                        rcases hmem with ⟨r, hr_mem, hreq⟩
                        have hf := (hfreshH r hr_mem).2
                        have hfv : forbidden.contains r.1 = true := by
                          rw [hreq]
                          exact List.contains_iff_mem.mpr (List.Mem.head _)
                        rw [hfv] at hf; simp at hf
                    exact (hagF retVal hret_disj).symm
              · -- Non-`scf.for` op: keep op in place and recurse on `rest`!
                have hlicm_eq : licmOps isHoistableTyped retVal tenv (.mk name operands results attrs regions :: rest) =
                    .mk name operands results attrs regions :: licmOps isHoistableTyped retVal (updateTenv (.mk name operands results attrs regions) tenv) rest := by
                  cases regions with
                  | nil => simp only [licmOps]
                  | cons r0 rs =>
                      cases rs with
                      | cons r1 rs' => simp only [licmOps]
                      | nil =>
                          cases r0 with
                          | mk rargs rops ryields =>
                              have hne : (name == "scf.for") = false := by
                                cases hnm : (name == "scf.for")
                                · rfl
                                · exfalso; exact hfor ⟨eq_of_beq hnm, ⟨_, rfl⟩⟩
                              simp only [licmOps, hne, Bool.false_eq_true, ↓reduceIte]
                rw [hlicm_eq]
                rw [evalOpsS.eq_def]; dsimp only
                rw [hso]; dsimp only
                have htyp1 := updateTenv_sound D hftp (.mk name operands results attrs regions) tenv env env1 m m1 htyp hso
                exact licmOps_sound D hinv hftp hhs retVal rest (updateTenv (.mk name operands results attrs regions) tenv) env1 envF m1 mF htyp1 h

/-- Helper: check that function argument names are pairwise distinct (standard MLIR SSA). -/
def argsNodup : List (ValId × MlirType) → Bool
  | [] => true
  | (k, _) :: rest => !rest.any (fun p => p.1 == k) && argsNodup rest

theorem envTyped_bindArgs_nodup {V M : Type} (D : StateDialectSem V M) :
    ∀ (ps : List (ValId × MlirType)) (vs : List V) (env env' : Env V),
      argsNodup ps = true →
      argsMatchTypesS D ps vs →
      bindResults env ps vs = some env' →
      EnvTyped D ps env'
  | [], [], _, _, _, _, _ => fun _ _ h => nomatch h
  | (k, ty) :: ps, v :: vs, env, env', hnd, ⟨hvty, hrest⟩, hbd => by
      simp only [argsNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      simp only [bindResults] at hbd
      have ih := envTyped_bindArgs_nodup D ps vs (env.set k v) env' hnd.2 hrest hbd
      intro x tx hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · rcases h1 with ⟨rfl, rfl⟩
        rw [bindResults_preserves_other ps vs (env.set k v) env' k hbd hnd.1]
        exact ⟨v, by simp [Env.set], hvty⟩
      · exact ih x tx h2
  | [], _ :: _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, h, _ => False.elim h

/-- Master Stateful Verified Compiler Pipeline:
    1. Ghost `@proof.*` erasure (`eraseProofOps`)
    2. Effect-aware recursive region DCE (`dceOps`)
    3. Certified Loop-Invariant Code Motion (`licmOps`) when `argsNodup fn.args = true` -/
def compileVerifiedState (isPure : MlirOp → Bool)
    (isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool)
    (fn : MlirFunc) : MlirFunc :=
  let ops1 := eraseProofOps fn.ops
  let ops2 := dceOps isPure ops1 fn.retVal
  let ops3 := if argsNodup fn.args then licmOps isHoistableTyped fn.retVal fn.args ops2 else ops2
  { fn with ops := ops3 }

theorem compileVerifiedState_sound {V M : Type} (D : StateDialectSem V M)
    (hinv : D.RegionInvariant)
    (heff : D.EffectSound)
    (hftp : FlatTypePreserving D)
    {isHoistableTyped : MlirOp → (ValId → Option MlirType) → Bool}
    (hhs : HoistableSound D isHoistableTyped)
    (fn : MlirFunc) (args : List V) (v : V)
    (hty : argsMatchTypesS D fn.args args) :
    evalFuncS D fn args = some v →
    evalFuncS D (compileVerifiedState D.isPure isHoistableTyped fn) args = some v := by
  intro h
  have h1 : evalFuncS D { fn with ops := eraseProofOps fn.ops } args = some v := by
    simp only [evalFuncS] at h ⊢
    cases hbind : bindResults Env.empty fn.args args with
    | none => rw [hbind] at h; simp at h
    | some env0 =>
        rw [hbind] at h; dsimp only at h ⊢
        rw [evalOpsS_eraseProofOps D hinv]
        exact h
  have h2 : evalFuncS D { fn with ops := dceOps D.isPure (eraseProofOps fn.ops) fn.retVal } args = some v :=
    dceOpsS_sound D hinv heff { fn with ops := eraseProofOps fn.ops } args v h1
  simp only [compileVerifiedState]
  cases hnd : argsNodup fn.args
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h2
  · simp only [↓reduceIte]
    simp only [evalFuncS] at h2 ⊢
    cases hbind : bindResults Env.empty fn.args args with
    | none => rw [hbind] at h2; simp at h2
    | some env0 =>
        rw [hbind] at h2; dsimp only at h2 ⊢
        cases hev : evalOpsS D (dceOps D.isPure (eraseProofOps fn.ops) fn.retVal) env0 D.initMem with
        | none => rw [hev] at h2; simp at h2
        | some res =>
            rcases res with ⟨envF, mF⟩
            rw [hev] at h2; dsimp only at h2
            have htyp0 := envTyped_bindArgs_nodup D fn.args args Env.empty env0 hnd hty hbind
            rcases licmOps_sound D hinv hftp hhs fn.retVal _ fn.args env0 envF D.initMem mF htyp0 hev with
              ⟨envF', hev', hret⟩
            rw [hev']; dsimp only
            rw [hret, h2]

/-! ## 7. Concrete Multi-Dialect Plugin: `arith + scf.if + scf.for + memref + proof` (`∀ w : Nat`) -/

inductive MemVal (w : Nat) where
  | bv     (v : BitVec w)
  | bool   (b : Bool)
  | idx    (n : Int)
  | memref (id : Nat)
  deriving Repr, BEq, DecidableEq

/-- Concrete 1D typed buffer heap: each allocated `memref` is a `List (BitVec w)`. -/
abbrev MemHeap (w : Nat) := List (List (BitVec w))

def MemHeap.alloc {w : Nat} (heap : MemHeap w) (len : Nat) : Nat × MemHeap w :=
  (heap.length, heap ++ [List.replicate len (BitVec.ofInt w 0)])

def MemHeap.load {w : Nat} (heap : MemHeap w) (id : Nat) (idx : Int) : Option (BitVec w) :=
  if idx < 0 then none
  else
    match heap[id]? with
    | none => none
    | some buf => buf[idx.toNat]?

def MemHeap.store {w : Nat} (heap : MemHeap w) (id : Nat) (idx : Int) (val : BitVec w) : Option (MemHeap w) :=
  if idx < 0 then none
  else
    match heap[id]? with
    | none => none
    | some buf =>
        if idx.toNat < buf.length then
          some (heap.set id (buf.set idx.toNat val))
        else none

/- Recursive effect-aware purity predicate for `arith + scf + memref + proof`:
    - `@proof.*` ops are pure (ghost);
    - flat `arith.*` ops are pure;
    - `memref.alloc`, `memref.load`, `memref.store` are **NOT** pure;
    - `scf.if` and `scf.for` are pure **ONLY IF** every op inside their regions is pure! -/
mutual
  def memArithIsPure : MlirOp → Bool
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        match regions with
        | [] =>
            op0.isProofOp ||
            name == "arith.constant" || name == "arith.addi" ||
            name == "arith.subi" || name == "arith.muli" ||
            name == "arith.andi" || name == "arith.ori" || name == "arith.xori" ||
            name == "arith.cmpi" || name == "arith.select"
        | r0 :: rs =>
            (name == "scf.if" || name == "scf.for") &&
            memArithRegionsPure (r0 :: rs)
  termination_by op => sizeOf op

  def memArithOpsPure : List MlirOp → Bool
    | [] => true
    | op :: rest => memArithIsPure op && memArithOpsPure rest
  termination_by ops => sizeOf ops

  def memArithRegionsPure : List MlirRegion → Bool
    | [] => true
    | .mk _ rops _ :: rs => memArithOpsPure rops && memArithRegionsPure rs
  termination_by rs => sizeOf rs
end

def isBvType : MlirType → Bool
  | MlirType.int k => k != 1
  | _ => false

def isArithIntOrIdxType : MlirType → Bool
  | MlirType.int k => k != 1
  | MlirType.index => true
  | _ => false

def isMemrefType : MlirType → Bool
  | MlirType.opaque _ => true
  | MlirType.tensor _ _ => true
  | _ => false

/-- Flat operation evaluator for `arith + memref + proof` over `(MemVal w, MemHeap w)`.
    Checks result types on flat ops so `FlatTypePreserving` holds unconditionally! -/
def evalMemArithOp (w : Nat) (op : MlirOp) (args : List (MemVal w)) (heap : MemHeap w) :
    Option (List (MemVal w) × MemHeap w) :=
  if op.isProofOp then
    some ([], heap)
  else
    match op.name, args with
    | "arith.constant", [] =>
        match op.getIntAttr "value", op.results with
        | some v, [(_, MlirType.index)] => some ([MemVal.idx v], heap)
        | some v, [(_, MlirType.int 1)] => some ([MemVal.bool (v != 0)], heap)
        | some v, [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (BitVec.ofInt w v)], heap) else none
        | _, _ => none
    | "arith.addi", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a + b)], heap) else none
        | _ => none
    | "arith.addi", [MemVal.idx a, MemVal.idx b] =>
        match op.results with
        | [(_, MlirType.index)] => some ([MemVal.idx (a + b)], heap)
        | _ => none
    | "arith.subi", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a - b)], heap) else none
        | _ => none
    | "arith.subi", [MemVal.idx a, MemVal.idx b] =>
        match op.results with
        | [(_, MlirType.index)] => some ([MemVal.idx (a - b)], heap)
        | _ => none
    | "arith.muli", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a * b)], heap) else none
        | _ => none
    | "arith.muli", [MemVal.idx a, MemVal.idx b] =>
        match op.results with
        | [(_, MlirType.index)] => some ([MemVal.idx (a * b)], heap)
        | _ => none
    | "arith.andi", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a &&& b)], heap) else none
        | _ => none
    | "arith.ori", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a ||| b)], heap) else none
        | _ => none
    | "arith.xori", [MemVal.bv a, MemVal.bv b] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (a ^^^ b)], heap) else none
        | _ => none
    | "arith.cmpi", [MemVal.bv a, MemVal.bv b] =>
        match op.getStrAttr "predicate", op.results with
        | some p, [(_, MlirType.int 1)] => (evalCmpi p a b).map (fun c => ([MemVal.bool c], heap))
        | _, _ => none
    | "arith.select", [MemVal.bool c, MemVal.bv t, MemVal.bv f] =>
        match op.results with
        | [(_, MlirType.int k)] => if k != 1 then some ([MemVal.bv (if c then t else f)], heap) else none
        | _ => none
    | "arith.select", [MemVal.bool c, MemVal.idx t, MemVal.idx f] =>
        match op.results with
        | [(_, MlirType.index)] => some ([MemVal.idx (if c then t else f)], heap)
        | _ => none
    | "arith.select", [MemVal.bool c, MemVal.bool t, MemVal.bool f] =>
        match op.results with
        | [(_, MlirType.int 1)] => some ([MemVal.bool (if c then t else f)], heap)
        | _ => none
    | "memref.alloc", [] =>
        match op.getIntAttr "size", op.results with
        | some sz, [(_, ty)] =>
            if sz ≥ 0 && isMemrefType ty then
              let (id, heap') := heap.alloc sz.toNat
              some ([MemVal.memref id], heap')
            else none
        | _, _ => none
    | "memref.load", [MemVal.memref id, MemVal.idx idx] =>
        match op.results with
        | [(_, MlirType.int k)] =>
            if k != 1 then
              (heap.load id idx).map (fun v => ([MemVal.bv v], heap))
            else none
        | _ => none
    | "memref.store", [MemVal.bv val, MemVal.memref id, MemVal.idx idx] =>
        match op.results with
        | [] => (heap.store id idx val).map (fun heap' => ([], heap'))
        | _ => none
    | _, _ => none

def memArithValHasType {w : Nat} : MemVal w → MlirType → Prop
  | MemVal.bool _,   MlirType.int 1    => True
  | MemVal.bv _,     MlirType.int k    => k ≠ 1
  | MemVal.idx _,    MlirType.index    => True
  | MemVal.memref _, MlirType.opaque _ => True
  | MemVal.memref _, MlirType.tensor _ _ => True
  | _, _ => False

/-- Width-polymorphic stateful `arith + scf.if + scf.for + memref + proof` dialect semantics. -/
def memArithDialect (w : Nat) : StateDialectSem (MemVal w) (MemHeap w) where
  initMem := []
  isPure := memArithIsPure
  evalOp := evalMemArithOp w
  controlRegion := fun op args =>
    if op.name == "scf.if" then
      match args with
      | [MemVal.bool b] => some (.branch (if b then 0 else 1) [])
      | _ => none
    else if op.name == "scf.for" then
      match args with
      | MemVal.idx lb :: MemVal.idx ub :: MemVal.idx step :: initAcc =>
          (indexRange lb ub step).map (fun ns => .loop 0 (ns.map MemVal.idx) initAcc)
      | _ => none
    else none
  valHasType := memArithValHasType

/-- Type-checked LICM hoistability predicate for `memArithDialect`:
    identifies flat, pure, total `arith.*` ops whose operand types match their result type! -/
def memArithIsHoistableTyped (op : MlirOp) (tyOf : ValId → Option MlirType) : Bool :=
  match op with
  | .mk name operands results attrs [] =>
      if name == "arith.constant" then
        match operands, results with
        | [], [(_, ty)] =>
            ((MlirOp.mk "arith.constant" [] [("", ty)] attrs []).getIntAttr "value").isSome &&
            (match ty with | MlirType.index => true | MlirType.int _ => true | _ => false)
        | _, _ => false
      else if name == "arith.addi" || name == "arith.subi" || name == "arith.muli" then
        match operands, results with
        | [a, b], [(_, ty)] =>
            isArithIntOrIdxType ty && decide (tyOf a = some ty) && decide (tyOf b = some ty)
        | _, _ => false
      else if name == "arith.andi" || name == "arith.ori" || name == "arith.xori" then
        match operands, results with
        | [a, b], [(_, ty)] =>
            isBvType ty && decide (tyOf a = some ty) && decide (tyOf b = some ty)
        | _, _ => false
      else false
  | _ => false

/-! ### 7b. Soundness Proofs for `memArithDialect` -/

theorem memArithDialect_regionInvariant (w : Nat) : (memArithDialect w).RegionInvariant := by
  intro _ _ _ _ _ _ _; rfl

theorem memArithOpsPure_mem : ∀ ops, memArithOpsPure ops = true → ∀ op ∈ ops, memArithIsPure op = true
  | [], _, _, h => nomatch h
  | op :: rest, h, x, hx => by
      rw [memArithOpsPure.eq_def] at h
      simp only [Bool.and_eq_true] at h
      cases hx with
      | head => exact h.1
      | tail _ hmem => exact memArithOpsPure_mem rest h.2 x hmem

theorem memArithRegionsPure_mem :
    ∀ rs, memArithRegionsPure rs = true → ∀ reg ∈ rs, ∀ inner ∈ reg.ops, memArithIsPure inner = true
  | [], _, _, h => nomatch h
  | .mk rargs rops ryields :: rs, h, reg, hreg => by
      rw [memArithRegionsPure.eq_def] at h
      simp only [Bool.and_eq_true] at h
      cases hreg with
      | head => exact memArithOpsPure_mem rops h.1
      | tail _ hmem => exact memArithRegionsPure_mem rs h.2 reg hmem

theorem memArithDialect_effectSound (w : Nat) : (memArithDialect w).EffectSound where
  pure_flat_mem := by
    intro op args m outs m' hpure hregs hev
    cases op with
    | mk name operands results attrs regions =>
        simp only [MlirOp.regions] at hregs; subst hregs
        simp only [memArithDialect] at hpure
        rw [memArithIsPure.eq_def] at hpure
        dsimp only at hpure
        simp only [memArithDialect, evalMemArithOp] at hev ⊢
        cases hp : (MlirOp.mk name operands results attrs []).isProofOp
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hpure hev ⊢
          dsimp only [MlirOp.name] at hev ⊢
          have hnot_alloc : name ≠ "memref.alloc" := by intro h; subst h; simp at hpure
          have hnot_load  : name ≠ "memref.load"  := by intro h; subst h; simp at hpure
          have hnot_store : name ≠ "memref.store" := by intro h; subst h; simp at hpure
          split at hev <;> (
            try (exfalso; exact hnot_alloc rfl)
            try (exfalso; exact hnot_load rfl)
            try (exfalso; exact hnot_store rfl)
            try (simp at hev; done)
            all_goals (
              split at hev <;> try (simp at hev; done)
              all_goals (
                try (split at hev <;> try (simp at hev; done))
                all_goals (
                  try (simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hev)
                  try (rcases hev with ⟨_, _, _, rfl⟩; exact ⟨rfl, fun m2 => by simp_all⟩)
                  try (rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, fun m2 => by simp_all⟩)
                )
              )
            )
          )
        · simp only [hp, ↓reduceIte] at hev ⊢
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact ⟨rfl, fun _ => rfl⟩
  pure_region_body := by
    intro n o r a gs hpure reg hreg inner hinner
    cases gs with
    | nil => nomatch hreg
    | cons r0 rs =>
        simp only [memArithDialect] at hpure ⊢
        rw [memArithIsPure.eq_def] at hpure
        dsimp only at hpure
        simp only [Bool.and_eq_true] at hpure
        exact memArithRegionsPure_mem (r0 :: rs) hpure.2 reg hreg inner hinner

theorem memArithDialect_flatTypePreserving (w : Nat) :
    FlatTypePreserving (memArithDialect w) := by
  intro op args m outs m' env env' hnp hregs hev hbd x ty hmem
  cases op with
  | mk name operands results attrs regions =>
      simp only [MlirOp.regions] at hregs; subst hregs
      simp only [memArithDialect, evalMemArithOp, hnp, Bool.false_eq_true, ↓reduceIte] at hev
      simp only [MlirOp.results] at hbd hmem
      have hsingle : ∀ {r : ValId} {rty : MlirType} {val : MemVal w},
          (MlirOp.mk name operands results attrs []).results = [(r, rty)] →
          [val] = outs → memArithValHasType val rty →
          ∃ v, env' x = some v ∧ (memArithDialect w).valHasType v ty := by
        intro r rty val hres houts hty
        simp only [MlirOp.results] at hres
        subst hres; subst houts
        simp only [bindResults, Option.some.injEq] at hbd; subst hbd
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨val, by simp [Env.set], hty⟩
      split at hev
      · -- arith.constant
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ MlirType.index _ (by assumption) hev.1 trivial
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ (MlirType.int 1) _ (by assumption) hev.1 trivial
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.addi bv
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.addi idx
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ MlirType.index _ (by assumption) hev.1 trivial
        · simp at hev
      · -- arith.subi bv
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.subi idx
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ MlirType.index _ (by assumption) hev.1 trivial
        · simp at hev
      · -- arith.muli bv
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.muli idx
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ MlirType.index _ (by assumption) hev.1 trivial
        · simp at hev
      · -- arith.andi
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.ori
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.xori
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.cmpi
        split at hev
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hev
          rcases hev with ⟨c, _, h1, _⟩
          exact @hsingle _ (MlirType.int 1) _ (by assumption) h1 trivial
        · simp at hev
      · -- arith.select bv
        split at hev
        · split at hev
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            exact @hsingle _ (MlirType.int _) _ (by assumption) hev.1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- arith.select idx
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ MlirType.index _ (by assumption) hev.1 trivial
        · simp at hev
      · -- arith.select bool
        split at hev
        · simp only [Option.some.injEq, Prod.mk.injEq] at hev
          exact @hsingle _ (MlirType.int 1) _ (by assumption) hev.1 trivial
        · simp at hev
      · -- memref.alloc
        split at hev
        · rename_i sz _ rty _ hres
          split at hev
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            have hmt : memArithValHasType (w := w) (MemVal.memref (m.alloc sz.toNat).1) rty := by
              cases rty <;> simp_all [isMemrefType, memArithValHasType]
            exact hsingle hres hev.1 hmt
          · simp at hev
        · simp at hev
      · -- memref.load
        split at hev
        · split at hev
          · rename_i hk
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hev
            rcases hev with ⟨v, _, h1, _⟩
            exact @hsingle _ (MlirType.int _) _ (by assumption) h1 (by simpa [memArithValHasType] using hk)
          · simp at hev
        · simp at hev
      · -- memref.store
        split at hev
        · exfalso; rename_i hnil; simp [MlirOp.results] at hnil; simp [hnil] at hmem
        · simp at hev
      · simp at hev

theorem memArithValHasType_int_ne_one {w k : Nat} {v : MemVal w}
    (hk : k ≠ 1) (h : memArithValHasType v (MlirType.int k)) :
    ∃ bv, v = MemVal.bv bv := by
  cases v with
  | bv bv => exact ⟨bv, rfl⟩
  | bool _ =>
      cases k with
      | zero => simp [memArithValHasType] at h
      | succ k' => cases k' with | zero => exact absurd rfl hk | succ _ => simp [memArithValHasType] at h
  | idx _ => simp [memArithValHasType] at h
  | memref _ => simp [memArithValHasType] at h

theorem memArithValHasType_index {w : Nat} {v : MemVal w}
    (h : memArithValHasType v MlirType.index) :
    ∃ n, v = MemVal.idx n := by
  cases v with
  | idx n => exact ⟨n, rfl⟩
  | bv _ => simp [memArithValHasType] at h
  | bool _ => simp [memArithValHasType] at h
  | memref _ => simp [memArithValHasType] at h

theorem lookupType_mem {tenv : List (ValId × MlirType)} {v : ValId} {ty : MlirType}
    (h : lookupType tenv v = some ty) : (v, ty) ∈ tenv := by
  simp only [lookupType] at h
  cases hf : tenv.find? (fun p => p.1 == v) with
  | none => rw [hf] at h; simp at h
  | some p =>
      rw [hf] at h
      rcases p with ⟨k, t⟩
      simp only [Option.some.injEq] at h
      subst h
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      have hkv : k = v := eq_of_beq hpred
      subst hkv
      exact hmem

theorem envTyped_set_fresh {w : Nat} {tenv : List (ValId × MlirType)} {env : Env (MemVal w)}
    {r : ValId} {ty : MlirType} {v : MemVal w}
    (htyp : EnvTyped (memArithDialect w) tenv env)
    (hfresh : !tenv.any (fun p => p.1 == r) = true)
    (hvty : memArithValHasType v ty) :
    EnvTyped (memArithDialect w) ((r, ty) :: tenv) (env.set r v) := by
  intro x tx hx
  simp only [List.mem_cons] at hx
  rcases hx with ⟨rfl, rfl⟩ | hmem
  · exact ⟨v, by simp [Env.set], hvty⟩
  · have hxr : (x == r) = false := by
      cases h : (x == r)
      · rfl
      · have heq : x = r := eq_of_beq h
        subst heq
        have hany : tenv.any (fun p => p.1 == x) = true :=
          List.any_eq_true.mpr ⟨(x, tx), hmem, beq_self_eq_true x⟩
        rw [hany] at hfresh; simp at hfresh
    simpa [Env.set, hxr] using htyp x tx hmem

theorem memArithHoistable_sound (w : Nat) :
    HoistableSound (memArithDialect w) memArithIsHoistableTyped where
  flat_nonproof := by
    intro op tyOf h
    cases op with
    | mk name operands results attrs regions =>
        unfold memArithIsHoistableTyped at h
        cases regions with
        | cons _ _ => simp at h
        | nil =>
            dsimp only at h
            split at h
            · rename_i hnm
              have heq : name = "arith.constant" := eq_of_beq hnm
              subst heq
              exact ⟨by simp [MlirOp.isProofOp, MlirOp.name], rfl⟩
            · split at h
              · rename_i hnm
                refine ⟨?_, rfl⟩
                simp only [MlirOp.isProofOp, MlirOp.name]
                simp only [Bool.or_eq_true, beq_iff_eq] at hnm
                rcases hnm with (rfl | rfl) | rfl <;> decide
              · split at h
                · rename_i hnm
                  refine ⟨?_, rfl⟩
                  simp only [MlirOp.isProofOp, MlirOp.name]
                  simp only [Bool.or_eq_true, beq_iff_eq] at hnm
                  rcases hnm with (rfl | rfl) | rfl <;> decide
                · simp at h
  eval_total := by
    intro op tenv env m hcan hfresh htyp
    cases op with
    | mk name operands results attrs regions =>
        unfold memArithIsHoistableTyped at hcan
        cases regions with
        | cons _ _ => simp at hcan
        | nil =>
            dsimp only at hcan
            split at hcan
            · rename_i hnm
              have heq : name = "arith.constant" := eq_of_beq hnm
              subst heq
              cases operands with
              | cons _ _ => simp at hcan
              | nil =>
                  cases results with
                  | nil => simp at hcan
                  | cons p rest =>
                      cases rest with
                      | cons _ _ => simp at hcan
                      | nil =>
                          rcases p with ⟨r, ty⟩
                          simp only [Bool.and_eq_true] at hcan
                          rcases hcan with ⟨hval, hty⟩
                          have hfr : !tenv.any (fun p => p.1 == r) = true := hfresh (r, ty) (List.Mem.head _)
                          cases hv : (MlirOp.mk "arith.constant" [] [("", ty)] attrs []).getIntAttr "value" with
                          | none => rw [hv] at hval; simp at hval
                          | some iv =>
                              have hv' : (MlirOp.mk "arith.constant" [] [(r, ty)] attrs []).getIntAttr "value" = some iv := hv
                              cases ty with
                              | index =>
                                  refine ⟨[MemVal.idx iv], env.set r (MemVal.idx iv), by simp [MlirOp.operands, lookupAll], ?_, rfl,
                                    envTyped_set_fresh htyp hfr trivial⟩
                                  intro args hlu
                                  simp only [MlirOp.operands, lookupAll, Option.some.injEq] at hlu; subst hlu
                                  exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv'],
                                         fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv']⟩
                              | int k =>
                                  by_cases hk : k = 1
                                  · subst hk
                                    refine ⟨[MemVal.bool (iv != 0)], env.set r (MemVal.bool (iv != 0)), by simp [MlirOp.operands, lookupAll], ?_, rfl,
                                      envTyped_set_fresh htyp hfr trivial⟩
                                    intro args hlu
                                    simp only [MlirOp.operands, lookupAll, Option.some.injEq] at hlu; subst hlu
                                    exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv'],
                                           fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv']⟩
                                  · have hkne : (k != 1) = true := by simp [hk]
                                    refine ⟨[MemVal.bv (BitVec.ofInt w iv)], env.set r (MemVal.bv (BitVec.ofInt w iv)), by simp [MlirOp.operands, lookupAll], ?_, rfl,
                                      envTyped_set_fresh htyp hfr hk⟩
                                    intro args hlu
                                    simp only [MlirOp.operands, lookupAll, Option.some.injEq] at hlu; subst hlu
                                    exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv', hkne],
                                           fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hv', hkne]⟩
                              | _ => simp at hty
            · split at hcan
              · rename_i hnm
                cases operands with
                | nil => simp at hcan
                | cons a os1 =>
                    cases os1 with
                    | nil => simp at hcan
                    | cons b os2 =>
                        cases os2 with
                        | cons _ _ => simp at hcan
                        | nil =>
                            cases results with
                            | nil => simp at hcan
                            | cons p rest =>
                                cases rest with
                                | cons _ _ => simp at hcan
                                | nil =>
                                    rcases p with ⟨r, ty⟩
                                    have hfr : !tenv.any (fun p => p.1 == r) = true := hfresh (r, ty) (List.Mem.head _)
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
                                    rcases hcan with ⟨⟨hty_ok, ha_ty⟩, hb_ty⟩
                                    rcases htyp a ty (lookupType_mem ha_ty) with ⟨va, hva, hva_ty⟩
                                    rcases htyp b ty (lookupType_mem hb_ty) with ⟨vb, hvb, hvb_ty⟩
                                    have hlu_ab : lookupAll env [a, b] = some [va, vb] := by simp [lookupAll, hva, hvb]
                                    simp only [Bool.or_eq_true, beq_iff_eq] at hnm
                                    cases ty with
                                    | index =>
                                        rcases memArithValHasType_index hva_ty with ⟨na, rfl⟩
                                        rcases memArithValHasType_index hvb_ty with ⟨nb, rfl⟩
                                        rcases hnm with (rfl | rfl) | rfl
                                        · refine ⟨[MemVal.idx (na + nb)], env.set r (MemVal.idx (na + nb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr trivial⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results]⟩
                                        · refine ⟨[MemVal.idx (na - nb)], env.set r (MemVal.idx (na - nb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr trivial⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results]⟩
                                        · refine ⟨[MemVal.idx (na * nb)], env.set r (MemVal.idx (na * nb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr trivial⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results]⟩
                                    | int k =>
                                        have hk : k ≠ 1 := by simpa [isArithIntOrIdxType] using hty_ok
                                        have hkne : (k != 1) = true := by simp [hk]
                                        rcases memArithValHasType_int_ne_one hk hva_ty with ⟨ba, rfl⟩
                                        rcases memArithValHasType_int_ne_one hk hvb_ty with ⟨bb, rfl⟩
                                        rcases hnm with (rfl | rfl) | rfl
                                        · refine ⟨[MemVal.bv (ba + bb)], env.set r (MemVal.bv (ba + bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr hk⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                        · refine ⟨[MemVal.bv (ba - bb)], env.set r (MemVal.bv (ba - bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr hk⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                        · refine ⟨[MemVal.bv (ba * bb)], env.set r (MemVal.bv (ba * bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                            envTyped_set_fresh htyp hfr hk⟩
                                          intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                          exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                 fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                    | _ => simp [isArithIntOrIdxType] at hty_ok
              · split at hcan
                · rename_i hnm
                  cases operands with
                  | nil => simp at hcan
                  | cons a os1 =>
                      cases os1 with
                      | nil => simp at hcan
                      | cons b os2 =>
                          cases os2 with
                          | cons _ _ => simp at hcan
                          | nil =>
                              cases results with
                              | nil => simp at hcan
                              | cons p rest =>
                                  cases rest with
                                  | cons _ _ => simp at hcan
                                  | nil =>
                                      rcases p with ⟨r, ty⟩
                                      have hfr : !tenv.any (fun p => p.1 == r) = true := hfresh (r, ty) (List.Mem.head _)
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
                                      rcases hcan with ⟨⟨hty_ok, ha_ty⟩, hb_ty⟩
                                      rcases htyp a ty (lookupType_mem ha_ty) with ⟨va, hva, hva_ty⟩
                                      rcases htyp b ty (lookupType_mem hb_ty) with ⟨vb, hvb, hvb_ty⟩
                                      have hlu_ab : lookupAll env [a, b] = some [va, vb] := by simp [lookupAll, hva, hvb]
                                      simp only [Bool.or_eq_true, beq_iff_eq] at hnm
                                      cases ty with
                                      | int k =>
                                          have hk : k ≠ 1 := by simpa [isBvType] using hty_ok
                                          have hkne : (k != 1) = true := by simp [hk]
                                          rcases memArithValHasType_int_ne_one hk hva_ty with ⟨ba, rfl⟩
                                          rcases memArithValHasType_int_ne_one hk hvb_ty with ⟨bb, rfl⟩
                                          rcases hnm with (rfl | rfl) | rfl
                                          · refine ⟨[MemVal.bv (ba &&& bb)], env.set r (MemVal.bv (ba &&& bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                              envTyped_set_fresh htyp hfr hk⟩
                                            intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                            exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                   fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                          · refine ⟨[MemVal.bv (ba ||| bb)], env.set r (MemVal.bv (ba ||| bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                              envTyped_set_fresh htyp hfr hk⟩
                                            intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                            exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                   fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                          · refine ⟨[MemVal.bv (ba ^^^ bb)], env.set r (MemVal.bv (ba ^^^ bb)), by simp [MlirOp.operands, hlu_ab], ?_, rfl,
                                              envTyped_set_fresh htyp hfr hk⟩
                                            intro args hlu; simp only [MlirOp.operands] at hlu; rw [hlu_ab] at hlu; simp only [Option.some.injEq] at hlu; subst hlu
                                            exact ⟨by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne],
                                                   fun m2 => by simp [memArithDialect, evalMemArithOp, MlirOp.isProofOp, MlirOp.name, MlirOp.results, hkne]⟩
                                      | _ => simp [isBvType] at hty_ok
                · simp at hcan

/-- Universal Master Stateful Compiler Theorem (`arith + scf.if + scf.for + memref + proof`, `∀ w : Nat`):
    Proof erasure + Effect-aware recursive DCE + Certified LICM preserves exact `(retVal, finalMem)`! -/
theorem memArithCompiler_sound (w : Nat) (fn : MlirFunc)
    (args : List (MemVal w)) (v : MemVal w)
    (hty : argsMatchTypesS (memArithDialect w) fn.args args) :
    evalFuncS (memArithDialect w) fn args = some v →
    evalFuncS (memArithDialect w)
      (compileVerifiedState memArithIsPure memArithIsHoistableTyped fn) args = some v :=
  compileVerifiedState_sound (memArithDialect w)
    (memArithDialect_regionInvariant w)
    (memArithDialect_effectSound w)
    (memArithDialect_flatTypePreserving w)
    (memArithHoistable_sound w) fn args v hty

/-! ## 8. Symbolic Execution Lemmas (for Automated Gate A Proof Discharging) -/

theorem optHold_true {α : Type} (o : Option α) : optHold o (fun _ => True) = True := by
  cases o <;> rfl

theorem optHold_bind {α β : Type} (o : Option α) (f : α → Option β) (P : β → Prop) :
    optHold (o.bind f) P = optHold o (fun x => optHold (f x) P) := by
  cases o <;> rfl

theorem optHold_map {α β : Type} (o : Option α) (f : α → β) (P : β → Prop) :
    optHold (o.map f) P = optHold o (fun x => P (f x)) := by
  cases o <;> rfl

theorem evalOpsS_nil_eq {V M : Type} (D : StateDialectSem V M) (env : Env V) (m : M) :
    evalOpsS D [] env m = some (env, m) := by
  rw [evalOpsS.eq_def]

theorem evalOpsS_cons_eq_bind {V M : Type} (D : StateDialectSem V M)
    (op : MlirOp) (rest : List MlirOp) (env : Env V) (m : M) :
    evalOpsS D (op :: rest) env m =
    (evalSingleOpS D op env m).bind (fun p => evalOpsS D rest p.1 p.2) := by
  rw [evalOpsS.eq_def]
  dsimp only
  cases evalSingleOpS D op env m <;> rfl

theorem evalObligationsS_nil_eq {V M : Type} (D : StateDialectSem V M) (env : Env V) (m : M) :
    evalObligationsS D [] env m = True := by
  rw [evalObligationsS.eq_def]

theorem evalObligationsS_cons_eq {V M : Type} (D : StateDialectSem V M)
    (op : MlirOp) (rest : List MlirOp) (env : Env V) (m : M) :
    evalObligationsS D (op :: rest) env m =
    (evalSingleObligS D op env m ∧
     optHold (evalSingleOpS D op env m) (fun p => evalObligationsS D rest p.1 p.2)) := by
  rw [evalObligationsS.eq_def]
  dsimp only
  cases evalSingleOpS D op env m <;> rfl

theorem evalSingleOpS_scfIf {w : Nat} (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (tArgs : List (ValId × MlirType)) (tOps : List MlirOp) (tYields : List ValId)
    (eArgs : List (ValId × MlirType)) (eOps : List MlirOp) (eYields : List ValId)
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleOpS (memArithDialect w)
      (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields]) env heap =
    match lookupAll env operands with
    | some [MemVal.bool b] =>
        if b then
          match bindResults env tArgs [] with
          | none => none
          | some envB =>
              match evalOpsS (memArithDialect w) tOps envB heap with
              | none => none
              | some (envR, heap') =>
                  match lookupAll envR tYields with
                  | none => none
                  | some outs =>
                      match bindResults env results outs with
                      | none => none
                      | some env' => some (env', heap')
        else
          match bindResults env eArgs [] with
          | none => none
          | some envB =>
              match evalOpsS (memArithDialect w) eOps envB heap with
              | none => none
              | some (envR, heap') =>
                  match lookupAll envR eYields with
                  | none => none
                  | some outs =>
                      match bindResults env results outs with
                      | none => none
                      | some env' => some (env', heap')
    | _ => none := by
  rw [evalSingleOpS.eq_def]
  dsimp only
  have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte]
  cases lookupAll env operands with
  | none => rfl
  | some args =>
      cases args with
      | nil => rfl
      | cons a0 as0 =>
          cases a0 <;> try rfl
          cases as0 with
          | cons _ _ => rfl
          | nil =>
              rename_i b
              cases b
              · dsimp only
                have hctrl : (memArithDialect w).controlRegion
                    (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields])
                    [MemVal.bool false] = some (.branch 1 []) := rfl
                rw [hctrl]
                simp only [Bool.false_eq_true, ↓reduceIte, getRegion?]
                cases bindResults env eArgs [] with
                | none => rfl
                | some envB =>
                    dsimp only
                    cases evalOpsS (memArithDialect w) eOps envB heap with
                    | none => rfl
                    | some res =>
                        rcases res with ⟨envR, heap'⟩
                        dsimp only
                        cases lookupAll envR eYields with
                        | none => rfl
                        | some outs => dsimp only; cases bindResults env results outs <;> rfl
              · dsimp only
                have hctrl : (memArithDialect w).controlRegion
                    (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields])
                    [MemVal.bool true] = some (.branch 0 []) := rfl
                rw [hctrl]
                simp only [↓reduceIte, getRegion?]
                cases bindResults env tArgs [] with
                | none => rfl
                | some envB =>
                    dsimp only
                    cases evalOpsS (memArithDialect w) tOps envB heap with
                    | none => rfl
                    | some res =>
                        rcases res with ⟨envR, heap'⟩
                        dsimp only
                        cases lookupAll envR tYields with
                        | none => rfl
                        | some outs => dsimp only; cases bindResults env results outs <;> rfl

theorem evalSingleObligS_scfIf {w : Nat} (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (tArgs : List (ValId × MlirType)) (tOps : List MlirOp) (tYields : List ValId)
    (eArgs : List (ValId × MlirType)) (eOps : List MlirOp) (eYields : List ValId)
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleObligS (memArithDialect w)
      (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields]) env heap =
    match lookupAll env operands with
    | some [MemVal.bool b] =>
        if b then
          match bindResults env tArgs [] with
          | none => True
          | some envB => evalObligationsS (memArithDialect w) tOps envB heap
        else
          match bindResults env eArgs [] with
          | none => True
          | some envB => evalObligationsS (memArithDialect w) eOps envB heap
    | _ => True := by
  rw [evalSingleObligS.eq_def]
  dsimp only
  have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte]
  cases lookupAll env operands with
  | none => rfl
  | some args =>
      cases args with
      | nil => rfl
      | cons a0 as0 =>
          cases a0 <;> try rfl
          cases as0 with
          | cons _ _ => rfl
          | nil =>
              rename_i b
              cases b
              · dsimp only
                have hctrl : (memArithDialect w).controlRegion
                    (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields])
                    [MemVal.bool false] = some (.branch 1 []) := rfl
                rw [hctrl]
                simp only [Bool.false_eq_true, ↓reduceIte, getRegion?]
                cases bindResults env eArgs [] <;> rfl
              · dsimp only
                have hctrl : (memArithDialect w).controlRegion
                    (.mk "scf.if" operands results attrs [.mk tArgs tOps tYields, .mk eArgs eOps eYields])
                    [MemVal.bool true] = some (.branch 0 []) := rfl
                rw [hctrl]
                simp only [↓reduceIte, getRegion?]
                cases bindResults env tArgs [] <;> rfl

theorem evalSingleOpS_memFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleOpS (memArithDialect w) (.mk name operands results attrs []) env heap =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      some (env, heap)
    else
      match lookupAll env operands with
      | none => none
      | some args =>
          match evalMemArithOp w (.mk name operands results attrs []) args heap with
          | none => none
          | some (outs, heap') =>
              match bindResults env results outs with
              | none => none
              | some env' => some (env', heap') := by
  rw [evalSingleOpS.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands with
    | none => rfl
    | some args =>
        dsimp only [memArithDialect]
        cases evalMemArithOp w (.mk name operands results attrs []) args heap with
        | none => rfl
        | some res =>
            rcases res with ⟨outs, heap'⟩
            dsimp only
            cases bindResults env results outs <;> rfl

theorem evalSingleObligS_memFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleObligS (memArithDialect w) (.mk name operands results attrs []) env heap =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      match name, operands with
      | "proof.assert_eq", [a, b] => env a = env b
      | "proof.budget", _ => budgetOblig (.mk name operands results attrs [])
      | _, _ => True
    else True := by
  rw [evalSingleObligS.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands <;> rfl

theorem evalSingleOpS_scfFor {w : Nat} (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (rargs : List (ValId × MlirType)) (rops : List MlirOp) (ryields : List ValId)
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleOpS (memArithDialect w) (.mk "scf.for" operands results attrs [.mk rargs rops ryields]) env heap =
    match lookupAll env operands with
    | some (MemVal.idx lb :: MemVal.idx ub :: MemVal.idx step :: initAcc) =>
        match indexRange lb ub step with
        | none => none
        | some ns =>
            match runLoopS (fun e mem => evalOpsS (memArithDialect w) rops e mem)
                    rargs ryields env (ns.map MemVal.idx) initAcc heap with
            | none => none
            | some (outs, heap') =>
                match bindResults env results outs with
                | none => none
                | some env' => some (env', heap')
    | _ => none := by
  rw [evalSingleOpS.eq_def]
  dsimp only
  have hnp : ("scf.for" == "proof.assert_eq" || "scf.for" == "proof.equiv" || "scf.for" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte]
  cases lookupAll env operands with
  | none => rfl
  | some args =>
      cases args with
      | nil => rfl
      | cons a0 as0 =>
          cases a0 <;> try rfl
          cases as0 with
          | nil => rfl
          | cons a1 as1 =>
              cases a1 <;> try rfl
              cases as1 with
              | nil => rfl
              | cons a2 initAcc =>
                  cases a2 <;> try rfl
                  rename_i lb ub step
                  dsimp only
                  have hctrl : (memArithDialect w).controlRegion
                      (.mk "scf.for" operands results attrs [.mk rargs rops ryields])
                      (MemVal.idx lb :: MemVal.idx ub :: MemVal.idx step :: initAcc) =
                      (indexRange lb ub step).map (fun ns => .loop 0 (ns.map MemVal.idx) initAcc) := rfl
                  rw [hctrl]
                  cases indexRange lb ub step with
                  | none => rfl
                  | some ns =>
                      simp only [Option.map_some, getRegion?]
                      cases runLoopS (fun e mem => evalOpsS (memArithDialect w) rops e mem)
                              rargs ryields env (ns.map MemVal.idx) initAcc heap with
                      | none => rfl
                      | some res =>
                          rcases res with ⟨outs, heap'⟩
                          dsimp only
                          cases bindResults env results outs <;> rfl

theorem evalSingleObligS_scfFor {w : Nat} (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (rargs : List (ValId × MlirType)) (rops : List MlirOp) (ryields : List ValId)
    (env : Env (MemVal w)) (heap : MemHeap w) :
    evalSingleObligS (memArithDialect w) (.mk "scf.for" operands results attrs [.mk rargs rops ryields]) env heap =
    match lookupAll env operands with
    | some (MemVal.idx lb :: MemVal.idx ub :: MemVal.idx step :: initAcc) =>
        match indexRange lb ub step with
        | none => True
        | some ns =>
            runLoopObligsS (fun e mem => evalOpsS (memArithDialect w) rops e mem)
              (fun e mem => evalObligationsS (memArithDialect w) rops e mem)
              rargs ryields env (ns.map MemVal.idx) initAcc heap
    | _ => True := by
  rw [evalSingleObligS.eq_def]
  dsimp only
  have hnp : ("scf.for" == "proof.assert_eq" || "scf.for" == "proof.equiv" || "scf.for" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte]
  cases lookupAll env operands with
  | none => rfl
  | some args =>
      cases args with
      | nil => rfl
      | cons a0 as0 =>
          cases a0 <;> try rfl
          cases as0 with
          | nil => rfl
          | cons a1 as1 =>
              cases a1 <;> try rfl
              cases as1 with
              | nil => rfl
              | cons a2 initAcc =>
                  cases a2 <;> try rfl
                  rename_i lb ub step
                  dsimp only
                  have hctrl : (memArithDialect w).controlRegion
                      (.mk "scf.for" operands results attrs [.mk rargs rops ryields])
                      (MemVal.idx lb :: MemVal.idx ub :: MemVal.idx step :: initAcc) =
                      (indexRange lb ub step).map (fun ns => .loop 0 (ns.map MemVal.idx) initAcc) := rfl
                  rw [hctrl]
                  cases indexRange lb ub step with
                  | none => rfl
                  | some ns => simp only [Option.map_some, getRegion?]

end MlirMemCore
