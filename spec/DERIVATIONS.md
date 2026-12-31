# Two tests of the proposed basis

[Foundations](FOUNDATIONS.md) · [Implementation audit](MODEL_AUDIT.md)

These are mathematical checks of the design. They assume the stated mappings from MLIR. The [kernel theorem index](THEOREMS.md) tracks implemented guarantees separately.

## Transfer to subset queries

Apply role selection, projection and scoped queries to [subset operations][subset]. The [verifier][defaults] requires exactly one role. Read the destination of an insertion or the source of an extraction as container `C`. Assume a valid receiver slice and matching ranks when both descriptions exist.

For the [default equivalence test][defaults], a positive answer requires the candidate description, the caller's `E(C₁,C₂)` and [proved equality][bounds] of every corresponding offset, size and stride. Together they suffice. For fixed descriptors and comparison evidence, enlarging `E` preserves a positive answer. Replacing it with SSA identity can lose one. A false answer can also reflect missing evidence. Keep `E` as a parameter.

**An additional guarantee.** In a common logical coordinate system, a rectangular slice maps a position tuple `k` to coordinates `oᵢ + sᵢ kᵢ` with `0 ≤ kᵢ < nᵢ`. Assume valid nonnegative indices and positive strides. A common coordinate tuple must agree under each projection. Thus different residues modulo a common stride in one dimension prove disjointness. The result survives restriction or repetition of positions.

For `(offset,size,stride)` equal to `(0,3,2)` and `(1,3,2)`, neither direction of the [default bound][bounds] `o₁ + n₁ s₁ ≤ o₂` holds. Yet the positions select even and odd indices. This source-level deduction concerns logical coordinates. A physical alias claim needs a storage mapping. The native callback retains its own answer.

## Feedback

Fix the environment and private static choices. Let `B,X` be complete lattices of boundary and private facts. Let the observable results `Y` be preordered. Suppose `f,g,c` below are monotone and the intended meaning is least closure.

```text
x(b) = μ x. f(b,x)       u(b) = g(b,x(b))       b* = μ b. c(u(b))
μ (b,x). (c(g(b,x)), f(b,x)) = (b*, x(b*))
```

For any pre-fixed pair `(b,x)`, leastness gives `x(b) ≤ x`, then `c(u(b)) ≤ b`, hence `b* ≤ b`. The proposed pair is fixed and below every such pair. This is Bekić elimination. The exported response `u` supports further feedback without reading the private graph.

**How much must the caller see?** Order between responses holds pointwise exactly when it holds between observed outputs for every monotone caller `c`. In reverse, use a constant caller to test each input. Thus merging distinguishable responses loses a valid test when all such callers are admitted and outputs are observable. Restricted MLIR contexts may need less information. In particular, this argument does not identify the smallest representation for hidden nondeterministic choices.

<details>
<summary>Standalone Lean checks with Mathlib</summary>

Run from `essence/` with `sed -n '/^import Mathlib/,/^end Boundary/p' ../spec/DERIVATIONS.md | lake env lean --stdin`.

```lean
import Mathlib.Order.FixedPoints

namespace Positions

variable {I J A : Type*} {p : I → A} {q : J → A}

def apart (p : I → A) (q : J → A) := ∀ i j, p i ≠ q j

theorem restrict {U V : Type*} (h : apart p q) (u : U → I) (v : V → J) :
    apart (p ∘ u) (q ∘ v) := fun i j => h (u i) (v j)

theorem separate (read : A → ℕ) (d a b : ℕ) (k : I → ℕ) (l : J → ℕ)
    (hp : ∀ i, read (p i) = a + d * k i)
    (hq : ∀ j, read (q j) = b + d * l j) (h : a % d ≠ b % d) :
    apart p q := by
  intro i j e
  have eq := congrArg (fun x => read x % d) e
  exact h (by simpa only [hp, hq, Nat.add_mul_mod_self_left] using eq)

#print axioms restrict
#print axioms separate

end Positions

namespace Boundary

variable {B X Y : Type*} [CompleteLattice B] [CompleteLattice X] [Preorder Y]
variable (f : B × X →o X) (g : B × X →o Y) (c : Y →o B)

def inside : B →o X := OrderHom.lfp.comp (OrderHom.curry f)
def publish : B →o Y := g.comp (OrderHom.id.prod (inside f))
def whole : B × X →o B × X := (c.comp g).prod f

theorem eliminate :
    (whole f g c).lfp =
      let b := (c.comp (publish f g)).lfp
      (b, inside f b) := by
  let r := c.comp (publish f g)
  have fixed (b : B) : f (b, inside f b) = inside f b :=
    (OrderHom.curry f b).map_lfp
  apply le_antisymm
  · exact (whole f g c).lfp_le (show c (g (r.lfp, inside f r.lfp)) ≤ r.lfp ∧
        f (r.lfp, inside f r.lfp) ≤ inside f r.lfp from
      ⟨r.map_lfp.le, (fixed _).le⟩)
  · apply (whole f g c).le_lfp
    rintro ⟨b, x⟩ (h : c (g (b,x)) ≤ b ∧ f (b,x) ≤ x)
    have hx : inside f b ≤ x := (OrderHom.curry f b).lfp_le h.2
    have hb : r.lfp ≤ b :=
      r.lfp_le ((c.monotone (g.monotone (show (b, inside f b) ≤ (b,x) from
        ⟨le_rfl, hx⟩))).trans h.1)
    exact ⟨hb, ((inside f).monotone hb).trans hx⟩

theorem monotone_reuse {u v : B →o Y} (h : u ≤ v) :
    (c.comp u).lfp ≤ (c.comp v).lfp :=
  OrderHom.lfp.monotone (fun b => c.monotone (h b))

def observed (u : B →o Y) := u (c.comp u).lfp

theorem test_contexts (u v : B →o Y) :
    u ≤ v ↔ ∀ k : Y →o B, observed k u ≤ observed k v := by
  constructor
  · intro h k
    exact (u.monotone (monotone_reuse k h)).trans (h _)
  · intro h b
    let k := OrderHom.const Y b
    have pin (w : B →o Y) : (k.comp w).lfp = b := (k.comp w).map_lfp.symm
    have test := h k
    unfold observed at test
    rwa [pin, pin] at test

#print axioms eliminate
#print axioms test_contexts

end Boundary
```

</details>

[subset]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/SubsetOpInterface.td
[defaults]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/SubsetOpInterface.cpp
[bounds]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/ValueBoundsOpInterface.cpp
