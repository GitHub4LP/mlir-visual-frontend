module

public import Essence.Unify.Meet
public import Essence.Unify.Propagate
public import Essence.Unify.DiffLogic
public import Essence.Unify.Canonical
public import Essence.Unify.Witness

/-!
# MLIR Essence — Certified Principal-Signature Canonicalizer (`Unify.lean`)

Thin umbrella module re-exporting:
- `Essence.Unify.Meet`: boundary equivalence (`ExtEquiv`), `simplifyTC`, and certified `meetTermC`
- `Essence.Unify.Propagate`: `implicationsOfTermC`, `unpackCore`, `mergeTermSats`, `propagateDerived`
- `Essence.Unify.DiffLogic`: `IntVar` difference-logic closure, contradiction checking, exact elimination
- `Essence.Unify.Canonical`: contextual `refineCoreWithDoms`, `canonicalize`, projections, `deriveComposite`
- `Essence.Unify.Witness`: checked concrete assignments
-/
