import Essence.Unify.Meet
import Essence.Unify.Propagate
import Essence.Unify.DiffLogic
import Essence.Unify.Canonical
import Essence.Unify.Witness

/-!
# MLIR Essence — Certified Principal-Signature Canonicalizer (`Unify.lean`)

Thin umbrella module re-exporting:
- `Essence.Unify.Meet`: boundary equivalence (`ExtEquiv`), `simplifyTC`, and certified `meetTermC`
- `Essence.Unify.Propagate`: `implicationsOfTermC`, `unpackCore`, `mergeTermSats`, `propagateDerived`
- `Essence.Unify.DiffLogic`: `IntVar` difference-logic closure, contradiction checking, exact elimination
- `Essence.Unify.Canonical`: contextual `refineCoreWithDoms`, `canonicalize`, projections, `deriveComposite`
- `Essence.Unify.Witness`: checked concrete assignments
-/
