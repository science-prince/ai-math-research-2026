# Verification record

Selection #58, MO125374: nondegenerate flat stationary branches and sharp clamped reconstruction error. This is a personal stage with a paper proof; it is not an official validation of the original problem. The registry's scalar Hermite proof was already accepted separately.

## Lean

`Core.lean` was fed directly to the shared Lean **4.33.1** binary with:

```sh
lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
```

Actual exit status 0. `LEAN.log` has 15 literal axiom reports; each lists only `propext`, `Classical.choice`, and `Quot.sound`. The finite kernel algebra calls are `decide +kernel`, not `native_decide`. No placeholders or custom axioms. These Lean statements verify the scheme's algebraic identities, not its functional-analytic arguments: the Volterra regularity, operator convergence, implicit-function argument, compactness and spline limit remain paper proof.

## Independent exact arithmetic

`python3 -I -B - < replay.py` was run independently, actual exit status 0. Standard-library rational/integer arithmetic only. `REPLAY.log` lists 5,445 piecewise midpoint integrations; 315 triangular adjoint checks; 4,815 polynomial quadrature/velocity/energy checks; 120 independent comparisons of clamped nodal stationary solves and constrained Galerkin KKT solves, with 840 free stationarity rows; 229 exact boundary Green-column checks; 270 exact clamped energy fixtures; and one explicit continuum negative direction plus eight exact discrete directions. The numerical isolation of the quadratic root uses a 70-place rational bracket, not floating approximations. These data are checks, not a substitute for the paper proof.

Both verification components above actually ran using stdin; the packaging script combines the same components and checks the frozen hashes.
