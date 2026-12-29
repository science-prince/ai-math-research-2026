# Mathematical Derivation: `oeis-a245688.R3.H2` (Mixed Parity Exclusion)

- **Problem**: OEIS A245688 (`https://lefttosolve.com/p/oeis-a245688`)
- **Target Subgoal**: `OMA.R_oeis_a245688_R3.H2` (from `reductions/oeis-a245688.R3.lean`)
- **Attribution**: Adapted from `@cngilliland`'s standalone proof `writeups/2026-12-17-A245688/MixedParity.lean` (building on `broniu155`'s reduction PR #215660).

## Statement Proved
For all $n, j, k \in \mathbb{N}$ with $n > 0$, $5 < F_j < F_k$, $n^2 + 1 = 5 F_j F_k$, $(k - j) \bmod 2 = 1$, $n \neq 99$, $n \neq 15075$, there exists $m$ such that $n = L_{2m}$.

In fact, the proof establishes the stronger unconditional impossibility (`A245688.mixed_parity`): if $1 < F_j$, $1 < F_k$, $(k - j) \bmod 2 = 1$, and $n^2 + 1 = 5 F_j F_k$, then `False` (the only odd-even solution has even index $k = 2$, i.e. $F_k = 1$).

## Proof Architecture
1. **Quadratic Character Sieve**: Defines a fuel-bounded Euclidean Jacobi symbol evaluator `js` proved sound against Mathlib's `jacobiSym`.
2. **Base Congruence Filtering**: Using $n^2 \equiv -1 \pmod{5 F_j F_k}$ and periodic Jacobi symbol tables modulo small moduli (up to $1680$), eliminates all residue classes of $(j, k)$ except those lying around reflected centers $(J, k)$ with $J = \pm j$.
3. **Lucas/Fibonacci Twin Identities & 2-adic Descent**: Uses integer-indexed Fibonacci identities (`Int.fib`) for $J \pm k$ and applies a 2-adic descent on $W(t) = 4 \cdot 2^t$ showing that any nontrivial solution forces an infinite descent modulo $4 \cdot 105 \cdot 2^t$, yielding a contradiction (`A245688.odd_even`, `A245688.mixed_parity`).
4. **Target Instantiation**: `OMA.solution` instantiates `A245688.proposed_H2` with `OMA.S_oeis_a245688.lucas`, matching `OMA.R_oeis_a245688_R3.H2` definitionally.
