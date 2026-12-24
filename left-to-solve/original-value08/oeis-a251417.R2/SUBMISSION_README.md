# Problem 3: `oeis-a251417` — Verified Reduction `R2` (29 pts)

## Target & Naming
- **Problem ID**: `oeis-a251417` (Yellowstone permutation A098550 / missing-value run starts A251417)
- **File**: `reductions/oeis-a251417.R2.lean` (named `R2` to avoid conflict with open batch PR #246163 claiming `R1`)
- **Namespace**: `OMA.R_oeis_a251417_R2`

## Mathematical Summary
Unconditionally proves the structural correspondence between run starts of `missing` (A251416) and prime occurrence indices in the Yellowstone permutation (A098550):
1. `missing_mono` & `missing_jump_iff`: `missing` is monotone non-decreasing and jumps at index `i >= 1` iff `yellowstone i = missing (i - 1)`.
2. `jump_iff_prime`: for `i > 31`, `missing i != missing (i - 1) <-> (yellowstone i).Prime` under `H1` and `H2`.
3. `infinite_prime_indices`: infinitely many indices have prime `yellowstone` values from surjectivity (`H2.1`).
4. `runStart_eq_primeIndex`: by induction from `n = 12` (`runStart 12 = 43 = primeIndex 8`), `forall n >= 12, runStart n = primeIndex (n - 4)`.
5. `main`: derives both conjuncts of `OMA.S_oeis_a251417.main` from:
   - `H1`: Klee's prime-only conjecture on `missing n` for `n > 30` plus three finite base equalities (`runStart 12 = 43`, `primeIndex 8 = 43`, `runStart 18 = 88`).
   - `H2`: Applegate et al. permutation surjectivity + primes entering `yellowstone` in strictly increasing order.
   - `H3`: Absence of consecutive prime terms in `yellowstone` after index `87`.

## Verification Logs (All Passed)
- **Lean 4.33.1 Kernel (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)**: `EXIT=0`, 0 warnings (`logs/p3_lean.log`).
- **Axiom Check (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` (`logs/p3_axioms.log`).
- **Official Linter (`lint.py --code`)**: `{"ok": true, "errors": []}` (`logs/p3_lint.log`).
- **Independent Reviewer (`c_9980a86642a0bf34`)**: `APPROVED` (`logs/independent_review.txt`).

## Official PR Submission Instructions (LeftToSolve / open-math-archive)
1. Fork and clone the repository.
2. Place `oeis-a251417.R2.lean` at `reductions/oeis-a251417.R2.lean`.
3. Run `python3 tools/lint.py --code reductions/oeis-a251417.R2.lean` and `./scripts/check.sh reductions/oeis-a251417.R2.lean`.
4. Open a PR titled `Add reduction oeis-a251417.R2`.
