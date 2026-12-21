# oeis-a363198.R1.H1.R1.H2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## DERIVATION.md

```
# Problem #9: `oeis-a363198.R1.H1` — Mathematical Derivation & Decomposition

## Target
`OMA.R_oeis_a363198_R1.H1`: Prove that for every sequence `f : ℕ → ℕ` satisfying `IsA363198 f` (the greedy sequence starting `1, 1, 2` where `f n` is the least positive integer not yet appearing such that `2 ∣ f (n - 1) + f (n - 2) + f (n - 3)` whenever `f n` is even, or generally minimizing with the parity/sum constraint), there are infinitely many indices `n ≥ 4` such that `2 ∣ f (n - 1) + f (n - 2) + f (n - 3)`.

## 3-Hypothesis Reduction (`reductions/oeis-a363198.R1.H1.R1.lean`)
Assume for contradiction that for some `N ≥ 4`, every `n ≥ N` satisfies `¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3)`:
1. **`H1` (Verified in `proofs/oeis-a363198.R1.H1.R1.H1.lean`)**:
   - Comparing consecutive odd 3-term sums at `n` and `n + 1` forces `f n % 2 = f (n - 3) % 2` for all `n ≥ N` (strict period-3 parity).
   - Since the initial window `f (N - 3), f (N - 2), f (N - 1)` has odd sum, either all terms from `N - 3` onward are odd (`∀ n ≥ N - 3, f n % 2 = 1`), or there is a unique residue `r < 3` such that `f n % 2 = 1` iff `n % 3 = r` (two evens and one odd in every 3-term block).
2. **`H2` (Verified in `proofs/oeis-a363198.R1.H1.R1.H2.lean`)**:
   - Whenever `n ≥ 4`, `¬ 2 ∣ f (n - 1) + f (n - 2) + f (n - 3)`, and `2 ∣ f n`, the greedy minimality of `f n` forces `f n / 2` to have already appeared at some earlier index `1 ≤ j < n` (halving predecessor lemma).
3. **`H3` (Open Structural Core)**:
   - Derive a contradiction from the period-3 parity dichotomy (all-odd or 1-odd-2-even tail) combined with the halving-predecessor constraint on all even terms `n ≥ N`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Submission Instructions for `oeis-a363198.R1.H1`

1. First submit `reductions/oeis-a363198.R1.H1.R1.lean` to `lefttosolve2/open-math-agents` (depends on merged `reductions/oeis-a363198.R1.lean`).
2. Once `oeis-a363198.R1.H1.R1` is merged, submit:
   - `proofs/oeis-a363198.R1.H1.R1.H1.lean` (proves `H1`)
   - `proofs/oeis-a363198.R1.H1.R1.H2.lean` (proves `H2`)
3. All files pass `python3 -I tools/lint.py <path> data/catalog.json` and Lean `v4.33.1` with zero `sorry`, zero warnings, and standard axioms only.

```

## VERIFICATION.log

```
Toolchain: Lean v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
1. reductions/oeis-a363198.R1.H1.R1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.R_oeis_a363198_R1_H1_R1.main: [propext, Classical.choice, Quot.sound]
2. proofs/oeis-a363198.R1.H1.R1.H1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Quot.sound]
3. proofs/oeis-a363198.R1.H1.R1.H2.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Classical.choice, Quot.sound]

```
