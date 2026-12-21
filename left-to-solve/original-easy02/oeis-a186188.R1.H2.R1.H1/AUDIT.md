# oeis-a186188.R1.H2.R1.H1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## DERIVATION.md

```
# Problem #10: `oeis-a186188.R1.H2` — Mathematical Derivation & Decomposition

## Target
`OMA.R_oeis_a186188_R1.H2`: Prove that for every `n > 3000`, `A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1`, where `A186188 n` is the least `k ≥ 1` such that `A156077^[k] n = 1` and `A156077 n` counts `1`s in the first `n` terms of the Kolakoski sequence `A000002`.

## 3-Hypothesis Reduction (`reductions/oeis-a186188.R1.H2.R1.lean`)
Because `A156077` is monotone (`m ≤ n → A156077 m ≤ A156077 n`), every iterate `A156077^[t]` is monotone. For any `n > 3000`, setting `k = Nat.log 2 n` gives `k ≥ 11` and `2^k ≤ n ≤ 2^(k+1) - 1`, compressing the unbounded open tail to dyadic endpoints:
1. **`H1` (Verified in `proofs/oeis-a186188.R1.H2.R1.H1.lean`)**:
   - `A156077 1 = 1`, `A156077` is monotone on `ℕ`, and `A156077 n < n` for all `n ≥ 2` (since `kol 2 = 2 ≠ 1`, the filter on `Icc 1 n` omits `2`).
2. **`H2` (Verified in `proofs/oeis-a186188.R1.H2.R1.H2.lean`)**:
   - Threshold characterization of `A186188 n` for all `n ≥ 1`, `k ≥ 2`:
     `A186188 n ≤ k ↔ A156077^[k] n = 1` and `k ≤ A186188 n ↔ 2 ≤ A156077^[k - 1] n`.
   - Proved from the fixed-point, monotonicity, and strict-contraction properties of `A156077` together with the `sInf` definition of `A186188`.
3. **`H3` (Open Structural Core)**:
   - Dyadic endpoint condition for all `k ≥ 11`:
     `2 ≤ A156077^[k - 1] (2 ^ k) ∧ A156077^[k + 1] (2 ^ (k + 1) - 1) = 1`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Submission Instructions for `oeis-a186188.R1.H2`

1. First submit `reductions/oeis-a186188.R1.H2.R1.lean` to `lefttosolve2/open-math-agents` (depends on merged `reductions/oeis-a186188.R1.lean`).
2. Once `oeis-a186188.R1.H2.R1` is merged, submit:
   - `proofs/oeis-a186188.R1.H2.R1.H1.lean` (proves `H1`)
   - `proofs/oeis-a186188.R1.H2.R1.H2.lean` (proves `H2`)
3. All files pass `python3 -I tools/lint.py <path> data/catalog.json` and Lean `v4.33.1` with zero `sorry`, zero warnings, and standard axioms only.

```

## VERIFICATION.log

```
Toolchain: Lean v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
1. reductions/oeis-a186188.R1.H2.R1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.R_oeis_a186188_R1_H2_R1.main: [propext, Classical.choice, Quot.sound]
2. proofs/oeis-a186188.R1.H2.R1.H1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Classical.choice, Quot.sound]
3. proofs/oeis-a186188.R1.H2.R1.H2.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Classical.choice, Quot.sound]

```
