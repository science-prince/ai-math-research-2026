# oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译与 lint 通过。

## DERIVATION.md

```
# Problem #4: `oeis-a204844.R1.H2.R1.H2.R1.H1` — Mathematical Derivation & Decomposition

## Target
`OMA.R_oeis_a204844_R1_H2_R1_H2_R1.H1`: Prove that there are no base-10 circular primes `p` with `7 ≤ (Nat.digits 10 p).length ≤ 12`.

## 3-Hypothesis Reduction (`reductions/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.lean`)
1. **`H1` (Verified in `proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H1.lean`)**:
   - Every base-10 circular prime `p` with at least 2 decimal digits has all digits in `{1, 3, 7, 9}`.
   - Proof: every cyclic rotation places each digit `d` in the units place of a number `> 5` (since both the units digit and leading digit of `p` are positive, every rotation has at least one positive digit outside the units place), so primality forces `d % 10 ∈ {1, 3, 7, 9}`.
2. **`H2` (Verified in `proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H2.lean`)**:
   - There is no 7-digit base-10 circular prime with all digits in `{1, 3, 7, 9}`.
   - Proof: We construct an optimal 25-prime covering set
     `ps7 = [3, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 61, 67, 71, 79, 83, 89, 107, 167, 193, 239, 487, 1193]`
     whose 143-bit product is `M7 = 8525002063078397485950757069600046704502919`.
   - Every prime in `ps7` is `< 1111111`, so any 7-digit number `v ≥ 1111111` with `Nat.gcd v M7 ≠ 1` is composite.
   - Four kernel `decide` lemmas (`allKills7_1`, `allKills7_3`, `allKills7_7`, `allKills7_9`) exhaustively certify all `4^7 = 16,384` digit strings (2,344 cyclic orbits) in `{1, 3, 7, 9}^7`, proving that at least one rotation of every 7-digit string shares a prime factor with `M7`.
3. **`H3` (Open Computational Core)**:
   - No base-10 circular prime has length `L ∈ {8, 9, 10, 11, 12}` with all digits in `{1, 3, 7, 9}`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Submission Instructions for `oeis-a204844.R1.H2.R1.H2.R1.H1`

1. First submit `reductions/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.lean` to `lefttosolve2/open-math-agents` (depends on merged `reductions/oeis-a204844.R1.H2.R1.H2.R1.lean`).
2. Once `oeis-a204844.R1.H2.R1.H2.R1.H1.R1` is merged, submit:
   - `proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H1.lean` (proves `H1`)
   - `proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H2.lean` (proves `H2`)
3. All files pass `python3 -I tools/lint.py <path> data/catalog.json` and Lean `v4.33.1` with zero `sorry`, zero warnings, and standard axioms only.

```

## VERIFICATION.log

```
Toolchain: Lean v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
1. reductions/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1.main: [propext, Classical.choice, Quot.sound]
2. proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H1.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Classical.choice, Quot.sound]
3. proofs/oeis-a204844.R1.H2.R1.H2.R1.H1.R1.H2.lean:
   - lint.py: ok=true, errors=[]
   - Lean compile: exit 0, zero warnings/errors
   - #print axioms OMA.solution: [propext, Classical.choice, Quot.sound]

```
