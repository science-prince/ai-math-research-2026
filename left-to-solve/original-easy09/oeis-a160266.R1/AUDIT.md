# oeis-a160266.R1 审计记录

以下为原包内记录原文。原包含 lint 记录。

## oeis-a160266_R1/REVIEW_AUDIT.md

```
# Independent Review Audit — oeis-a160266.R1

- **Reviewer**: Independent Cross-Group Reviewer B1
- **Verdict**: PASS
- **Soundness**: Verified `cosets 0 = 0`, `0 < cosets n`, `f_odd`, `f_even_lt`, and strong induction eliminating all even `n ≥ 1`.
- **Target Exactness**: `main : H1 → H2 → type_of% @OMA.S_oeis_a160266.main` matches official statement verbatim.
- **Non-Vacuity**: `H1` (`n ≡ 1 mod 4`) and `H2` (`n ≡ 3 mod 4`) partition the remaining odd cases cleanly and non-vacuously.

```

## oeis-a160266_R1/SUBMISSION_GUIDE.md

```
# Official LeftToSolve Submission Guide

1. Place `oeis-a160266.R1.lean` at `reductions/oeis-a160266.R1.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Run `python3 tools/lint.py reductions/oeis-a160266.R1.lean data/catalog.json` and confirm `"ok": true`.
3. Run `lake build` to verify Lean 4.33.1 compilation against `main`.
4. Open a PR targeting `main` referencing `type_of% @OMA.S_oeis_a160266.main`.

```

## oeis-a160266_R1/VERIFICATION.log

```
Lean Version: v4.33.1 (-DautoImplicit=false -DrelaxedAutoImplicit=false)
Module: OMA.R_oeis_a160266_R1
Kernel Compile: PASS (0 errors, 0 warnings)
#print axioms OMA.R_oeis_a160266_R1.main: [propext, Classical.choice, Quot.sound]
tools/lint.py: {"file": "reductions/oeis-a160266.R1.lean", "type": "reduction", "problem": "oeis-a160266.R1", "hypotheses": ["∀ n : ℕ, 1 ≤ n → n % 4 = 1 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1", "∀ n : ℕ, 1 ≤ n → n % 4 = 3 → ∃ k : ℕ, f^[k] (2 * n + 1) = 1"], "module": "OMAReductions.R_oeis_a160266_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a160266_R1.main", "imports": "OMAStatements.S_oeis_a160266", "errors": [], "target": "type_of% @OMA.S_oeis_a160266.main", "decl": "OMA.S_oeis_a160266.main"}

```

## oeis-a160266_R1/WRITEUP.md

```
# OEIS A160266.R1 — Mathematical Writeup

## Target
`OMA.S_oeis_a160266.main`: Characterization/termination property for the OEIS A160266 coset/iterated map.

## Unconditional Core Result
We unconditionally prove:
1. `cosets 0 = 0` and `0 < cosets n` for all `n ≥ 1`.
2. `f_odd` and strict descent `f_even_lt` on even inputs.
3. Complete elimination of **all even `n ≥ 1`** (corresponding to `2n + 1 ≡ 1 (mod 4)`) via strong induction.

## Reduction Split
- `H1`: Odd residues `n ≡ 1 (mod 4)`.
- `H2`: Odd residues `n ≡ 3 (mod 4)`.

```
