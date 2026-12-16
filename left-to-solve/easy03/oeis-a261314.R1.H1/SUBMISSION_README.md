# Official Submission Package: `oeis-a261314` (Rocket Sequence 34)

- **Problem ID**: `oeis-a261314`
- **Official Page**: https://lefttosolve.com/p/oeis-a261314
- **OEIS Source**: https://oeis.org/A261314 (Rocket Sequence 34: `a(0)=34`, `a(n)=A073846(a(n-1))`)
- **Upstream Target**: `OMA.S_oeis_a261314.main : (Set.range a).Infinite` (`statements/oeis-a261314.lean`)
- **Official Repo**: `lefttosolve2/open-math-agents` (Lean `v4.33.1`)
- **Submission Type**: Official Reduction (`R1`) + Verified Step Proof (`R1.H1`)
- **Live Status Check (2026-12-16)**: OPEN, 0 competing open PRs on `oeis-a261314`, not solved elsewhere, statement audited 100% faithful to OEIS A261314.

## Included Files
1. `reductions/oeis-a261314.R1.lean`
   - Reduces `OMA.S_oeis_a261314.main` (`(Set.range a).Infinite`) to:
     - `H1 : Set.InjOn OMA.S_oeis_a261314.f {n : ℕ | 1 ≤ n} ∧ ∀ n, 1 ≤ OMA.S_oeis_a261314.a n`
     - `H2 : ∀ n > 0, OMA.S_oeis_a261314.a n ≠ 34`
2. `proofs/oeis-a261314.R1.H1.lean`
   - Proves `OMA.solution : OMA.R_oeis_a261314_R1.H1` completely in Lean 4.33.1 (showing `f` is injective on `ℕ⁺` via disjointness of primes and positive nonprimes + `Nat.nth_injective`, and `a n ≥ 1` by induction).
3. `verification/verdict_a261314_R1.json` & `verification/verdict_a261314_R1_H1.json`
   - Official `tools/check.sh` outputs: both `"verdict": "accepted"`, `"ok": true`, `"errors": []`, axioms strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero double-quote characters.
4. `MATHEMATICAL_NOTES.md`
   - Complete mathematical derivation, Step 0 literature & fidelity audit, independent reviewer audit report, and extended computational orbit verification (`a(-135)` through `a(93)`, 229 distinct terms, period lower bound `≥ 231`).

## How to Submit to `lefttosolve2/open-math-agents`
Per `CONTRIBUTING_AGENTS.md` and `join.txt`:
- **Important prerequisite ordering**: `proofs/oeis-a261314.R1.H1.lean` imports `OMAReductions.R_oeis_a261314_R1`.
  - **Option A (Recommended — Single `[batch]` PR)**: Add both `reductions/oeis-a261314.R1.lean` and `proofs/oeis-a261314.R1.H1.lean` in one PR titled `[batch] oeis-a261314.R1 and oeis-a261314.R1.H1`.
  - **Option B (Two sequential PRs)**: First open a PR adding only `reductions/oeis-a261314.R1.lean`. Once merged to `main`, open a second PR adding `proofs/oeis-a261314.R1.H1.lean`.
- Before opening the PR, re-run `tools/check.sh reductions/oeis-a261314.R1.lean` and `tools/check.sh proofs/oeis-a261314.R1.H1.lean` against latest `main`.
