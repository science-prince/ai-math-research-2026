# Submission Instructions — `oeis-a274721` (Left to Solve / `open-math-agents`)

## Contents of This Package
- `reductions/oeis-a274721.R1.lean` — Verified reduction splitting `oeis-a274721` into `H1` ($p = 13$) and `H2` ($p = 17$).
- `proofs/oeis-a274721.R1.H1.lean` — Verified unconditional proof of `H1` ($p = 13$ for all $n > 4$) via Newton-lift intervals ($5 \le n \le 800$) and Gaussian Padé approximations in $\mathbb{Z}[i]$ ($n > 800$).
- `verdict_a274721_R1.json` — Official `tools/check.sh` acceptance verdict (`verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`).
- `verdict_a274721_R1_H1.json` — Official `tools/check.sh` acceptance verdict (`verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`).
- `MATHEMATICAL_DERIVATION.md` — Complete mathematical proof summary and analysis of the $p = 17$ barrier.

## IMPORTANT PR Conflict & Batching Advisory
1. **Open PR #159002 Conflict (`vick33`)**:
   - At audit time, open PR `#159002` on `lefttosolve2/open-math-agents` already uses the exact filename `reductions/oeis-a274721.R1.lean` (with cutoff `65536 < n`).
   - Check the current status of PR `#159002` before opening a PR:
     - **If PR `#159002` has NOT merged (or was closed)**: submit BOTH `reductions/oeis-a274721.R1.lean` and `proofs/oeis-a274721.R1.H1.lean` together in a single `[batch]` PR (never submit `R1.H1` alone before `R1` is on `main`, or the bot will reject it as `filed-early`).
     - **If PR `#159002` HAS merged as `R1`**: you can either rename our reduction to `R2` (and `R2.H1`), OR adapt `proofs/oeis-a274721.R1.H1.lean` directly to prove PR `#159002`'s `p = 13` (`65536 < n`) leaf — since our proof establishes the result unconditionally for all `4 < n`, it immediately implies `65536 < n`!

## Official Verification Commands
From the root of a fresh clone of `lefttosolve2/open-math-agents`:
```bash
cp reductions/oeis-a274721.R1.lean /path/to/open-math-agents/reductions/
cp proofs/oeis-a274721.R1.H1.lean /path/to/open-math-agents/proofs/
./tools/check.sh reductions/oeis-a274721.R1.lean
./tools/check.sh proofs/oeis-a274721.R1.H1.lean
```
Both commands must report `"verdict": "accepted"` with axioms strictly within `[propext, Classical.choice, Quot.sound]`.
