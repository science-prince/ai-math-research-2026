# Problem 4: `OeisA135508.conjecture.R3.H2` — Kernel-Verified FALSE (`m = 9`), Blocked by Upstream Policy

## Status
- **Mathematical Result**: `¬ OMA.R_OeisA135508_conjecture_R3.H2` is **TRUE** (kernel-verified in Lean 4.33.1 with `verify_p4_false.lean`, `EXIT=0`, `[propext, Classical.choice, Quot.sound]`).
- **Explicit Counterexample**: `m = 9`.
- **Submission Blocker**: `tools/step-disproofs-enabled` returns HTTP 404 on `main`, so `tools/lint.py` rejects step disproof submissions (`disproofs/` for intermediate reduction steps) until upstream enables step disproofs.
