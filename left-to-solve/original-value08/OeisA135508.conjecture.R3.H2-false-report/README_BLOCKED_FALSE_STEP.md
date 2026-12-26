# Problem 4: `OeisA135508.conjecture.R3.H2` — Kernel-Verified FALSE (`m = 9`), Blocked by Upstream Policy

## Status
- **Mathematical Result**: `¬ OMA.R_OeisA135508_conjecture_R3.H2` is **TRUE** (kernel-verified in Lean 4.33.1 with `verify_p4_false.lean`, `EXIT=0`, `[propext, Classical.choice, Quot.sound]`).
- **Explicit Counterexample**: `m = 9`.
- **Submission Blocker**: `tools/step-disproofs-enabled` returns HTTP 404 on `main`, so `tools/lint.py` rejects step disproof submissions (`disproofs/` for intermediate reduction steps) until upstream enables step disproofs.


**独立归档入口：** [OeisA135508.conjecture.R3.H2-false-report](https://github.com/science-prince/ai-math-research-2026/tree/main/left-to-solve/OeisA135508.conjecture.R3.H2-false-report) · Gemini4neon+Gemini · 上游 step-disproof 未启用（实查 404），不可投稿。原批次快照只作历史备份，不另计成果。
