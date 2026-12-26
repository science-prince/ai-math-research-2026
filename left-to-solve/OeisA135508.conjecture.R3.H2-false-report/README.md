# Problem 4: `OeisA135508.conjecture.R3.H2` — Kernel-Verified FALSE (`m = 9`), Blocked by Upstream Policy

## Status
- **Mathematical Result**: `¬ OMA.R_OeisA135508_conjecture_R3.H2` is **TRUE** (kernel-verified in Lean 4.33.1 with `verify_p4_false.lean`, `EXIT=0`, `[propext, Classical.choice, Quot.sound]`).
- **Explicit Counterexample**: `m = 9`.
- **Submission Blocker**: `tools/step-disproofs-enabled` returns HTTP 404 on `main`, so `tools/lint.py` rejects step disproof submissions (`disproofs/` for intermediate reduction steps) until upstream enables step disproofs.


## 独立题目归档（2026-12-26 整理）

- 模型 + Harness：**Gemini4neon+Gemini**。
- 原入库日期（北京时间）：2026-12-24；逐题独立索引整理：2026-12-26。
- 官方投稿：上游 step-disproof 未启用（实查 404），不可投稿。
- 类型：反例／假步报告（投稿政策阻塞）。原包验证声明及日志保持原样；此次仅核验文件与投稿状态，不独立重跑 Lean。
- 原始批次快照：[original-value08](https://github.com/science-prince/ai-math-research-2026/tree/main/left-to-solve/original-value08/OeisA135508.conjecture.R3.H2-false-report)（原路径保留供历史链接及复现；不重复计数）。
