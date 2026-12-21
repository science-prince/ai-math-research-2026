# OEIS A288760: unconditional lower bound of 163414024

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#266](https://github.com/science-prince/ai-math-research-2026/pull/266) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Supersedes the lower bound of personal PR #264 with the unconditional SignedBox.new_lower theorem for the actual Rat duplicate-free list recursion. An additional 26,611,476 quotient witnesses in 41,850 disjoint prime-mark addresses cannot meet the 136,802,548 additive witnesses: their reduced denominator does not divide D². All generators and independent Fraction audits replayed, including all 26,611,476 quotient outputs. Strict Lean 4.33.1 elaboration and leanchecker passed for 62 modules, and the final theorem depends only on the standard three axioms. No exact cardinality, official Finset adapter verdict, or registered leaf solved.

Outer SHA-256: `95ed0492b5b7dfe87275b273df0b8d0f91f669a4669c1d588d96fde5cce2456d`. Inner SHA-256: `69eba04731e87bcc837eaceaa9b5e59b0cc154845070515e1e1000cc2c4a309d`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run the Lean `batch.sh` command documented in the inner `PROGRESS.md` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
