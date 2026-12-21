# MSE 158293: fixed-seed Hankel rank and rational prediction

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#257](https://github.com/science-prince/ai-math-research-2026/pull/257) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Independent supplement to PR #242. For the actual fixed seed, no-small-kernel and determining-row count are verified in strict Lean 4.33.1: 12 modules (4 reused), leanchecker, 86 named axiom audits, and byte-identical independent replay. Paper bridges establish near-full shifted rational Hankel rank and formal Laurent irrationality exponent at most 1+1/log₂(3/2). Neither odd-term density 2/3 nor official H2 is solved.

Outer SHA-256: `b526ea0788bb5b0f22da19a7385f64298071fa0a96acf913e58714cc776846e0`. Inner SHA-256: `732752b3e0413db1307c78440a8d02c46535159865ae6cea5f2e026aa007d3c4`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
