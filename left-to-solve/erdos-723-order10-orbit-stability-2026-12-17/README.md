# Erdos 723: order-10 matching orbit stability and exact extension checks

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#260](https://github.com/science-prince/ai-math-research-2026/pull/260) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

For K12 perfect matching packings with at least four whole orbits of a fixed 11-cycle, independent enumeration gives a sharp maximum of 66 and exactly 7,940 labeled extremizers. Each has a unique nearest invariant packing, at most seven replacements away. Two exact-cover searches independently exhaust 1,023 eight-translate seeds without a full extension. Two Boolean switch templates regenerate the 20 nontrivial components. Seven Lean Init support modules and 34 named axiom audits passed; exhaustive enumerations are not kernel-derived, and no unrestricted OMA proof is claimed. For full reproduction run bash switches.sh and bash full.sh in addition to bash replay.sh.

Outer SHA-256: `5f6f9b03991793de5660e16d6e109b816cea2c7243747967036aec70d018a813`. Inner SHA-256: `802548277182129ae26ede30c0bbc8c8e5d49201744caaa89c2d812654b174f6`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
