# OEIS A288760: a kernel-checked lower bound of 136802548

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#264](https://github.com/science-prince/ai-math-research-2026/pull/264) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Unconditional theorem SignedBox.lower6 about the actual Rat duplicate-free list recursion, not an assumed computed count. 691 input rows and 28,697 different denominator rectangles certify at least 136,802,548 distinct reachable values without materializing them. 33 strict Lean 4.33.1 modules (including generated certificate tables) independently replayed with leanchecker and standard-axiom final proof; a separate Fraction audit directly regenerated rows and enumerated 594,904 values from 120 selected blocks. This does not prove the exact cardinality or a registered OMA leaf.

Outer SHA-256: `6aa807e79be5e79c38497710dea541231f4b451f98eb572cb05091b7cd8a8014`. Inner SHA-256: `278b1b631ecc6f0d55713cd7c3c8de5f4e9c16221b37ffd562309bbe50cded9c`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then use `sh batch.sh Seed Residue Blocks Rows Walk $(cat rowfiles.txt) $(cat tilefiles.txt)` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
