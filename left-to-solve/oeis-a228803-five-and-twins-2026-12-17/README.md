# OEIS A228803: five-denominator runs and many adjacent pairs

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#269](https://github.com/science-prince/ai-math-research-2026/pull/269) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

For every integer X≥24, (X,3X] contains five consecutive denominators of {1,2}-continued fractions. A separate finite power inequality yields order X^(443/834−epsilon) adjacent legal pairs on proportionate ranges. Both integer statements independently replayed under strict Lean across six Init modules and 55 named axiom audits; 129 exact five-runs and 68,761 labels independently checked. The real-asymptotic conversion and fixed-residue extension are paper-only; eventual completeness and older R1 hypotheses are not proved.

Outer SHA-256: `d4bb06e2caac944d245b34255e785938b6c6ad8cc03e77903386b3678f58726d`. Inner SHA-256: `0e9e0ba631c30c756a6091f084f30e483a4167d3ac5dee1e8b69451fb043e83f`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
