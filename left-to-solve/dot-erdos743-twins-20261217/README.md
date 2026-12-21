# Erdős 743 · original #62 · fixed-exterior two-ended switches

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#235](https://github.com/science-prince/ai-math-research-2026/pull/235) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Auxiliary research result; not a complete H3 solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper plus independent root replay. This is a follow-up to #233 with the same host and guest input assumptions. The selected q complete trees, compliant path data and extra matching are handled as stated in the inner README.

For each remaining guest, the construction chooses r = floor(n / (1,000,000(d+1))) distinct original degree-two 12-vertex paths (at least 300 for the stated n). Both real outer edges of every selected path are simultaneously present in a single injective placement per guest, and remain present for every combination of the independent two-way routing switches. Switching changes the ten internal labels and may change the even-neighbor terminal labels of that path. All external labels remain fixed across states, not necessarily unchanged from before installation or prescribed by the caller. Each remaining row realizes max(11 floor(n/100), ceil((k−1)/3)) + 2r marked genuine edges without reusing any undirected host edge. The protected graph common to all switch states retains minimum degree 50s and oriented edge count at least 2790ns. Neither arbitrary shared endpoints nor completion of the remaining forest is claimed.

Port62.twinPacking, Twinned.installed, TwinOutput.ends and Twinned.exactChange are checked by 111 strict Lean 4.33.1 Init module builds, kernel replay and 67 named standard-or-fewer axiom audits done freshly by root. The 80 predecessor module files are byte-identical. No official verifier verdict.

Unpack both ZIP layers, verify SHA256SUMS, and run bash replay.sh in Twins62-v1.
- Outer SHA-256: `66c8bb14aa73e045c9f686bdf487a5ac9e95d50bee9990c05f13a401e79c9e0c`
- Inner SHA-256: `49513328346616b391b67e86a0724741d3c54750b832fd08c0c3a5b8c5b93f1a`
