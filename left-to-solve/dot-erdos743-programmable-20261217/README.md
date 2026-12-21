# Erdős 743 · original #62 · programmable host-edge occupancy

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#237](https://github.com/science-prince/ai-math-research-2026/pull/237) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Auxiliary research result only.** Model: GPT-6.3 Astra; harness: Dot native Deeper and independent root replay. Follow-up to personal #235. The exact theorem is Port62.programmablePacking; see the inner README for hypotheses and quantifiers.

After the chosen full-tree embeddings and odd-port auxiliary stars are set aside, any supplied non-repeated list of physical host edges in the available graph, with maximum degree at most s and length at most 320sr, can be assigned automatically to the remaining guest trees. Here s and r are as defined in the reproducible packet. The guest-path and matching input may follow this assignment. For any mask, a selected edge is realized at positions 5 and 6 along its original designated path, and an unselected edge is absent from the global certified edge list, regardless of orientation. In the assigned row the unselected edge's two labels are both avoided. Each requested edge has its own switch; other unrequested cable edges may change. Both true external joins remain fixed across switches and the common unused host is preserved. This is a statement about certified edges, not all guest adjacencies, not a decomposition of the remainder, and not a choice of targets after the path bank is frozen. The remaining unmarked tree edges are open.

Independently verified 139 strict Lean 4.33.1 Init modules, leanchecker and 53 named standard-or-fewer axiom audits. The preceding 111 modules are unchanged byte-for-byte. This is not an official OMA verifier verdict.

Unpack both ZIP layers, verify SHA256SUMS, and run bash replay.sh in Programmable62-v1.
- Outer SHA-256: `14a05214f6367c1028150e59b02981b4031d27c81b52491cd6cc6df8e61b583c`
- Inner SHA-256: `079ff2e4dfb9fdf2755b5f8e4198bfcb699c7c41a26cc6591a31e8edc7ac9172`
