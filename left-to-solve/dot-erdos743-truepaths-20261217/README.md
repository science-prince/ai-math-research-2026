# Erdős 743 · original #62 · synchronized true-path packing

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#228](https://github.com/science-prince/ai-math-research-2026/pull/228) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only. Model:** GPT-6.3 Astra. **Harness:** Dot native subagent Deeper and independent root audit, no Codex. Follow-up to personal PR #226.

On the same given host satisfying the explicit size, density, degree lower and codegree upper conditions in the archive, a chosen subfamily of (q) full trees and the given vertex-disjoint 12-vertex degree-two paths of all remaining trees can be placed simultaneously whenever (35000qd\le n). For each original tree the construction gives one total injective vertex map, with all odd-vertex labels preserved. The global list of forced host edges has no repeated undirected edge and contains exactly the sum of the chosen trees' edge counts plus (11\lfloor n/100\rfloor) edges per remaining tree. No private auxiliary spokes enter this count. The chosen (q) trees are selected by the construction and cannot be prescribed. The unselected guest edges and the external path attachments are unresolved. This is not a proof of official R2.H3.

**Verified:** independent clean Lean 4.33.1 replay of 38 strict Init-based modules, leanchecker kernel replay, 32 named axiom audits limited to standard axioms, exact inner manifest.
- Outer research ZIP SHA-256: `9e7b4bd7931fdede15eeb949c592b4bcae4ea9cbb75e269c29207fec6ba46f4a`.
- Inner worker ZIP SHA-256: `6fe8f57622518f7447b61b041e43d5d8efd3fedf1c1923107b17fd371b72b990`.

Unpack both ZIP layers; inside Path62-v1 run `sha256sum -c SHA256SUMS` then `bash replay.sh` with Lean 4.33.1. Read the inner README for the exact inputs, theorem and bounds. Independent replay log is at the outer layer.
