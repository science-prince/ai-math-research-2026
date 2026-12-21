# Erdős 743 · original #62 · one third of true edges, protected residual host

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#230](https://github.com/science-prince/ai-math-research-2026/pull/230) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Auxiliary stage, not a complete H3 proof.** Model: GPT-6.3 Astra; harness: Dot native Deeper, independently replayed by root. Follow-up to personal #228.

With the same explicit hypotheses as #228, in one fixed host the construction embeds all edges of a selected q-tree subfamily, and at least one third of the edges of EACH remaining tree. The exact marked count for a remaining tree of order k is the larger of 11 floor(n/100) and ceil((k−1)/3). It retains every specified degree-two path and adds a vertex-disjoint matching of genuine degree-two edges off those paths; every original tree has one injective vertex map. No undirected host edge repeats, and no private auxiliary spoke is counted. After deleting all marked and auxiliary edges, the remaining minimum degree is at least 50s and the oriented edge count at least 2790ns, with s defined in the packet. The q trees are chosen by the construction. Unmarked edges, including attachment to the remaining skeleton, are not claimed; there is no official verifier verdict.

Root independently unpacked the immutable worker ZIP, verified the manifest, clean-compiled all 52 Lean 4.33.1 Init modules, ran the kernel checker, and checked 38 standard-axiom reports. The exact theorem is Port62.thirdPacking. Unpack both ZIP layers, then verify SHA256SUMS and run bash replay.sh. See the inner README for the exact finite graph hypotheses and witness details.
- Outer SHA-256: `c1cda20d8485550bd63da995a694351393a59ff2e9238d945ef2cbf356bd1567`.
- Inner SHA-256: `311815e5cffeb26ddbccdc804804016b047831299699c485e0f1b402b2f918bf`.
