# MO 118128: Lambert matrix denominators and a carry walk

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#258](https://github.com/science-prince/ai-math-research-2026/pull/258) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

For Lambert two-column prefix matrices, the paper establishes sharp all-index p-adic denominator growth and a joint carry-driven limit with correlation −√3/2. The deterministic arithmetic core independently passed strict Lean 4.33.1 (8 Init modules, 57 named axiom audits), leanchecker and exact integer controls (including 10,560 matrix valuations). The infinite valuation and probability results are paper-level; no general affine regular continued fraction classification or H3 proof.

Outer SHA-256: `511396a0c04a09bb3eea734b342d259d9a705a05ebf6d6f6e4542c7ba392e3e0`. Inner SHA-256: `5479eaf1a75fa2e5a34eb72548ed9e173b123c3772ee5ad4d46abac208c30f0d`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
