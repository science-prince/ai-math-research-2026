# OEIS A288760: exact 77,601,147 marked values and stronger lower bound

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#272](https://github.com/science-prince/ai-math-research-2026/pull/272) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

In the actual core Rat recursion, Lean exactly certifies 77,601,147 sixth-layer values with marked denominators and certifies their disjointness from 136,802,548 signed additive witnesses: unconditional lower bound 214,403,695. Root independently compiled and kernel-replayed all 520 modules (290 base verified identical by SHA-256 plus 230 extension), verified 583 payload digests and exact numerical counts by both independent C++ and Python. The complementary count 373,971,015 is an equivalent target only. The full exact result, height splits, and official stock adapter are not proved. Earlier counts overlap and cannot be added.

Outer SHA-256: `7938fd6e2efb2b79f9611a3c2f46ecfa24c71b2b2305c81177c95f2f447de2bc`. Inner SHA-256: `4ecc37732c585a54316e36c6371f2d42e422b5dcef1b845c84ec72e6fa135788`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run `sh batch.sh $(cat allfiles.txt)` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
