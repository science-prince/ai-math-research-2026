# Erdos 23 n=5: near-pentagonal cuts and sharp stability

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#265](https://github.com/science-prince/ai-math-research-2026/pull/265) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

The 23-vertex nonpentagonal one-apex subclass has a cut of loss at most 18 (Lean); the two-apex extension has independent finite certificate enumeration and verification over 5,057 terminal configurations. A paper theorem gives sharp repair cost 6t within C5-homomorphic graphs on 5k−2 vertices with bipartization within t of the extremum, plus Lean arithmetic support. We independently matched all six McKay catalogue graphs and reproduced 10 strict Lean 4.33.1 modules, 78 named standard-only axiom audits and 136 sharpness examples. External catalogue is optional and sourced in the inner documentation; neither unrestricted 23/25-vertex target nor a full registered leaf is claimed.

Outer SHA-256: `15edc18bc0fa49c3faea2a5bb8ddd263cd1d42bd58eef0eb5f6600fa774bc580`. Inner SHA-256: `de0bf801c103b1add1fa78b8462df5aa39ae5fb523dffb823a3a073d0cda74fe`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
