# Left to Solve #54: spatial survivor fluctuations and Gaussian forecasting

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#241](https://github.com/science-prince/ai-math-research-2026/pull/241) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

The fixed-time centered spatial profile has a Brownian-bridge component independent of the total. In the space-time limiting Gaussian field the halfway lower-half survivor count improves terminal total forecast MSE from 7/24 to 1/6 relative to the full prior totals alone. This is not a finite-run percentage guarantee. Proofs of probability, interpolation and limits are on paper. Eight strict Lean 4.33.1 Init modules, kernel and 46 named audits cover deterministic deletion transport, total ordering, and the covariance/forecast arithmetic; independent root histories and rational checks match.

Outer SHA-256: `caca5365cf37173cf79125bbbbadc7ee23297d54ec383e99c4b836571a465870`. Inner SHA-256: `f355969d91c7d5ad0d34e1977724dde2f54dfe2797a651dab480df3f93fde878`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
