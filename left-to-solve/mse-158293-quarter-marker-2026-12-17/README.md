# MSE 158293: a quantitative quarter-frequency decoder and obstruction

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#261](https://github.com/science-prince/ai-math-research-2026/pull/261) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

The paper derives a rational estimator of fixed-seed odd proportion from 2n+1 quarter harmonics with error <=1/(2K)+0.7(9/19)^(n+1). For any finite chosen band, stationary limits through varying positive seeds can match its inputs and all integer modes but have distinct odd proportions; this is not a fixed-seed counterexample. Eight strict Lean Init modules, leanchecker, 71 named axiom audits and 2,728 exact finite word lifts independently reproduced. Analytic filter and minimax obstruction are paper results. Original density and H2 remain open.

Outer SHA-256: `e988c9ca1fbbb0d40fbfb3afc57b9f584ab26a509ff5c0b0ed7b87de0d116751`. Inner SHA-256: `c75405e3acc46db7d784c51f3f2a4ee8cad9cb9cc38376f24d90c6e2e13970fc`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
