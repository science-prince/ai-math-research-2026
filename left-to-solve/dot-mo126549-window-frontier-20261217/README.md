# Left to Solve #53: sharp joint caps for multiple window widths

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#240](https://github.com/science-prince/ai-math-research-2026/pull/240) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

Two distinct quantifiers: fixed starts for an unknown bi-log-concave log-output CDF, and one designed absolutely continuous Y for every start and multiple specified widths. The uniform-log-X example has individual optimal caps 1/3 and 1/2 but the same Y requires c+d≥1 in addition. Provides exact cap criteria, endpoint tests, extremizers and a limiting minimum density on paper. Ten strict Lean 4.33.1 Init modules, kernel, 61 named audits and independent exact rational tests checked by root. Analytic/measure bridges are not end-to-end Lean.

Outer SHA-256: `7862e279cd531702220a615eb838f00285b579d2c32f3afc6f4dc678c9928e01`. Inner SHA-256: `88cdf7ab5b43760555a6bc1b8bc8113964e196ddbdf5601968350c7a989db07d`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
