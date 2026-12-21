# Left to Solve #52: prediction error across coalescing spectral lines

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#239](https://github.com/science-prince/ai-math-research-2026/pull/239) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

Uniform no-gap Gaussian-pilot analysis and a colliding-line staircase. With two equal lines, no white floor and unit noise, the leading expected error coefficient is 2 for separated lines, 4 in the intermediate sub-Rayleigh regime, and 1 when the lines virtually coincide. The critical spacing gives an explicit transition. A half-turn fixed gap shows an even/odd second-order oscillation. These are different sequences of experiments, not monotonicity in N for a fixed covariance. The stochastic estimates are paper proofs. Seven strict Lean 4.33.1 Init modules (52 theorem declarations, 11 printed axiom reports) verify exact ridge and tone computations; fresh root kernel replay and independent diagnostics match the worker log.

Outer SHA-256: `5e9c64e6f9ac38072a2d4d06f636caa075e4f4f64f8d89aed1e3cfe0c67db743`. Inner SHA-256: `dd6abd3ddc78d0fba8512dd59b08f17621aa79c832ed70728ee1724e2a409fbc`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
