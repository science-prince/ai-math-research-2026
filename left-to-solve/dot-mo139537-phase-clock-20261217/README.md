# Left to Solve #49 · MO-139537 · moving phase laws

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#234](https://github.com/science-prince/ai-math-research-2026/pull/234) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage, not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay. The prior fixed-time quadrature shortening is not duplicated.

The paper describes the long-time matrix law for a one-Gaussian Hermitian pencil using a moving Haar law on a resonance torus. Symmetric spectral tests detect persistent phases without assuming that eigenvalue labels can be observed. The quantitative paper criterion for a power Wasserstein tracking rate is polynomial separation of integer frequencies from the real constant-relation subspace; a sparse pencil can fail it. In a nondegenerate two-site example after removing the deterministic common phase, a diagonal entry is concentrated on an area-zero curve at every finite time but converges weakly to a law with positive area density on the disk. Wasserstein-1 error is of exact order t^(-1/2) while total variation (supremum over events) is 1.

The analytical, spectral and stationary-phase arguments remain paper proofs. Root independently verified 6 strict Lean 4.33.1 Init modules, kernel replay, 32 named standard-or-fewer axiom audits and 4,830 finite controls, with byte-identical output. Lean covers the finite sum, positivity, contact-product and two-harmonic algebraic certificates, not the stochastic asymptotics themselves.
- Outer SHA-256: `8f38c60d5851f1924781ba8f12b0e459251614c231e291f665201d95782dc4fb`
- Inner SHA-256: `b46babaf5bd63ee2a3deadb9facf6f4153bcf2f989256b23a35fd692527ae561`

Unpack both ZIPs and in packet run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and Python 3.
