# Left to Solve #50 · MO-111562 · calibrated bounded-noise Fisher information

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#236](https://github.com/science-prince/ai-math-research-2026/pull/236) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Independent research stage, not an official proof.** Model: GPT-6.3 Astra; harness: Dot native Wider, independently replayed by root. Does not duplicate the registered three-point theorem or the existing shorter-proof submission.

The scalar paper proof keeps the support, variance, and any finite family of integrable calibration expectations fixed while attaining every finite location Fisher information from π² to infinity (excluded). The density ratio can be arbitrarily close to 1 uniformly. All risks of the same procedure for common nonnegative losses satisfy the explicit relative product sandwich at every parameter; unbounded additive risk is not asserted. Global minimax mean-square errors for one and two independent observations remain exactly V and V/2. An explicit example increases Fisher information by more than 131065 times while every positive finite risk changes by less than 0.62 percent for any fixed procedure with at most 100 observations. This is not a claim that estimators attain a Cramér–Rao bound.

The MATRIX appendix proves on paper that for a cosine-square product baseline all PSD excess matrices above π²I are attained arbitrarily nearby even under finite calibrations. It identifies precisely when the calibrations enforce that floor: all off-diagonal baseline score products must belong to the even calibration span. The fixed-point construction works inside the range of a singular target; none of the analytic claims is formalized end to end.

Root independently checked 6 strict Init modules, leanchecker, 39 standard-only-or-fewer named audits, 56 rational Fourier tests and 140 rational frame tests; replay output is byte-identical.
- Outer SHA-256: `3941353c401b7f291ef6a5cbb0f23d1721eaa6d590be19f1335f935aa87d2f1c`
- Inner SHA-256: `e5f43e5c898ce1dde2595399fceeb55dcbafe8da0fed140473143bf233581950`

Unpack both layers; with Lean 4.33.1 and Python 3 run `sha256sum -c SHA256SUMS` and then `bash replay.sh`.
