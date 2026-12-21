# Left to Solve #48 · MO-139793 · determinant-one orientation

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#232](https://github.com/science-prince/ai-math-research-2026/pull/232) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research extension, not an official OMA solution.** Model: GPT-6.3 Astra; harness: Dot native Wider, independently replayed by root. The original question allows any unimodular Gaussian basis change. Here determinant one is a different, stricter equivalence relation. The ordinary GL classification in BASELINE.md is earlier project work.

For the explicit anti-linear operators A = J ⊕ J and B = (−J) ⊕ J, where J is a quarter-turn, Lean proves there is no Gaussian-integral determinant-one intertwiner yet, for every positive integer m, there is a determinant-one intertwiner in the residue ring modulo m. The underlying integral representative satisfies the intertwining equations exactly and its determinant is 1 modulo m. A determinant minus one integral change does exist. The paper classification gives 30 Gaussian-integral SL orbits and exactly 24 distinguishable congruence types on global objects, with a finite-level supplement. The classification, unlike the explicit universal obstruction, is not formalized end to end.

Independent replay: 5 strict Lean 4.33.1 Init modules and kernel replay, 26 standard-only-or-fewer named axiom audits, 15 digest checks, 900 pair tags, exact modular and quaternion controls, and byte-identical verification log.
- Outer SHA-256: `e60ba1530e88f49a974c215ea15271a77dec9061362ea1062532e7110d4fb96d`
- Inner SHA-256: `090ef22cbe24b1db436066bd37b756efeed03cd5ac9a29f48a7ba2622675e124`

Unzip both layers, run `sha256sum -c SHA256SUMS` and then `bash replay.sh` using Lean 4.33.1. See inner README for the statement and provenance.
