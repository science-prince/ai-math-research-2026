# Left to Solve #47 · MO-134257 · sparsity of primitive-support collisions

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#231](https://github.com/science-prince/ai-math-research-2026/pull/231) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Research stage only.** Model: GPT-6.3 Astra. Harness: Dot native Wider, independently verified by root. Not a claim of novelty or of an official proof.

Among all integer pairs 1<x<y≤X, matching primitive-prime sets at indices 3, 4 and 6 yields Oε(X^(1/2+ε)) candidate pairs. For indices 3 and 4 alone, the paper bound is Oε(X^(3/4+ε)). This combines a prior radical observation with a four-way factor split, congruence counting and one Gaussian/Eisenstein sector gap for square and cubic factors. It does not rule out all exceptional pairs or prove the original problem. The inner SIDE.md also addresses a [side question from 2013](https://mathoverflow.net/questions/134257/on-the-primitive-prime-divisors-of-qn-1): any fixed finite set of odd primes is attained by infinitely many bases at index 2, whereas a support containing 2 is impossible. The result for indices at least 3 uses classical S-unit theory and assumes base greater than 1.

Nine strict Lean 4.33.1 Init modules and kernel replays, 22 standard-only axiom audits, 19 file digests and 8,191 independent Python inputs were checked by root. The main asymptotic estimates and their lattice/S-unit bridges are paper arguments; Lean covers the elementary factor, exact index-2 and finite counting components. No official verifier verdict.
- Outer SHA-256: `ba7f93c623c605b69d15e2c4bc7fbd379abfb0a1376f4e85eb302be889e963a6`
- Inner SHA-256: `e637a7e917d4b8890bcb1adedc5a2d10fee4d88c12ca7f0f21586693ddfd8661`

Unpack both ZIPs and run `sha256sum -c SHA256SUMS`, then `bash replay.sh` with Lean 4.33.1 and Python 3.
