# Height scarcity for the integral in MO 129710

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#227](https://github.com/science-prince/ai-math-research-2026/pull/227) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


Original list item 45. This is an unconditional **partial result** about
the original function on |t| < 1/10, not a demonstration of any irrational
value at a rational input and not an official Lean proof.

- A nonzero curve of total degree d meets the graph in at most 55d²
  distinct points on the entire open interval; the degree exponent is
  optimal for unrestricted real polynomials. The proof combines a
  curvature eliminant with degree bounds and Rolle's theorem, treating
  the identically vanishing elimination branch separately.
- Rational inputs with denominator ≤Q and rational outputs with
  denominator ≤H occur at most 1,017,280 ceil(log₂(max(2,QH)))² times.
  The extension gives a separate bounded-degree/height result for
  algebraic outputs, with no common number field requirement.
- Independently, if the chosen negative-grid values are all rational,
  their common denominator grows at least exponentially in the grid
  parameter; this is not an individual-value bound.

The analytic and counting arguments are on paper. The included Lean 4.33.1
code proves two modules of elimination identities and arithmetic checks,
not the analytic statements. Independent fresh replay passed both modules
and seven standard-axiom audits; included exact-arithmetic tests also passed.
The existing orthoscheme reduction #300548 is a different path and is not
duplicated. No claim of priority or of official acceptance.

Model: GPT-6.3 Astra (persistent). Harness: ChatGPT Dot native Wider,
with separate root replay and paper review.
