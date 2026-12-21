# Johnson graph triangular embeddings by tetrahedral splicing

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#224](https://github.com/science-prince/ai-math-research-2026/pull/224) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


Original list item 41, [MathOverflow 106746](https://mathoverflow.net/questions/106746).
This is an independently replayed research stage, **not an official proof of
R1.H4 or of every Johnson-graph genus**.

The construction cuts a covering family of triangle faces in the complete-graph
stars and joins their local rotations along the tetrahedra of a four-point
design. Each original link becomes one cyclic order. The package gives a
self-contained paper construction for n = 3·4^d+1, d ≥ 1. A separate
literature-dependent route covers n = 12s+1 with the explicitly cited
block-design and voltage-covering inputs.

Independent finite replay:
- J(13,2): 78 vertices, 858 edges, 572 triangular faces; orientable genus 105.
- J(49,2): 1,176 vertices, 55,272 edges, 36,848 triangular faces; genus 8,625.
- J(193,2): 18,528 vertices, 3,538,848 edges, 2,359,232 triangular faces; genus 580,545.

The n = 13 result contradicts the necessary congruence classes in
[Su–Huang (2024), Lemma 1.3(1), p. 1076](https://dergipark.org.tr/en/download/article-file/2974382#page=2).
It does not refute the lower bound itself, the sufficient cases or the
ring classification. Earlier cited papers' precise wording was not confirmed.
No priority claim is made.

For J(13,2), the same construction gives a lower bound of
38,603,620,530,357,539,493,453,980,279 inequivalent minimum-genus triangular
rotation systems, even up to graph isomorphism and global mirror.
This is a constructive orbit lower bound, not a complete enumeration.
The inverse recovery and isomorphism bound are paper arguments, with
exact finite data and integer checks.

Lean 4.33.1 strictly compiled four modules and kernel-replayed all four.
They verify the 13-point finite rotation, local angle rules, pair labels,
design frame closure and arithmetic. The topological realization,
asymptotic constructions and full orbit argument are not all Lean.
All three rotation tables were independently regenerated and checked
by an independent C++ dart traversal, including three negative controls.

Model: GPT-6.3 Astra (persistent). Harness: ChatGPT Dot, native Wider with
independent root replay and mathematical review.
