# A parity-preserving port preset for bounded-degree tree packing

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#222](https://github.com/science-prince/ai-math-research-2026/pull/222) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Stage result, item 62. Not an OMA proof of R2.H3.** The new theorem is
`Port62.reserve` in `Port62/Labels.lean`. It packs degree **records**, not
tree edges. It is independent of earlier conditional arguments for R2.H3.

## Exact statement and interpretation

Each row `g` has a distinct order `k`, and one `Atom` per vertex (row
number, vertex index, degree). Write

* G for the list of rows, n for the number of host labels, d for the
  degree bound, and **E = edgeBudget G = Σ(g∈G)(g.k − 1)**. In R2.H3 the
  input equality identifies this integer with the host's number of edges.
* Each row has k positive degrees ≤ d with sum 2(k−1), fewer than ⌊k/52⌋
  leaves, and ⌈n/4⌉ ≤ k ≤ ⌊n/2⌋. Also n ≥ 200 and |G| ≥ ⌊n/20⌋.
* Each possible ordered pair b has its own Boolean forbidden subset of
  Fin n, containing at most ⌊n/26⌋ labels. The forbidden sets can be
  arbitrary and need not be the same for different pairs.

Read `verification.log` for the exact expanded definitions and signature.
The theorem returns a list of marked pairs, with all of the following:

1. The combined projections form precisely the original odd-degree
   records, up to permutation with multiplicity. Different rows in each
   pair; its second component is a leaf.
2. Both records of a pair get the same host label, avoiding that pair's
   forbidden set. No label occurs twice in one row.
3. The total guest degree preassigned to each host label is even and at
   most **⌊E/(12n)⌋ + d + 1**. This is a load bound, not the number of
   labels. For example, when E = p n(n−1)/2 and n ≥ 4800(d+1), p ≥ 1/40
   implies this is at most pn/20.

The output is a list certificate. No injectivity of the *input* index
representation is needed for this multiplicity statement; use the actual
vertex index when reading a tree into a list.

## Proof idea

Let o and ℓ be the odd-vertex and leaf counts of a row. The degree
sum and pointwise inequalities give o+2 ≤ 2ℓ and total odd degree
≤ 2o−2. Hence each row occupies ≤ n/52 odd slots, π := Σ odd degrees
over all rows is ≤ E/13, and every row has an even number of odd slots
and at least two. Reserve half the odd slots as leaves and zip with the
rest. If a pair is monochromatic in the row indices, some second pair
avoids that row entirely (its incidence is below half the total).
Interchanging their leaf components strictly decreases the number of
defective pairs while preserving both projections.

Label the resulting pairs in any order. Write C = ⌊E/(12n)⌋. At most
n/52+n/52+n/26 = n/13 labels are lost to the current two rows and
the independent forbidden set. If all remaining labels had current
load ≥ C+1, their weight alone would exceed E/13. Thus one currently
costs ≤ C; the incoming pair adds ≤ d+1 and an even degree.

## Verification and scope

Run `./replay.sh` with stock Lean 4.33.1 (no Mathlib or network needed).
It builds into a fresh directory, replays all four modules with the
Lean kernel via leanchecker, and prints the theorem and axiom reports.
This is independent verification of the auxiliary theorem only; it is
not the OMA verifier or an accepted official submission.

The tree-to-record translation uses the elementary handshaking identity
and positivity of degrees for nontrivial trees. That translation from
the exact Mathlib graph API is not part of these four Init-only modules.
The preset does not guarantee adjacency for a pair of neighboring odd
vertices, distinct physical host edges, or extendibility to even-degree
guest vertices. Those are separate constraints. The hypotheses about
host degrees, common neighborhoods, and bare paths are not needed here.

## Source and comparison (checked 17 Dec 2026, 06:36 UTC)

* https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt
  asks for actual edge-disjoint embeddings of the specified trees into
  every sufficiently large even-degree host satisfying the density,
  degree and two-vertex common-neighborhood hypotheses. The parameter δ
  is chosen after d and before n and the host. The paper claim for the
  complete graph is not a proof of this stronger intermediate statement.
* https://www.erdosproblems.com/743 and
  https://arxiv.org/abs/1606.03953 (Joos–Kim–Kühn–Osthus, Theorem 1.7):
  the latter's directly stated tree-count lower bound exceeds n/2,
  whereas R2.H3 has at most about n/4 available sizes. For the all-path
  edge case only two vertices per row are odd. The abundance assumption
  in https://arxiv.org/abs/2106.11720 (Definition 9(e), Theorem 10)
  need not hold either. Neither citation closes this branch.
* Existing efforts include the independent-center Hall approach
  https://github.com/lefttosolve2/open-math-agents/pull/187851 and
  the marked-layer selection reduction
  https://github.com/lefttosolve2/open-math-agents/pull/302459.
  This proof instead concerns pairing, loads and row-distinctness before
  any host edges are selected. No claim of priority is made.

Proof assistant: Lean 4.33.1. Model: GPT-6.3 Astra. Harness: Dot, Deeper.

Root verification: a fresh local extraction passed all source hashes,
strict compilation of four Init modules, kernel replay, and five
standard-axiom reports. The archive has the original worker manifest,
the complete Lean sources, and independent replay output.
Scope: separately verified stage; the exact official target is not solved.
