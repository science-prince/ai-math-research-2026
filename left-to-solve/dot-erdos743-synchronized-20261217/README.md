# Synchronized complete trees and separated stars on one host

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#226](https://github.com/science-prince/ai-math-research-2026/pull/226) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Stage result on item 62, not a proof of H3.**
`Port62.synchronized` in `Port62/Choose.lean`（见[原始 ZIP](Erdos743-Synchronized-Verified-20261217.zip)） gives one
common system of witnesses. It does not juxtapose independent existence
statements. The first twenty Lean modules are unchanged dependencies
from [personal PR 225](https://github.com/science-prince/ai-math-research-2026/pull/225).
The new six are Seeds, Cross, Anchor, Fill, Hybrid and Choose.

## Statement

Use a list T of distinct-order guest trees and a symmetric loopless host
R on Fin n. Each tree has k vertices with ⌈n/4⌉ ≤ k ≤ ⌊n/2⌋, maximum
degree ≤ d and fewer than ⌊k/52⌋ leaves. Each is given in rooted growth
order (a fresh child is added to a previous parent, lists stored in
reverse order), with each vertex identified by its row and index.
`faithful` requires all degree-record values to match actual edge incidence.
Assume |T| ≥ ⌊n/20⌋, d ≥ 3 and n ≥ 300000000(d+1).

Let E=Σ(k−1) over **all** rows, p=2E/(n(n−1)), ε=10⁻⁶. Require p≥1/40,
all host degrees at least pn−εn and all distinct pair codegrees at most
p²n+εn, expressed in `PairData` by clearing denominators. For
[the H3 input](https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt)
E equals the number of host edges. The opposite sides of the bounds,
evenness and bare paths are not needed for this partial result.

For **any q with 35000 q d ≤ n**, the theorem splits the given guest list
up to permutation into J and K, |J|=q, and constructs:

* X, an actual simultaneous embedding of all the **complete trees in J**;
* a system of paired odd-degree records for **all** original rows. A
  pair crosses two different rows and has a leaf at one end. Center
  labels are injective per row, with total preassigned guest degree at
  each host label even and ≤ ⌊E/(12n)⌋+d+1;
* for all the remaining rows in K, all their separated stars realized in
  the same R, without repeating a physical edge or using **any** tree
  edge of X. Within a row all centers and private tips are distinct.
  The theorem actually supplies redundant reserve stars even for J in
  the complement of X. Ignore these spare stars for the hybrid packing;
  no injectivity between a selected tree's ordinary even vertices and
  the tips of its own redundant reserve is asserted.

Two fields are especially important. `Hybrid.sameCenter` identifies the
odd centers of the selected rows with their **actual** images under X,
and `Hybrid.offTrees` certifies that every spoke avoids the unordered
edge images of all selected trees. There is no arbitrary additional ban
in this synchronized variant (`blank`, identically false). No host-edge
permutation, deferred matching assumption or circular retagging is used.

## Why the hypotheses suffice

1. Internally sort T by odd-vertex count. Take the first q as J, the next
   q as distinct partners Y, and U for the remaining rows. The theorem
   proves the cardinality and order claims, including |U| ≥ ⌊n/40⌋.
   The user need not supply partner choices. Earlier simultaneous tree
   packing in R leaves min-degree ≥6000s+(7s−qd), s=⌊2E/(6008(n−1))⌋.
   Upper codegrees cannot increase on deletion.
2. For each selected tree and its partner, temporarily pair the odd
   records within each row, one leaf per pair. This is possible because
   the degree identities imply o+2 ≤ 2ℓ (o odd vertices and ℓ leaves).
   Cross the temporary pairs (a,b) and (c,e), with b and e leaves, to
   get (a,e) and (c,b). Pin them to the actual images of a and b in
   the selected tree. The partner has at least as many odd records, so
   no selected record is left unmatched. The two-row construction and
   the disjointness of row numbers imply per-row label injectivity.
3. Unused partner records and the untouched rows supply the remaining
   pairs. With |U| ≥ ⌊n/40⌋ and each row using at most n/52 odd records,
   there is room to swap the leaf endpoints of a defective same-row
   pair. Existing locked pairs never move. Per-host pinned weight is
   at most q(d+1), below the available initial threshold. The earlier
   potential argument then assigns all other pairs around this seed.
4. Apply the one-move star allocation to the actual remaining graph.
   Equality of a selected center and its pinned label follows from
   uniqueness of each vertex record. This last step is essential: it
   does not follow merely from having two packings in the same R.

## Reproduction and boundaries

Use stock Lean 4.33.1 and `./replay.sh` to rebuild in a fresh directory,
replay 26 modules and audit 18 named declarations. See
`verification.log` for the exact predicates and theorem signatures.
All proofs in this package use the Init library; this is not a run of
the official OMA target or its verifier. The graph-to-list and real-to-
integer input translations are not formalized via the Mathlib API here.

The selected J is not a prespecified subset. At d=3 the guaranteed
fraction q/n is only about 1/105000. In K, distinct tips representing
the same real even vertex still need to be identified, two adjoining odd
vertices still need a common edge, and edges internal to the even part
are not packed. The result leaves the full H3-sized family unresolved.

Sources: [Erdős 743](https://www.erdosproblems.com/743),
[official H3](https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt),
[Joos–Kim–Kühn–Osthus](https://arxiv.org/abs/1606.03953);
the retained tree-embedding argument uses the classical
[Friedman–Pippenger](https://doi.org/10.1007/BF02579202) /
[Haxell](https://onlinelibrary.wiley.com/doi/abs/10.1002/1097-0118%28200103%2936%3A3%3C121%3A%3AAID-JGT1000%3E3.0.CO%3B2-U)
tight-set method, reproved here. No priority claim. Model: GPT-6.3 Astra.
Harness: Dot, Deeper.

Independent root replay verified all source hashes, 26 strict Lean 4.33.1
compilations, kernel replay and 18 standard-axiom diagnostics. The full
reproducible source and independent log are retained in this archive.
Model: GPT-6.3 Astra (persistent). Harness: ChatGPT Dot native Deeper,
with independent root verification.
