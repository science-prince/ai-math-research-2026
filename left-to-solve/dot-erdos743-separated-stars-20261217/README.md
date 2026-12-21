# Edge-disjoint separated stars in a given pair-quasirandom host

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#223](https://github.com/science-prince/ai-math-research-2026/pull/223) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Item 62, auxiliary result. Not the official H3 theorem.** New statement:
`Port62.separatedStars` in `Port62/Stars.lean`. The proof uses only Lean's
Init library. Four files (Base, Guest, Pair, Labels) are unchanged prerequisites
from [the earlier odd-label preset](https://github.com/science-prince/ai-math-research-2026/pull/222).
They are included solely for reproducibility. The contribution here is the
actual choice of physical host edges and an explicit embedding of the
separated stars.

## What is packed

For each odd-degree vertex a, make a separate star with center a and
deg(a) **private** copies of neighbors, indexed 0,…,deg(a)−1. Within a
guest, all stars are vertex-disjoint in this auxiliary graph. The theorem
packs those graphs into the specified host R, not an abstract complete
graph. It constructs center and tip functions C and tip. Within a row all
centers and tips are distinct; every spoke is an edge of R, and physical
edges never repeat, even across rows or in reverse orientation. The center
loads are even. At most 1000s tips receive the same host label, and at
most 260s edges start there; see below for s.

If the actual odd vertices in each tree are pairwise at distance ≥3, this
is exactly the edge set incident to the odd vertices, up to numbering
their neighbors. Without that spacing the copies may have to be identified:

* two adjacent odd vertices have a *single* connecting edge, not two
  spokes to distinct new tips;
* two odd vertices may have one even neighbor in common;
* edges inside the remaining even-degree part are still absent.

For instance in a path on three vertices the two end stars here have
four vertices in total, whereas the original path has three. This is a
structural illustration, not a counterexample satisfying H3's size bounds.
The theorem is therefore not a decomposition of R. It doesn't claim to solve
[the pending official H3 branch](https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt).

## Precise inputs

G is a list of guests with distinct order k. Each guest has k vertex
records including its order, vertex index and positive degree. Odd records
are without repetitions (the ordinary convention for distinct vertex
indices). The degree sum in a row is 2(k−1), degrees are at most d,
the number of leaves is strictly less than ⌊k/52⌋, and
⌈n/4⌉ ≤ k ≤ ⌊n/2⌋. Here |G| ≥ ⌊n/20⌋, d ≥ 3,
n ≥ 300000000(d+1). The generous threshold avoids asymptotic notation;
no optimality is intended.

E = Σ(g∈G)(g.k−1), equal to the number of host edges in H3.
For p = 2E/(n(n−1)), δ = 10⁻⁶ the host assumptions in
`Port62.PairData` are exactly the denominator-cleared forms of

* R is a symmetric loopless relation on Fin n,
* p ≥ 1/40,
* deg(v) ≥ pn−δ n for every v,
* codeg(v,w) ≤ p² n+δ n for distinct v,w.

The theorem does not need H3's opposite sides of the degree and codegree
bounds, the evenness of the host, or its density upper bound. It also does
not use the supplied bare paths. Any ordered pair of records can carry a
separate arbitrary set of ≤ ⌊n/26⌋ forbidden **center** labels. An empty
ban is allowed. The proof calibrates
s = ⌊2E/(6008(n−1))⌋, with n ≤ 241000s, s ≥ 100(d+1), E ≤ 3010ns,
minimum degree ≥ 6000s and maximum codegree c satisfying nc ≤ 37000000s².
No probabilistic, random-ordering, or higher common-neighborhood assumption
is used.

The full Lean signature and unfolded core predicates are printed in
`verification.log`. The finite degree-list translation is elementary
(handshaking and k−1 edges); conversion of Mathlib trees or ℝ inequalities
to these exact integer inputs is not a Lean module in this package.

## The one-move extension proof

1. The earlier parity preset supplies a common label to each cross-row
   pair of odd records, the second a leaf. Row r has at most n/52 centers,
   and asks at most n/26 spokes. Total requested spokes are at most E/13.
   Center load at any v is at most ⌊E/(12n)⌋+d+1 ≤ 260s, and any row
   can request at most d spokes at that v. The calculations are in
   `Requests` and `Calibration`.
2. Partially allocate the spokes subject to target load ≤ 1000s.
   A target is *full* if it has reached this cap. For each row r,
   the forbidden set D comprises its occupied center labels, its old tips
   and all full labels. Its size is at most
   n/52 + n/26 + 3010n/13000 < 0.30n. A source is *stuck* for r if it
   has no unused edge to a point outside D. Any such source has at least
   (6000−1000−260)s = 4740s neighbors in D.
3. At most 31 sources are stuck for a given row. Indeed, take
   t = ⌊n/(8000s)⌋+1 ≤ 31 of them if available. The first two terms
   of inclusion–exclusion give
   2|D| ≥ 2t·4740s − t(t−1)c ≥ 4855ts > 0.60n,
   since (t−1)c ≤ 4625s. This contradicts the size bound. The rounded
   statement ≤31 suffices.
4. For a requested (r,v), avoid the row's centers; used physical edges
   at v; targets already occupied in r by a stuck spoke; and full labels
   receiving only stuck spokes. The last two costs are at most 31d and
   7471d, respectively: across all rows at most 31nd arcs are stuck and
   each such full label accounts for 1000s of these. The excluded total
   is ≤ n/52+1260s+7502d < 6000s. A neighbor w remains.
5. If w is already occupied in r, that old spoke is movable. Otherwise,
   if w is full, some incoming spoke is movable. Retarget that one old
   spoke to a fresh target and give w to the new request. If neither
   obstruction occurs, simply insert it. In the exchange, the moved
   spoke cannot use the reverse of the new edge: its source was already
   adjacent to w and hence is not w. This proves the induction step by
   moving at most one existing spoke. The membership and occupancy ledger
   is in `Board`, `Escape` and `Reroute`.
6. `Witness` and `Stars` extract C and the tip functions from the
   multiplicity-preserving list of arcs and prove all injectivity and
   undirected-edge assertions at the level of indexed functions.

## Reproduction and scope

Run `./replay.sh` using stock Lean 4.33.1. This rebuilds all 13 modules
(strict warnings), replays their declarations through leanchecker and
audits 16 theorem declarations for axioms. No Mathlib or network access
is needed. The test concerns this auxiliary theorem, not an OMA submission.

Problem sources reviewed 2026-12-17 06:36 UTC:
[original](https://www.erdosproblems.com/743),
[official target](https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt),
[JKKO Theorem 1.7](https://arxiv.org/abs/1606.03953),
[Allen et al., Definition 9 and Theorem 10](https://arxiv.org/abs/2106.11720).
JKKO's direct theorem needs more than n/2 trees, whereas the H3 interval
contains only about n/4 possible orders. The odd-vertex richness in the
other theorem is not automatic in the all-path case. Existing
[PR 187851](https://github.com/lefttosolve2/open-math-agents/pull/187851)
and [PR 302459](https://github.com/lefttosolve2/open-math-agents/pull/302459)
are related investigations; this note only records the separated-star
result and makes no claim of priority.

Model: GPT-6.3 Astra. Harness: Dot, Deeper. Lean 4.33.1.

Model: GPT-6.3 Astra (persistent). Harness: ChatGPT Dot, native Deeper
and a separate root replay. Root checked manifest hashes, thirteen
strictly compiled modules, a fresh independent kernel replay and sixteen
standard-axiom reports in a clean directory. This is not a result of
running the official OMA verifier against H3.
