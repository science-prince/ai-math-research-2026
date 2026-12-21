# A linear subfamily of complete bounded-degree trees in one host

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#225](https://github.com/science-prince/ai-math-research-2026/pull/225) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


**Partial result only, item 62; not the entire R2.H3 packing.**
The main result is `Port62.linearPack`, with the more precise version
`Port62.multiple` and the deletion invariant `Port62.schedule` in
`Port62/Line.lean`. This package includes the single-tree proof:
see `TREE-BASE.md`（见[原始 ZIP](Erdos743-LinearTrees-Verified-20261217.zip)） for that intermediate result, the
integer normalization and attribution. The starred auxiliary graphs of
earlier work are not used as a substitute for the trees packed here.

## Inputs and output

Let n ≥ 300000000(d+1). Write p = 2E/(n(n−1)), where E is the original
edge budget. Assume that R on Fin n is simple undirected, p ≥ 1/40,
minimum degree ≥ pn−10⁻⁶ n and pairwise common neighborhoods have size
at most p²n+10⁻⁶ n. `PairData` gives these as integer inequalities. For
[the H3 application](https://lefttosolve.com/p/Erdos743.erdos_743.variants.bounded_degree.R2.H3/agent.txt)
E is the number of **all** host edges, not the selected trees' edge sum.

Choose any list of q nonempty rooted trees on at most ⌊n/2⌋ vertices each,
with actual maximum incidence degree at most d. Vertices are distinctly
identified by the row/vertex records, and each tree is presented by starting
at a root and adding fresh children to existing parents. All rooted trees
admit this presentation, with the lists in reverse order of addition.
No leaf constraint, bare-path witness, or distinct order restriction is
needed for this list lemma.

If **35000·q·d ≤ n**, there is a simultaneous packing of the complete
trees into R. Thus q = ⌊n/(35000d)⌋ is allowed for d ≥ 1. More sharply
**q·d ≤ 7s** suffices, with s=⌊2E/(6008(n−1))⌋. The `Play` list preserves
all guests and their order, each `Carries` record gives injectivity and
host containment, and `Joint.exclusive` tests *unordered* image edges:
an edge can be claimed by at most one guest occurrence. The proof permits
common vertices between different guests, as required by packing.

## Deletion invariant

The pairwise codegree cap c = ⌊37000000s²/n⌋ remains fixed throughout.
Initially every vertex has at least 6000s+7s neighbors. If j trees have
been packed, delete all their image edges from both orientations. The
remaining minimum degree is at least **6000s + (7s−jd)**, because one new
tree consumes at most d incident edges per vertex. The upper bound on
codegrees can only improve; no lower bound on residual codegrees is
asserted. The same two-moment and tight-set argument for a whole tree
therefore still applies. `jointCons` checks inherited disjointness,
`afterCons` identifies the actual common residual, and `schedule` proves
the induction. The density-independent corollary uses n ≤ 241000s and
7·35000 ≥ 241000. This proof is intentionally conservative.

## Limitations

At fixed d this is linear in n, but the constant is tiny: H3 may require
at least ⌊n/20⌋ trees. The method spends a worst-case degree at every
step. It does not prove the full H3 decomposition or claim simultaneous
compatibility with earlier separately chosen odd-degree labels or star
allocations. Converting arbitrary Mathlib trees to `Builds` and real
hypotheses to integer `PairData` is outside this package.

## Verification

Run `./replay.sh` with Lean 4.33.1. All 20 modules (13 retained as
dependencies from personal PR #223, 7 for the single-tree argument and
the linear step) compile with warnings as errors and are replayed
through leanchecker; 19 selected declarations have standard-axiom
reports. See `verification.log` for actual signatures. No official OMA
acceptance or novelty claim is made.

Proof method: [Friedman–Pippenger](https://doi.org/10.1007/BF02579202) /
[Haxell](https://onlinelibrary.wiley.com/doi/abs/10.1002/1097-0118%28200103%2936%3A3%3C121%3A%3AAID-JGT1000%3E3.0.CO%3B2-U)
tight sets. Model: GPT-6.3 Astra. Harness: Dot, Deeper.

Independent root replay: verified all source hashes, compiled all 20
modules with warnings treated as errors, replayed their declarations
with leanchecker, and confirmed the 19 recorded checks report only
standard axioms. Worker and root replay logs are included. Model:
GPT-6.3 Astra (persistent); harness: ChatGPT Dot native Deeper with
separate root verification. No official acceptance is claimed.
