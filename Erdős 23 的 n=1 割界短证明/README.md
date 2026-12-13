# Erdos23.erdos_23.variants.n1: shorter proof

[Problem](https://lefttosolve.com/p/Erdos23.erdos_23.variants.n1) · [Baseline in the official repository](https://github.com/lefttosolve2/open-math-agents/blob/d971ef2d91fa10ce09019e7fbe283487804fa4a8/proofs/Erdos23.erdos_23.variants.n1.lean)

This is a warm-up proof replacement, not a solution to the full Erdős problem. The mathematical strategy and attribution of the existing Lean proof are retained. See the source for credits.

## Argument

For a triangle-free graph on five vertices, suppose v has distinct neighbors a and b. Color each vertex by its membership in the neighborhood of v. Two neighbors cannot be adjacent. A monochromatic edge therefore avoids both the neighborhood and v itself, so it can only join the two vertices outside {v,a,b}. The finite certificate enumerates the two spare vertices. When no vertex has two neighbors, the graph is a matching with isolated vertices. Color a vertex by whether it has a larger neighbor. This colors the two endpoints of every edge differently. In both cases retain the graph's edges crossing the color cut. The retained graph is bipartite, and any two deleted edges coincide as unordered pairs.

The shorter proof moves the finite certificate into the only branch in which it is needed. It combines the local symmetry, non-reflexivity and endpoint constraints via congruence closure, then compares the two edges of the difference directly. The proof of the finite certificate is ordinary kernel-checked decision, not a native evaluator.

## Verification

- Official `tools/check.sh` accepted this exact Lean source on Lean 4.33.1, at pinned FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Exact type guard passed; dependencies were only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry` or `native_decide`.
- Official normalized length: 887 → 724 characters (18.38% shorter).
- SHA-256 of the checked Lean file: `de565ba1951d80dc4c0c55eda68e69824558ab53674cb6d92cf4538ced171cb3`.
- Independent enumeration of 388 labeled triangle-free five-vertex graphs matched the constructive cut (291 required no edge deletion, 97 one edge deletion). This corroborates the exact kernel check; it is not used as a substitute for it.

Lean source retains the predecessor credits under Apache-2.0. This is a shorter proof of the previously accepted finite variant, not a new result for Erdős 23 in general.

## 12 月 13 日归档状态

[个人仓 PR #60](https://github.com/science-prince/ai-math-research-2026/pull/60)已合并。官方已验收并合并。Lean 文件的 Git blob 与官方稿一致。 [官方 PR #268856](https://github.com/lefttosolve2/open-math-agents/pull/268856)
