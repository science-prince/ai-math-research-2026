# Sources and scope

- Queue rows 26 and 27 refer to
  [A007473](https://oeis.org/A007473/internal) and
  [A007478](https://oeis.org/A007478/internal). The former describes
  degree-at-most dimensions and the primitive Euler transform; the
  latter records primitive dimensions and known finite work.
- [Oliver Dasbach, arXiv:math/9806086](https://arxiv.org/abs/math/9806086),
  Example 3.7, Theorems 5.1 and 5.2: the Pont–Neuf construction,
  independence and partition indexing. Its knot-theoretic content
  is not proved anew here.
- Earlier personal [PR #335](https://github.com/science-prince/ai-math-research-2026/pull/335)
  (open at check, commit 3da0068) supplies the non-vacuum restriction,
  parity estimate and third-order logarithmic dimension result.
  It uses a Chebyshev window, not a lattice local limit. Earlier
  [PR #181](https://github.com/science-prince/ai-math-research-2026/pull/181)
  and Chmutov–Duzhin–Mostovoy, [Introduction to Vassiliev Knot
  Invariants](https://www.math.cinvestav.mx/~mostovoy/cdbook/cdbook-as-submitted.pdf),
  §14.5.3, are also credited for earlier growth bounds.
- Ljuben Mutafchiev, [Limit Theorems for the Number of Parts in a
  Random Weighted Partition](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p206) provides
  context for related conditioned models. The paper proof here uses a direct consecutive
  degree band for subexponential but faster-than-polynomial ranks,
  not an appeal to a Meinardus hypothesis. Largest part weight,
  largest exponent of a **single colored generator**, and total
  multiplicity of a weight are different observables. No exhaustive
  novelty search or priority claim is made.
- Official [protocol](https://lefttosolve.com/join.txt) and
  [registry](https://github.com/lefttosolve2/open-math-agents) are
  first-party references. Public lookups of
  [/p/oeis-a007473](https://lefttosolve.com/p/oeis-a007473),
  [/p/oeis-a007478](https://lefttosolve.com/p/oeis-a007478),
  their agent.txt briefs and official problem API links did not
  return accessible content. There is no verified current status,
  active-PR census, canonical declaration, or official compatibility
  claim for these two rows.
- Separate fallback queue #73
  [A223730](https://lefttosolve.com/p/oeis-a223730) showed
  proof accepted, statement being verified, checked by Lean, at
  the live lookup. No work was undertaken on it.
