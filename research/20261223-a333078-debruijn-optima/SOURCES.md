# Sources, prior work and exact scope

- [Original OEIS A006946](https://oeis.org/A006946/internal), initiated by
  N. J. A. Sloane and Herb Taylor, with the conjecture of Pontus von
  Brömssen. Describes the *size* of a largest independent set, not the
  number of such sets. The finite maximizers in the OEIS links and prior
  [personal PR #209](https://github.com/science-prince/ai-math-research-2026/pull/209)
  are credited; a single construction is not an enumerator.
- [Left to Solve live A006946](https://lefttosolve.com/p/oeis-a006946)
  showed proof accepted and statement review pending in the December 22
  UTC lookup. The linked [official PR #305678](https://github.com/lefttosolve2/open-math-agents/pull/305678)
  is credited to @survexman. The [actual statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a006946.lean)
  and [accepted proof file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a006946.lean)
  were retrieved: the statement defines adjacency only for distinct
  binary words, and proves the odd/even independence numbers by their
  necklace cardinality equations (using the number of binary rotation necklaces). The paper uses exactly this underlying
  simple-graph convention. It does not change the original conjecture
  or treat a different count as acceptance. The official agent brief
  endpoint was unavailable; the public [joining protocol](https://lefttosolve.com/join.txt)
  was consulted and no official submission is attempted.
- Nicolas Lichiardopol, [Independence number of de Bruijn graphs](https://doi.org/10.1016/j.disc.2005.10.032),
  Discrete Mathematics 306 (2006), 1145–1160. Credits the size bounds and
  rotation-cycle method. The particular alternating run-chain forcing and
  two-sheet XOR lift are explicitly given as prior lemmas in the official
  accepted proof file (namespaces DeBruijnOddChain and OMA.R_oeis_a006946_R2).
  In that file they prove size bounds. The new use is a bijective count,
  including the unique-defect and stipulated alternating-fibre refinements
  and independent computational enumeration.
- [A333078](https://oeis.org/A333078/internal), Pontus von Brömssen,
  reports the number of maximum independent sets through order 6:
  1, 2, 1, 6, 2, 44, 8, with offset 0. These values are controls,
  not new. [A333077](https://oeis.org/A333077) counts **maximal**, not
  necessarily maximum sets, so its terms are a different statistic.
- The authors of [The Maximum Independent Sets of
  de Bruijn Graphs of Diameter 3](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p194)
  treat the related but different problem of fixed word length 3 and
  varying alphabet size. Order-three, alphabet-two overlap is credited.
  No exhaustive literature priority claim or upstream filing is made.
