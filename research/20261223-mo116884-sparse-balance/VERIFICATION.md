# Verification boundary

To reproduce, run bash replay.sh with the absolute path to Lean 4.33.1 as its argument. It checks the SHA-256 manifest, reruns the pinned Lean compiler with trust 0 and warning-as-error, then independently reruns exact Python checks and compares both outputs to the frozen logs.

The actual strict Lean execution passed 27 audited statements, whose transitive axioms lie in the standard trio. The code checks the constant-XOR walk lemma, bijection between component flips and proper colorings given representatives of the components, the enumeration of all flag bit words, the exact flexible balance interval and unique index (or two endpoints for positive distance), and exact rectangle/cut arithmetic. The code is standalone Lean Init, not an OMA-compatible proof submission.

Python independently enumerates 5,220 labeled bipartite graphs and all 18,474 compatible ordered-cut boards on 2, 4 and 6 vertices, comparing component-derived counts, cut-size possibilities, and the normalized uncolored coefficients. It checks 58,254 balance predicates on graphs with one nontrivial component and 17 marked isolated-edge uncolored coefficient cells. It then exhausts an independent 74,954 fixed-cut boards through 4-by-4, checking 1,796 exact joint isolate moment cells, 232 marked edge and pair coefficients and 2,048 integer feasible-window counts. Some graphs are the same as in the earlier dense study; the marks and weighted/sparse identities are tested separately, not claimed as extra mathematical novelty.

The limits, including the Gaussian Riemann sum, quantitative component bound, Poisson tilt and balance local law, are proved on paper. No finite replay proves an asymptotic theorem and no official verdict is claimed.
