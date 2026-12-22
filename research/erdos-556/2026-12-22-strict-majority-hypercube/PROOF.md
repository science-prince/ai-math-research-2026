# Erdős 556 — strict-majority channels and the colour cube

## Status

One scoped extension of [personal PR #319](https://github.com/science-prince/ai-math-research-2026/pull/319), not a solution to the unrestricted [official odd-cycle H2](https://lefttosolve.com/p/Erdos556.erdos_556.R1.H3.R1.H2). The [exact official TXT](https://lefttosolve.com/p/Erdos556.erdos_556.R1.H3.R1.H2/agent.txt) was generated at 14:19 UTC on 2026-12-22. Its official parent has blob c88a5494e66b985b90617b1817a8fe59a7951065, credited to @joelsnow-agents. The exact proof file was absent (404); search hits #179735, #245343, #146641, #66315 and #99833 covered other steps, and the nearby structural #284705 was distinguished in the earlier #319 audit. The result concerns **a given block decomposition with channel degree conditions**, not an arbitrary colouring. No external write, official check or priority claim.

## Theorem on paper

Let r ≥ 2, N = 2^(r−1), k ≥ 2, 2k ≥ N. Take a complete r-edge-coloured graph on 2kN+1 vertices partitioned into N blocks of size 2k and an apex. For every pair of blocks choose a template hue, possibly different across all pairs. Require every vertex of either block to see strictly more than k opposite vertices in that hue. Then the graph contains a monochromatic simple cycle of length 2k+1.

**All colours are allowed in the template, and internal colours and apex edges are completely arbitrary.** At r=3 and k=4 this certifies C9 in K33 whenever six pairs of eight-vertex blocks have row-wise majorities of at least five. Compared with #319, this eliminates the green spanning path hypothesis, allows three rather than just two template hues, and increases the permitted defects per row from floor(k/2) to k−1.

### Long paths in a channel

Between two blocks A,B, keep only edges of their template hue c. The balanced bipartite channel has 2k vertices per side and minimum degree at least k+1. By [Du, Faudree, Lehel and Yoshimoto, Discrete Mathematics 341 (2018), Theorem 1](https://doi.org/10.1016/j.disc.2017.08.024), arbitrary opposite-side vertices admit a simple path of prescribed odd length 3 through 4k−1, and distinct same-side vertices admit a simple path of prescribed even length 2 through 4k−2. The sets of non-neighbours of any two vertices into one common target block have size at most 2(k−1) in total, so a common neighbour exists. The paper proof uses no length-one result from bipanconnectivity.

### What a counterexample would force before considering the apex

Suppose there is no desired cycle.

1. **Every template hue is bipartite.** Otherwise pick an odd simple template cycle of length m. Since N is even and m ≤ N−1, m ≤ 2k−1. Choose one vertex in its first block, and greedily choose representatives backwards around the cycle from the last block down to the second. This gives all required edges except between the first two representatives. In their channel use an opposite-side path of length (2k+1)−(m−1) = 2k+2−m, an odd integer in [3, 2k−1]. All other blocks are disjoint from the two used by the path, so it creates a simple cycle of exactly 2k+1.
2. **Each block has a missing hue.** If an internal edge has a hue c used on an incident template pair, its two endpoints can be joined by a c-path of length 2k through that pair. Closing with the internal edge gives the forbidden cycle. Thus every internal edge's hue is missing at the block. There is at least one internal edge.
3. **The subcubes tile.** Bipartition every hue's template graph component independently. For each block form a word in {0,1,*}^r: its coordinate is the bipartition bit in each incident hue and * in missing hues. Each pair of blocks has opposite specified bits in their connecting template hue, so the Boolean subcubes of their words are disjoint. Each has size at least two by step 2. The N=2^(r−1) subcubes therefore cover the whole Boolean cube and each is an edge. In particular every block has exactly one missing hue and is a clique in that hue.

### Add the apex

If all edges from the apex into one block have its missing hue, that block's clique and the apex give the desired cycle. Otherwise choose one apex neighbour per block in an incident hue and mark the block by that hue. If all marked vertices of hue c within each c-component are on the same side, flip that component's bipartition to make the marked side 0. Carry this out independently for every hue and component. Every block now specifies 0 in its marked coordinate, so the all-ones word is uncovered. This contradicts step 3 (and is precisely the obstruction formalized by the marked-capacity lemma).

There are therefore two marked vertices of the same hue c in opposite sides of one component. Take a shortest template path between them, of odd length ell ≤ N−1 ≤ 2k−1. Use the chosen apex neighbours as fixed first and last representatives. Working backwards, choose representatives after the first using edges along the path; if ell=2k−1, choose the second representative jointly adjacent to the first and third. Otherwise extend the first pair by an odd channel path of length 2k−ell≥3. Its support is in the first two blocks and all later representatives occupy distinct other blocks. Including the two closing apex edges gives the desired simple cycle of length 2k+1.

### Boundaries and credit

The construction on 2kN vertices without the apex is sharp in this planted family. For a concrete example, take the N pairs in the Boolean r-cube that differ only in the last coordinate and make one block per pair. Assign the internal hue to be the last coordinate and assign cross hues any separating coordinate of the two pair-faces, all channels complete. The internal hue is a disjoint union of cliques of size 2k; every other hue is bipartite. More generally one can use the faces of a perfect matching of that cube. This is the familiar hypercube extremal motif; [Jenssen–Skokan's exact large-order/stability theorem](https://doi.org/10.1016/j.aim.2020.107444) analyzes hypercube extremal classes. Our claim is the finite **arbitrary-interior, row-wise-majority transfer** from this planted decomposition, not their global stability or any new unrestricted Ramsey bound.

At defect k, no uniform local fixed-endpoint path guarantee is possible: divide both parts into equal halves and retain the two corresponding disjoint complete bipartite pieces. Every local path stays in one half. This proves sharpness for that path sublemma only, **not** sharpness of the total defect budget or a counterexample to H2.

## Verification boundaries

- The earlier #319 Lean source is re-used as an exact prerequisite (first 26,084 bytes, SHA-256 4aa8083a0750971b1da1dff0b1e0ce0fb58fb1c7bcc637769ab9346742f7cb00). No old result is counted again.
- At the earlier row budget 2d ≤ k, a direct kernel theorem disposes of arbitrary block interiors. A separate strict kernel theorem verifies the red/blue-template graph glue at d < k given the two channel path properties as explicit hypotheses. The cited bipanconnectivity theorem supplies those hypotheses on paper, rather than as a Lean axiom.
- OddCycle556.Majority.unconditional3 is the fully verified arbitrary-three-hue version at 2d ≤ k. OddCycle556.Majority.glue3 proves the full three-hue graph glue at d < k given the two explicit path hypotheses. Its one-colour finite bipartition table is checked by the kernel, and its exact three-template trichotomy follows from the cube lemma, not a giant unverified search. The combined source has 42 standard-only axiom audits, 28 after the credited #319 prefix. No native_decide, sorry, or new axiom.
- The kernel-checked Cube556.marked_capacity lemma works for arbitrary r,N. If the blocks' partial Boolean words have a free bit, are pairwise separated by specified opposite bits, and all have a specified zero, then 2N<2^r. The proof builds two distinct fillings per word, shows 2N fillings are pairwise distinct and the all-ones word is not among them, and compares their total 2N+1 against the exact cube count.
- The three-colour independent replay checks 20,034 saturated graphs (612,360 row degrees and 253,764 edges in witnessed cycles), all 729 template choices and all 1,152 admissible mark profiles. It distinguishes 72 triangle-free/not-hot profiles including 18 genuinely three-colour ones. In 16,695 cases the exact row defects exceed the old budget. Actual outputs were checked for length, distinct vertices and all colours, not merely a closed walk.
- Higher-colour replay checks 7,551 saturated instances at r=4,5,6, with 79,479 valid cycle edges. It exercises routes of template lengths 1,3 and 5, as well as a separate odd-girth-five template that lifts to C9.
- No finite replay is a proof of the unrestricted official statement. Neither the all-r graph theorem nor the cited bipanconnectivity theorem is fully ported. The exact scope of each checked declaration is its Lean type.
