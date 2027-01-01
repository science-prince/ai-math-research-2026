# Order eleven: all five-line cyclic patches have a transversal

Research stage 23, N77. The subsequent [stage-24 Hamming-radius 21 proof](RADIUS21.md) extends the radius and does not claim the full conjecture. This is a verified subfamily of [the order-eleven Ryser target](https://lefttosolve.com/p/LatinSquare.latinSquareOrder11Transversal), not a solution of the general order-eleven conjecture. At official main `726a766f74eeee28ffe078de90c9cc7569bc2b2a` its exact proof returned HTTP 404. Same-name open #289987 only changes the proper descendant reduction R1.H2.R1; the merged R1 is the group-isotopy versus non-group split. No official PR, external compute/CI, or original stock checker was run.

Comparisons: [Wanless's survey](https://arxiv.org/abs/0903.5142) describes the additive delta constraint for transversals; it is not a new idea here. [Bean](https://doi.org/10.1016/j.disc.2005.06.040) studies small-row Latin trades for critical sets. [Drápal, Cavenagh and Hämäläinen's permutation framework](https://doi.org/10.1016/j.disc.2007.11.041) supplies the classical topological bitrade language. [Wanless's small-trade enumeration](https://users.monash.edu.au/~iwanless/abstracts/tradenum.html) and [Cavenagh's cyclic-trade work](https://research.monash.edu/en/publications/the-size-of-the-smallest-latin-trade-in-a-back-circulant-latin-sq/) are nearby; we do not claim priority for the finite cyclic distance or the general topological identity.

## 1. Precise scope and results

Let C(r,c)=r+c modulo 11. A coordinate line is a full row, full column, or one *original symbol class* C(r,c)=s of this cyclic square. If the cells on which a Latin square L differs from C are contained in a union of at most five such lines, then L has a transversal. Arbitrary isotopes and parastrophes of these verified squares also have transversals.

The proof uses two exhaustive, reproducible finite searches for this conclusion. The pure five-row case uses a column-prefix certificate, not enumeration of complete Latin squares: 7,660,860 successful distinct normalized prefixes, up to eight consecutive columns, validate explicit complete transversal witnesses which persist in every completion. Different normalized row subsets are patterns, not distinct isotopy classes of L. The independent implementation confirms all six pure row-set orbits (one lower bound per each of the last two and at least three for each of the first four). At the separate tested consecutive-row orbit, it also gives at least eight distinct transversals by the alternate column order. For the genuinely mixed cases, 159 normalized patterns have 101,400 actual completed square instances (not all globally distinct). Both implementations cover the same universes; the second gives three literal distinct transversals per mixed instance.

As a consequence, every L within Hamming distance 15 of C has a transversal even with no a priori arrangement of the changes. Independently, the minimum *nonzero* Hamming distance from C to any order-eleven Latin square is exactly 11. That minimum is a finite verification and an exact witness, not an unresolved-order claim or a claim of historical priority.

## 2. Pure five rows and the additive complement table

Let A be the set of five possibly altered rows. A column j is free to permute exactly the five values j+A in these rows: its six other values stay fixed. Relabel the five altered rows among themselves so column 0 is unchanged; a row renaming preserves transversals and does not affect the other rows. The affine transformations r↦ar+b,c↦ac+d,s↦as+b+d for a≠0 preserve the addition table and allow six representatives of A:

    A                 orbit size   final safe prefixes   last successful depth
    0,1,2,3,4              55             410699                   7
    0,1,2,3,5             110             756483                   8
    0,1,2,4,5             110            1026757                   7
    0,1,2,3,6             110            1462178                   8
    0,2,3,4,6              55            1391644                   7
    0,1,2,4,7              22            2613099                   8

All 462 subsets of size five are included. The extra normalized row permutation in column 0 is a permissible relabeling, not a constraint on the original square.

Enumerate the partial cyclic transversals using exactly the six unaltered rows. Store their counts and a concrete witness by the sets U of unused columns and V of unused symbols; both have size five. The sum condition ΣV−ΣU=ΣA modulo 11 is necessary but **not sufficient** here (385–1,320 of the 19,404 compatible pairs per orbit have no additive completion). Consequently the search performs actual lookup, never accepting on the checksum alone. On a candidate prefix of altered columns, search for one assigned cell per altered row with distinct columns and symbols and a nonzero complement table entry. Once found, this is a full transversal when joined to the additive witness, and it remains valid no matter how the as-yet unassigned columns are filled. Otherwise extend the prefix by every viable column permutation, checking only that no assigned altered row repeats a symbol. This is exhaustive, since an actual square satisfies each of these tests. All paths terminated at a witness, never by discarding a merely difficult prefix. The first program reconstructs and literally tests every one of its 7,660,860 accepted prunings, and the second changes column order, enumerates on the fixed side by symbols rather than by columns, and uses bit-intersections of the permitted permutation sets. For the same-order final two cases it reproduces the prefix counts exactly.

A detailed separate four-row census implements sequential matching factorization rather than prefixes. Its normalized patch counts are 28,392 / 25,312 / 27,512 / 17,568, and its additive complement table has all 9,900 checksum-compatible pairs attainable in each orbit, with at least three completions. This four-row census is also used for the exact minimum distance below.

## 3. Mixed coordinate lines and completeness of the pattern catalogue

Always transpose actual rows and columns freely; be careful with swapping a coordinate with symbols. A mixed **original-symbol** support condition does not automatically survive parastrophy: a newly entered symbol need not itself have been selected. The proof accounts for this as follows.

If there are selected lines in only two directions and one is symbols, say rows A and original symbols S, then in every unselected row all affected positions originally contain symbols in S. The new multiset in just those positions is the same, because every other position in that row stayed fixed. Thus both halves of the changed bitrade lie on row/symbol fibers A∪S. Only in this two-direction case we can swap symbols with columns and reduce to actual row and column bands. In particular a 4+1 case reduces to the pure row case: outside the four rows there is only one allowable position per row. The pure symbol case by itself also preserves the symbol support on both halves and is a parastrophe of pure rows.

When all three directions are present, use only row–column transpose and the affine change above to normalize. Pad to five lines if needed. In the table the tuple is specifically **(rows, columns, original symbols)**:

| tuple | normalized patterns | finished instances |
|---|---:|---:|
| (3,2,0) | 15 | 58,320 |
| (3,1,1) | 17 | 20,520 |
| (1,1,3) | 17 | 20,520 |
| (2,2,1) | 55 | 1,020 |
| (2,1,2) | 55 | 1,020 |

For (3,2,0), fix the column pair to {0,1}; translate the row triple independently to a representative. For (3,1,1), set chosen column and symbol to 0; remaining scaling acts on the row triple. For (1,1,3), likewise fix row and column to 0 and scale the symbol triple. For (2,2,1), fix the row pair {0,1} and the single symbol 0, so all 55 column pairs are tested. For (2,1,2), fix the same row pair and the single column 0, and test all 55 symbol pairs. These cover all placements without silently swapping an original symbol mask with something else.

Fix everything outside the union in each case. Every allowed cell's possible values are exactly the intersection of its row's and its column's missing value sets. The first implementation exhausts completions via exact cover on (cell, row-value, column-value) constraints. It gives a literal transversal for every square. The independent implementation instead fills whole rows with changing column masks and locates three distinct witnesses by direct transversal search and validated reuse of nearby witnesses. The latter checks 304,200 literal transversals in total; neither counts repeated completions across prescribed mask patterns as unique squares. A witness not fitting a particular affine template family does not imply a non-group square.

## 4. Hamming distance radius and exact minimum

Let T, T' be the removed and inserted triples; they are disjoint and each projection to two coordinates agrees as a set. These are the two halves of a Latin bitrade. The three pair-preserving bijections T→T' give, by comparing two at a time, three fixed-point-free permutations on T with product identity. They fix the row, column, and symbol, respectively. Their common orbits themselves give bitrades: in an orbit the three bijections have the same image, so the required pair projections are still preserved.

**No nonempty trade of volume at most seven.** A single changed row is impossible. For exactly two changed rows, each changed column swaps both symbols, and preservation of either row implies that the affected columns are invariant under translation by the nonzero difference of the row indices. Over prime order eleven this forces all columns and volume 22. By parastrophy the same holds for columns and symbols; every used line has at least two changed entries. Thus at volume at most seven the only possible row/column counts are three each, and volumes are 6 and 7. For volume 6 the support is a 6-cycle in the row–column bipartite graph. At any degree-two row or column the two entries swap; along the 6-cycle the change δ alternates sign while the row index advances by δ at each of the three column steps. This would require 3δ=0 modulo 11, impossible. For volume 7 the support is K3,3 minus two disjoint edges. Its unique degree-three row and column meet in a central edge. The degree-three row acts by a 3-cycle on its symbols, so a noncentral cell (r,c) is mapped to the old symbol of the central cell (r,c0). Its change δ=c0−c is nonzero. The other row r' at column c must undergo −δ there, since the column swaps. But the same row r' has just two affected cells, in columns c and c0, so its change at (r',c) must instead be c0−c=δ. Contradiction.

For a connected orbit with m entries, the cycle counts of the three permutations sum to at most m+2. To see this, take the connected bipartite map whose two vertex classes are the cycles of two permutations and whose edges are the m entries. The cyclic orders come from the permutations and the face permutation is their product (up to inversion), so the cycles of the third permutation are the faces. Euler characteristic is at most 2. Every used row, column and original symbol has at least one of the corresponding cycles. For a trade of volume m≤15 there cannot be two nonempty orbits, by the volume-eight preliminary bound. Thus the three used-line counts sum to at most m+2≤17, and one coordinate uses at most five lines. That gives the claimed Hamming radius immediately.

To find the **minimum nonzero distance**, assume first m≤10. Then the same argument forces a coordinate with at most four lines. Put it into rows (pure-coordinate support is preserved), and translate an unaffected column to column 0; one exists because each affected column has at least two changes. The four-row enumeration tests every such normalized patch and contains no nonidentity patch of distance ≤10. A second independently bounded column-major search tests just this distance≤10 case. For sharpness, take altered rows A=(0,1,2,4) as follows, leaving all other rows cyclic:

    0 1 2 4 6 5 10 7 8 9 3
    1 2 4 3 5 6  7 8 9 10 0
    2 3 6 5 4 7  8 9 10 0 1
    4 5 3 7 8 9  6 0 1 2 10

The differences are respectively 4,2,2,3 cells. This is a literal Latin square and the columns (0,1,3,6,4,5,8,10,7,9,2) are a checked transversal. It is non-group-isotopic: an order-eleven group is cyclic; having two distinct unaltered rows in a cyclic-group isotope forces the symbol bijection to conjugate a nonzero translation to a nonzero translation, hence to be affine, and then every row is a translate of the same column order. With fixed first column the only such square is C. The exact minimum also shows any trade of volume at most 21 is connected, though the present transversal theorem is not a radius-21 theorem.

## 5. Reproduction and boundaries

Read `RUNS.txt` for exact outputs and checked counts. Pure row prefixes: `node audit_rows_prefix.js 5`; alternative permutation masks: `node audit_rows_independent.js 3 INDEX` for indices 0–3 and `node audit_rows_independent.js 1 INDEX consecutive` for indices 4–5. The earlier four-row census and bounded distance audit are separate. Mixed completions: `node audit_mixed_exact.js`, and `node audit_mixed_independent.js 3 FAMILY` for any of the five rows in the table. `LatinStripAudit.lean` contains six small local Init arithmetic/scope checks; no enumeration or whole theorem is kernel-formalized. The official order-eleven problem remains open.
