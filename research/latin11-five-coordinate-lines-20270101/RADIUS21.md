# A Hamming-radius 21 theorem for the cyclic Latin square of order eleven

**Research stage 24 (N77), not a solution of the full order-eleven target.** Let `C(r,c)=r+c mod 11`. Every order-eleven Latin square differing from `C` in at most **21 cells** has a transversal. The full [LeftToSolve target](https://lefttosolve.com/p/LatinSquare.latinSquareOrder11Transversal) is not settled here. The related sources and exact official target status at the earlier pinned revision are in [the stage-23 README](README.md). These are local enumeration / certificate results; neither the whole finite search nor the official target is formalized in Lean.

## 1. From bitrades to an exhaustive finite set of signatures

Take the cells removed from the cyclic square and the triples inserted in the new square. Their row–column, row–symbol and column–symbol projections agree as sets. The three associated pair-preserving bijections give permutations preserving one coordinate each, with product identity. Their common orbits are again trades. The small-trade proof in the stage-23 README and the separate small-shell replay here give **minimum nonzero trade volume 11**. Thus a trade of volume at most 21 has exactly one component.

For a connected trade of volume `m`, the sum of the three permutation cycle counts is at most `m+2` by Euler characteristic of the associated bipartite map. Each used row, column and original-symbol class has at least one cycle, and at least two moved entries. After sorting the three projection sizes as `r ≤ c ≤ s`, it follows that `r+c+s ≤ m+2` and `s ≤ floor(m/2)`. The coordinate permutation is valid here: we act on both halves of a bitrade using the signed triples `(r,c,-s)` and then reinterpret the third coordinate with the negative sign; the cyclic equation is `r+c-s=0`. This is **not** an arbitrary permutation of selected original-symbol lines in a mixed mask.

If one projection has size at most five, stage 23 applies. This covers all volumes at most 15. The remaining signatures at volumes 16–21 are exactly the finite groups below.

| Volume | Signatures with all projections ≥6 | Explicit normalized tables in the fixed-mask run | Of those, tables with an untouched affine cyclic transversal |
|---:|---:|---:|---:|
| 16 | 1 | 36 | 36 |
| 17 | 2 | 209 | 209 |
| 18 | 4 | 939 | 939 |
| 19 | 7 | 3,103 | 3,103 |
| 20 | 11 | 10,253 | 10,251 |
| 21 | 14 + 1 covered separately below | 37,373 | 37,371 |

Normalization selects one affine representative for the active row set and one cyclic-translation representative for the active column set. The output counts are counts under this normalization, not full parastrophy classes. The independent row-cycle route instead normalizes a least-degree row mask by a column shift; it agrees with the fixed-mask census on all 14 signatures from volume 16 through 19, including degree multisets and case counts. A further row-matching implementation uses the largest least-degree row and a different shift representative; it completed all cases up to 18 and six of seven volume-19 signatures. That latter run timed out on its last signature, which the other two methods completed.

## 2. Fixed-mask proof and literal witnesses

Given the active row set `A` and column set `B`, all cells outside `A×B` are fixed. For each `a∈A`, its row in the box must permute exactly the old symbol set `a+B`. At each actual column `c∈B`, the new entries must come from exactly `A+c`. Generate every allowed row permutation by a perfect matching on its known columns: mapping `c↦d∈B` gives new value `a+d`, and is possible exactly when `a+d-c∈A`. Imposing no duplicate source row in each column (including at fixed cells) ensures the partial rows can still be completed to columns. Reject only volume / active-symbol bounds, absent row choices, and the necessary rule that every used column or symbol is used at least twice. At each surviving full leaf literally recompute all rows, columns and projection sizes, then search for an untouched affine cyclic transversal. If none survives, search the actual Latin square, not just a cyclic template.

The normal affine witnesses have column positions `dr+b` with `d=1,…,9`; both columns and old symbols are distinct. At volume 20 exactly two of the explicit searched tables hit all 99 such affine templates (projection signature 6,7,7). Two more do so among the explicitly enumerated volume-21 tables. Each has a literal transversal anyway. For example, the first volume-20 witness has columns `[0,8,1,4,7,2,5,3,9,10,6]`; the full patch is included in the Lean file. No claim is made that this is the first failure of an affine-only approach in every smaller-projection family.

## 3. The last signature (7,8,8)

Orient it as 8 active rows, 7 active columns, and 8 active symbol classes. There are two affine row-set representatives and 30 cyclic-translation column sets. As the volume is 21 across 8 moved rows and each has at least 2 changes, a row of degree 2 exists. The split anchors the first row of degree 2 in a fixed row order, and otherwise searches all completions of that anchor.

The Euler bound is tight: `8+7+8=21+2`. All 23 active line permutations must consequently have exactly one nonidentity cycle. Their counts are visible directly in the search. The row permutation maps `c↦d` as above; the column permutation maps a chosen physical row to its source row at that column; the symbol permutation maps the source row of an inserted symbol `s` to the physical row receiving it. These are the row/column/symbol permutations from the bitrade identity, up to inversion. In a partial injection with `u` already closed nontrivial cycles and any still-open moved edges, another cycle is necessary. Once its one allowed cycle is closed with no open edges, a line cannot accept any further move. These restrictions only exclude branches that cannot be a connected trade with this signature.

Each early transversal cut supplies a fixed untouched cyclic transversal for all completions under the prefix. The program enumerates all 37,851 additive transversals of `C` from one cell per row, tracking distinct columns and symbols. Its per-mask template bank may retain only a subset; this is only an optimization, not an assumption of completeness of the bank. A template is valid for a prefix iff it avoids all assigned changed cells and all possibly changed cells in the **unassigned** rows of the box. Then every compatible completed square agrees with `C` on that template. A second valid cut uses that each remaining moved cell can hit only one new intercept at any fixed slope. If fewer cells than still-missing intercepts remain, every completion keeps some affine transversal. Both cuts may fail to spot a witness, but they never discard a branch with no guaranteed witness.

The reoriented audit finished **3,216,461 nodes**, including **556,688 cycle obstructions**, **1,331,219 witness prefixes**, and one intercept-budget cut. It reached **no unresolved complete leaf**. A second complete implementation orientation kept the 7 rows and 8 columns instead of reorienting or degree-two anchoring; it finished 11,214,148 nodes with 2,676,511 cycle obstructions, 3,143,117 witness prefixes, five intercept-budget cuts and no unresolved leaf. This last group is certified by prefixes, so the table does not report a total normalized count for it. The entire Hamming ball of radius 21 is now covered.

## 4. Disconnected volumes 22 to 24

A disconnected trade in this range must have two components, each with volume at least 11. Independent small-shell matching reports no volume 13, exactly one full signed-affine orbit at volume 11 (7,260 actual placements), and two orbits at 12 (7,260 and 3,630 placements). It is safe to generate placements from all row/column/symbol permutations in signed coordinates, nonzero common scaling, and translations with sum zero. The mate is carried along as inserted triples. Any disjoint pair of removed cell sets may be composed: pair projections in a Latin square are injective, hence the two trades replace disjoint cells and preserve their row and column multisets separately.

Fix the first component to an orbit representative and move the second through **all** actual placements in its volume catalogue. This covers every disjoint pair up to a common signed-affine transformation. The global counts below weight by first-component orbit size and divide by two only for equal component volumes. These are counts proved by symmetry, not by explicitly visiting millions of placements.

| Components | Normalized compatible pairs with literal transversals | Global disjoint pairs |
|---|---:|---:|
| 11+11 at volume 22 | 2,688 | 9,757,440 |
| 11+12 at volume 23 | 3,763 | 27,319,380 |
| 12+12 at volume 24 | 7,074 | 19,335,195 |

At 11+12, two normalized compatible pairs hit all 99 affine templates; each has a verified actual transversal. One representative is checked in Lean. This closes the **disconnected portions only** of these shells. It says nothing about their remaining connected cases.

## 5. Audit reproduction

- `node audit_shell_fixed_mask.js 20` is the full literal volume-20 enumeration. For volume 21, pass one of `6,6`, `6,7`, `6,8`, or `7,7` as the second argument to reproduce the 14 groups in the table. A single run with an 85-second bound finished those 14 reported signatures but timed out during `7,8`; that is why the last group uses a different proof.
- `node audit_shell_row_cycles.js 16` through 19 gives the first independent census. `node audit_shell_row_matching.js 18` is a second independent implementation for a smaller shell, not a full frontier substitute.
- `node audit_last_signature_prefix.js 21 8 7 8` finishes the final signature, with degree-two anchoring, exact cycle pruning, and fixed cyclic prefix witnesses. Run `node audit_last_signature_prefix_alternate.js 21 7,8 fast` for the independently oriented replay.
- `node audit_disjoint_components.js 8 9 10 11 12 13` performs the small catalogue and disconnected checks. `lean LatinAffineExceptions.lean` checks two volume-20 squares, two volume-21 squares and one volume-23 disconnected square for literal Latinity, distance, a genuine transversal, and hitting all 99 cyclic affine templates. It also verifies the affine cyclic family and the generic affine persistence lemma. The five concrete audits depend only on `propext` and `Quot.sound`; the affine family and persistence lemma have no axioms. Lean pin: 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- See `RUNS_RADIUS21.txt` for raw output and exit distinctions. No CircleCI, Colab, official checker or official PR was used.
