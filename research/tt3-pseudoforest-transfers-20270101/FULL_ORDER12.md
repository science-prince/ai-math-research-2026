# Exact integral TT3 packing minimum at order twelve

**Theorem (fixed order only).** The minimum, over all tournaments on twelve vertices, of the maximum number of arc-disjoint transitive triples is **18**. This is a computer-assisted finite result for this one order, not a proof for arbitrary order, not a Lean or official stock acceptance, and not a priority claim.

## Lower bound for every twelve-vertex tournament

Let `T` be any order-twelve tournament. The average outdegree is `11/2`, so there is a vertex `x` of outdegree at most `5`. Remove three other vertices, choosing outneighbours of `x` first and filling arbitrarily if fewer than three are available. The induced nine-vertex core `U` contains `x` with outdegree at most two. If `U` is strong, its minimum semidegree (minimum of all in- and outdegrees) is therefore 1 or 2. Otherwise it is among the already resolved nonstrong cores. In either case all such cores and all three added-vertex orientations were verified by the exact certificates described below.

The core certificate supplies a packing by 15 TT3 after adding the first two vertices, with a leave on ten active vertices of degree two and one isolated point, for every two-root attachment. It covers both possibilities for the arc between the two attachments and all `512·513/2 = 131,328` unordered pairs of their sign masks to the nine-core (swapping attachment names is harmless). Its leave has the property that after any orientation of the third attachment, the old leave edges forming TT3 with it contain a matching of size at least 3. The three old matching edges are disjoint in vertices, so their new TT3s use separate third-root edges. They are also arc-disjoint from the 15 old triples. Thus T admits 18.

Here is the leave test independently used in replay. Given the orientation from the third root, the old edges that do **not** form a TT3 with it are precisely those in the corresponding directed cut (the ones completing a 3-cycle). If deleting at most two old vertices leaves no directed path on three vertices, the remaining old arcs can all be put in one directed cut, leaving a matching of size at most two. Conversely, if some root orientation leaves usable edges with matching of size at most two, its usable graph has maximum degree two. Each odd cycle component is a whole component of the old 2-factor; changing signs within it to delete a cycle edge does not increase its matching number, and makes it a path. After doing this the usable graph is bipartite with matching number at most two. König's theorem provides a vertex cover of size at most two, outside of which all old arcs are in one directed cut. This certifies that the robust condition is exactly absence of a two-vertex transversal of the directed three-vertex paths, and justifies the direct replay test.

## Exhaustive coverage and independent validation

- **Nonstrong:** [the prior proof and raw audit](https://github.com/science-prince/ai-math-research-2026/blob/c4a165611a8a0746da4b5a34c9473f7da70a9df6/research/tt3-pseudoforest-transfers-20270101/NON_4_STRONG_ORDER12.md) covers all 13,403 nonstrong nine-core isomorphism classes, or 6,747 representatives under reversal. It did not assume the strong cases settled here.
- **Strong, minimum semidegree 1:** all **39,573** reversal representatives verified, in 9 disjoint successful stripes; 6,228,657 positive geometries, 43,414,955 cycle visits.
- **Strong, minimum semidegree 2:** all **45,365** reversal representatives verified, in 10 disjoint successful stripes; 6,713,236 positive geometries, 74,529,769 cycle visits.
- **Excluded by the deletion proof, not by assertion:** strong minimum semidegree 3 or 4 contributes 5,459 reversal representatives, none of which is needed. Reversal preserves the TT3 property and permutes the attachment orientations, so the checked representatives suffice.
- Independent enumeration via Burnside orbit counts (including reversal) and separate semidegree-threshold counting agrees with the canonical one-vertex extension generator at every relevant stratum. See [the method and counts](STRONG_NINE_ROUTE.md) and [the census receipt](independent-census.actual.log).
- The independent literal Python checker reconstructs old arc use, directed 2-path transversals and all first-two mask rectangles from emitted triples; it does not use the production bit-profile routines. In addition to 21 previous controls (3,007 packs and 2,757,888 mask pairs), it replays 20 distinct endpoint/late-stripe controls including the last index of both strata (3,079 packs and 2,626,560 mask pairs). These are independent controls, not a claim of a full independent run. The full run is the production enumerator plus the coverage and independent census checks.

All 19 raw stripe logs ended `ACTUAL_EXIT=0`. The [strict coverage reconciler receipt](full-order12-coverage.actual.log) rejects missing, duplicated, overlapping or failing stripes and proves both required index ranges are exhausted. Both strong strata total 84,938 representatives and zero failures; with the prior nonstrong run, 91,685 representative cores suffice.

## Sharpness

Take three groups of four with cross arcs oriented cyclically and arbitrary internal orientations. A triangle using one vertex from each group is directed cyclic, never TT3. Every TT3 must therefore use at least one within-group arc, and there are exactly `3·binom(4,2)=18` such arcs. Each can occur in at most one member of an arc-disjoint packing. The lower bound above and this upper bound prove the stated exact extremal value.

## Reproduction

From this directory:
```sh
sha256sum -c order12-sha256.txt
python3 -I verify_stripes.py --require both s[12]-*.actual.log
node independent_census.js
node audit_strong9.js slice 2 43200 45365
node generate_literal_trace.js 1:16799 1:19199 1:19200 1:27555 1:33599 1:33600 1:38400 1:39572 2:0 2:4799 2:9600 2:14400 2:19200 2:24000 2:28800 2:33600 2:38400 2:43200 2:45190 2:45364 | python3 -I replay_literal.py -
```
The full set of production stripe arguments is printed by the reconciler; these runs were serial and resumable. The enumerator's raw logs carry per-stripe digests. The additional literal replay has separately retained raw output. `order12-sha256.txt` also binds the production generator, independent census, reconciler, and independent literal replay sources.

For credit, [Prior work](PRIOR_WORK.md) distinguishes Yuster's problem and cyclic upper construction, Kirtchakov's small-order work, Zijian Zeng's prior exact ordinary order-eleven result (independently reproduced in this project), and wispiANt's exact **fractional** value. This completed order-twelve computation does not assert first priority, prove order thirteen, or settle the all-order conjecture.
