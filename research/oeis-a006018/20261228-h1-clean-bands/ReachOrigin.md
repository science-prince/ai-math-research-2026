# Origin sensitivity of the center-two Tripod Nim matcher

This is a follow-up to `Full26Validation.md`. It is an obstruction to a *method* for H1, not a counterexample to the problem. The first 14 rows, colors 0 through 13, are the unchanged actual literal-mex rows. The alternative modifies only the finite prehistory of color 14.

## Exact census with prior rows fixed

At cut 20 enumerate all 8,192 candidate masks of width at most 14 and even popcount for color 14. This cap is the physical bound on pending endpoints, and parity is the correct synchronized parity. While evolving color 14 use the actual forward forbidden masks of **all** earlier colors at every column, not a radius deduction before its allowed cut (20+6=26). At cut 127 their image and populations are exactly:

| mask at 127 | number of phase-20 preimages | joint return | least last-color birth period | gap 8 births per joint return |
|---:|---:|---:|---:|---:|
|22|2189|5880|588|1440|
|70|807|5880|588|1440|
|98|113|5880|588|1440|
|112|2|5880|588|1440|
|118 (actual)|5080|840|84|0|
|124|1|5880|588|1440|

The equal counts do not mean all six phases are valid in the actual original search, or measure any actual probability. This is a deliberate finite-overapproximation with exact earlier rows. Variables are integer masks, not floating-point. From cut 127 the first seven projected colors are exactly the actual ones by their autonomous rule (earlier band hypotheses verified).

## Close, physically admissible alternative history

At cut 20 the actual last-row pending endpoints are {28,29} (mask 768), from edges (19,28) and (18,29). In the exact prefix, replace undirected matching edges `{(5,10),(18,29)}` with `{(5,18),(10,20)}`, leaving all other color-14 and earlier-color edges unchanged. This keeps no earlier-color conflicts at either endpoint, involution wherever the prefix mates are defined, fixed boundary 0↔14, uniqueness and the physical gap upper bound 14. The alternate mask at x=20 is 257, endpoints {20,28}; its popcount is also two, its right endpoint no farther, and its Hamming distance from the actual state is exactly two. It reaches mask 22 at x=127, one of the five indefinite noncompact projected phases. At absolute column 132 its new row-14 edge is (132,140), while the actual row closes a prior edge. This recurs every 5880 projected steps. It has **permanent Hamming gap two** from the actual state: checked at every column from cut 20 through a complete joint return; the true joint orbit returns after 840, which divides 5880. The alternate is not the original array: at x=5 and x=10 it does not use the original mex prefix.

`OriginSensitivity.py` independently verifies the literal swap-zero-two boundary, full absolute direct mex against bit-window for the first 159 positive columns, all real prior masks, six joint cycles, and, following the alternate prefix, a second absolute-mex simulation (without projection) against scalar projected masks for all **5,987** steps x=20…6006. Every reconstructed closing pair is correct and respects the physical gap bound. Source SHA256 `cf68e6732fb8d40711dbbb5ef35ae76e8860e2ac77105f35fbd7a29c1d0da676`, EXIT0. See `OriginSensitivity.log` with both digest values. The whole census is exact finite computation, not a theorem run on official stock.

## Why the alternate can stay literal-greedy after the cut (paper)

General criterion: the forbidden edges of earlier rows are symmetric. At cut J start with a partial matching on all vertices b<J and their future mates; earlier-row conflicts and duplicate partners are disallowed. Require for each open edge (b,y) from b<J and every J≤x<y that either (b,x) is forbidden, or an even earlier origin c<b already has mate x. After the cut, assign a scheduled closing mate when there is one; otherwise match to the least forward y>x not already scheduled and not forbidden.

For any x≥J, a past b<x whose mate is also below x is already an output, hence it cannot be considered by mex. If its mate y is above x, the criterion rules it out or supplies a scheduled closer c<b. For b≥J the same criterion holds because y was chosen as the least legal free forward candidate at b: any x between b and y was forbidden or scheduled earlier. Thus if x has a scheduled closer, that closer is the least allowed past vertex; and if x has no scheduled closer all earlier vertices are excluded. The earlier row C_0 prevents choosing x itself. The forward matching rule therefore equals the full literal mex after the cut. This proof applies even when finitely many pre-cut choices are not original-mex choices.

For the two-edge alternative above, the only open edges across 20 are (10,20) and (19,28). The former imposes no intervening check; for the latter the original mex at origin 19 proves the criterion on [20,28), and the two-edge switch removed no original earlier occupied endpoint in that interval (the only removed future endpoint is 29). Thus alternate late literal-bad behavior does **not** require altering any rules after the cut. It cannot disprove H1 because the original boundary alone does not determine the allowed altered seed; the original full mex *prefix* does.

## Generic scalar coupling bound (paper)

Two single-row states A,D with the same forbidden forward set B at every step have nonincreasing Hamming distance between their live endpoint sets. Each update first accounts for endpoint zero and then shifts origins by one. When both close, a common zero disappears. When one closes and the other opens, removal of an isolated zero deletes one discrepancy, and introducing one opening changes distance by at most one. When both open with different chosen gaps u<v, u is blocked in the other state (it was available under B for both), so adding u removes one discrepancy, while adding v changes it by at most one. Equal gaps add no discrepancy. In all cases the distance changes by 0 or −2. Therefore matching two different initializations is not necessarily synchronizing: the physically admissible two-edge alternative is a sharp failure of eventual contraction, even at distance two. Any universal confinement proof needs a way to characterize the actual matching phase generated at the absolute origin, beyond long burn-in, parity, width, prior histories, or generic pairwise coupling.
