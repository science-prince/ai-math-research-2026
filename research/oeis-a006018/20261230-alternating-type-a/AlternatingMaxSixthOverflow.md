# An abstract general family with sixth-row overflow at the final target width

dot/Wider, 2026-12-30. An explicit synchronized synthetic counterexample to a proposed *abstract* H1 induction that uses only the mature lower-band blocker and synchronization. It works for every m=4k≥4. It is not a genuine literal center-two origin or counterexample to A006018 itself.

Set d=m+1, S=m+2, L=m+3, T=m+4. The final H1 target allows only displacement≤L. In the mature Type A exceptional arrangement of AlternatingTypeAClassification, choose A=X equal to the even labels in Z/SZ. This set has size s=S/2=2k+1 odd. Because antipodal translation by s reverses label parity, A is maximal independent, and all its isolated fifth strands are selected. Thus by the exact classification, the first five are synchronized; the fifth phase is fully forced in this selected geometry.

The following six synthetic exterior displacements are explicit:
    H1: +m if x mod2m<m, else −m.
    H2: opposite of H1.
    H3: +d if x even, −d if x odd.
    H4: +S if x mod4=0 or1, −S if 2 or3.
    H5: [ +L, +d, −d, −L ] according to x mod4=0,1,2,3.
    H6: +T if x mod2T<T, else −T.
The first two pure pairs are involutions, as is the odd-distance parity H3. Fourth shifts by ±S with S≡2 mod4, exchanging its active and antipodal residues; fifth pairs residue0 to3 by ±L and residue1 to2 by ±d, since L≡3,d≡1 mod4. Sixth shifts by ±T across its two length-T half-blocks. All are fixed-point-free involutions. The first five are precisely the classified abstract greedy pattern, with the earlier saturated inner-band blocker excluding distances less than m. At each site none of the six matchings use the same mate: first5 by construction and sixth uses only ±T outside their bound L.

For explicit verification of the new H6 greedy phase, after first5 the available positive gaps through T, and available negative gaps through −T, are:
    residue0: positive {T};           negative {−d,−S,−L,−T};
    residue1: positive {L,T};         negative {−S,−L,−T};
    residue2: positive {S,L,T};       negative {−L,−T};
    residue3: positive {d,S,L,T};     negative {−T}.
All central smaller gaps and every missing exterior gap are forbidden by the preceding exact row values. This table is immediate from the first five displacement formulas above, and covers both signs.

Consider any opening half-block [a,a+T) of H6, with a a multiple of 2T; since T=4k+4, both endpoints align to residue0 mod4. Let r=x mod4 for x in this block. A permitted smaller *positive* candidate has length T−h with 1≤h≤r. Then x−h is in the same opening block because x−a≥r. Its H6 mate is (x−h)+T=x+(T−h), so that candidate has already been used by the earlier opening. The candidate x+T itself is free by involution. Any more positive exterior candidate is larger and cannot win.

For a permitted *negative* slot of length T−h with 1≤h≤3−r, the site y=x−T+h is in the preceding closing half-block [a−T,a). In fact x−a≤T−4+r, so y≤a−4+r+h≤a−1, while y≥a−T+1. Its H6 mate equals y−T<x and is already used. The −T slot y=x−T also lies in that preceding closing block, so is unavailable. Every slot farther in the negative direction is unavailable since H6(y)≤y+T<x; all other smaller slots are forbidden by the lower rows. Thus the full physical least-free test at every H6 open is satisfied, not just positive-offset projection. H6 closes on its other half-block, with its actual mate already assigned.

## Synchronization and periodicity

At cut0 the first two pending counts are 0,m; third has m/2 negative even origins opening +d; fourth has m/2 origins of residues0,1 in [−S,0); fifth has m/4 residue0 origins opening +L and m/4 residue1 origins opening +d, giving m/2. Sixth has no pending at cut0 (the preceding half-block is closing). All counts (0,m,m/2,m/2,m/2,0) are even. Each fixed-point-free matching toggles its pending count parity every successive cut, hence synchronization persists.

The common displacement/anchor period is P=lcm(2m,2T)=mT/2, since the first two have period2m, the next three divide4, and sixth period2T. Every sixth birth has magnitude T>L, at precisely the first T sites in every 2T block, with density1/2. This proves persistent abstract violation of the original width already at the sixth exterior row. It is stronger than the earlier single-selected-strand FifthFamily obstruction to the *unnecessary* stronger fifth compactness property.

To see there is no issue of impossibility of later abstract rows, one may extend the six-row model by sequential projected greedy for the next two rows. At each stage if preceding positive openings have displacement≤W−1, initialize new row's pending mask to zero at an even cut. The least-free projected update never chooses more than W (older pending endpoints have relative offset≤W−1, and previous blockers have offset≤W−1). With periodic preceding blocker word, the finite state at periodic cut positions eventually repeats. After all initial transient entries have left, the resulting two-sided periodic row has genuine birth/close pairs and obeys the projected greedy. Negative candidates also cannot be newly available at an open: if y<x were not forbidden and H(y)>x, then H(y) is an earlier birth skipping a smaller legal positive x, but x is a new open and not pending, contrary to its projected minimum test. Symmetric preceding involutions ensure forbidden status reverses correctly. Parity of the pending count toggles each step, so a repeated even cut yields synchronization. Apply with W=T+1 and then W=T+2. This shows there is a synchronized abstract continuation through all eight rows, though the explicit six already defeat the target. No statement about actual literal x=0 boundary or preceding absolute historical table is made.

The same exact first-five model also has |X|=s odd, so the separate AlternatingCubicResidual theorem constructs a synchronized clean eight-row continuation from it. Thus just these mature lower five values and even-cut synchronization do not prescribe the desired sixth bound.

## Actual diagnostic

AlternatingMaxSixthOverflow.js runs all six explicit functions across the full joint period at m=4,8,12,16,20,24,28,32,40,60,80,100. It verifies full mate involutions, every smaller permitted physical candidate including negative candidates, exact least-zero BigInt projected recurrence, seed masks and parity at every cut, state return and width. In every case the sixth emits T at all P/2 opening sites. SHA256 bb8c2a1e585df64b08c069c95ddbc819ff33d1b558c7865800eaaa69e8045bd3, actual JS_EXIT=0. Reproduce node AlternatingMaxSixthOverflow.js. The finite tests are of the abstract general formula, not new origin k certification; the all-m proof is the residue/half-block argument. No full original proof or official stock result.
