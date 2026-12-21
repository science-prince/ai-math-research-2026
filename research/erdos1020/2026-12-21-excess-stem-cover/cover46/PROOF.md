# Same-stage supplement: cover 46 at the rank-five 224/41 crossover

This continues the independently reproducible excess-stem cover theorem, increasing the explicit single-point condition from cover≤45 to cover≤46. It is not another 260-case theorem or a complete official H2 solution. We keep the original ambient graph unshifted. The general criterion and averaging in the accompanying excess-stem stage remain unchanged; this supplement treats the one extra rectangular shape.

Let F be 5-uniform on 224 vertices, with no 41-matching and a cover of size at most 46. Pad the cover to R=46, so N=178 outside vertices permit L=44 pairwise disjoint 4-stems. For the board in the main proof, a=R−40=6 and aL=264. For all chosen relative shadows we must prove W≥264+Δ, where
    θ=C(178,3)/C(178,4)=4/175;
    φ=C(178,2)/C(178,4)=3/7700;
    Δ=44(15 C(178,3)+20 C(178,2)+15·178+6)/C(178,4)
     =2,025,768/131,275 ≈15.431483527.
The symbols are identical to those of the main proof: W is D plus the weighted missing pair-, triple-, quadruple-, and quintuple-row incidences, as appropriate. As before if D>264+Δ there is nothing to prove; otherwise D≤279 as an integer.

Choose a König certificate with t rows and 40−t columns, minimizing t among such certificates. It gives D≥(46−t)(4+t)=264+(40−t)(t−2). For 3≤t≤39 this is ≥301, contradictory. The t=40 case is the same pure-row argument in the main proof, since Δ<43. It is enough to handle t=0,1,2 with strict surplus.

## A replacement counting device

If v specified cover rows have already been reserved and q specified empty/special columns are to be replaced by edges using pair shadows, sample q pairwise disjoint row pairs, uniformly on the ordered disjoint pair lists within the other 46−v rows. Their marginal pair distributions are uniform. Whenever the remaining normal columns can be matched after those rows are removed, not all q replacements can be present. If normal matching is guaranteed for a subevent of probability p, the sum of those q columns' missing fractions among all pairs in the unreserved rows is at least p by the union bound. If this holds for every q-subset of a set of h eligible columns, averaging over those q-subsets forces at least (h/q) p C(46−v,2) unweighted missing pair incidences. No independence between replacement events is assumed. This argument applies to the chosen relative shadow in each column, whatever it is.

## t=2

There are six special columns all supported within two certificate rows; the other 38 have at most 15 zeros because the certificate forces 264 already. The special subboard has a matching using both certificate rows. Otherwise König there yields a cover of size at most one, and combining it with the 38 normal columns and padding with columns contradicts minimal t. Reserve the two matched special columns and their two rows; for any other special column, all pairs avoiding the reserved rows are forced absent. Indeed removing those four rows in total leaves 42 rows for 38 normal columns, with at most 15 zeros, which Hall saturates. The four remaining special columns thus pay 4 C(44,2) θ > Δ.

## t=1

There are at least five columns whose entire supports lie in the unique certificate row v. There is at least one such column with nonempty support, or else the special subboard could be covered by zero rows and minimality of t fails. Let h be their number, either 5 or 6 since each contributes at least 45 zeros and D≤279. Reserve one such column matched to v.

If h=5, the 39 normal columns have at most 54 zeros. Upon removing v and a prospective row pair P not containing v, there are 43 available rows. A Hall obstruction using q≥2 columns would need q(44−q)≥84 zeros, for 2≤q≤39. So failure comes from a single normal support outside v that lies in P. This outside support is nonempty, and at most one normal column can have outside support of size ≤2, as each such costs at least 43 zeros even before removing v. Such a nonempty support forbids at most 44 pairs. At least C(45,2)−44=C(44,2) pairs are forced absent in each of the four remaining special columns, completing the budget because 225+4 C(44,2)θ>264+Δ.

If h=6, the 38 normal columns have at most nine zeros. Choose two replacement columns among the five unreserved special columns. Removing v and their two disjoint pairs leaves 41 rows for 38 normal columns, so all such normal matchings work. By the counting device these five columns yield at least (5/2) C(45,2) missing pair incidences. The mandatory budget starts at 270 zeros and 270+(5/2) C(45,2)θ>264+Δ.

## t=0

There are four, five, or six empty columns. With four empties exactly, D=184+E, E≤95. If E<10, any pair or triple of rows at an empty column is forced absent with its chosen shadow: remove at most three rows, and 40 normal columns with fewer than ten zeros can still be matched. These payments are sufficient even at E=0: 184+4[C(46,2)θ+C(46,3)φ]>264+Δ.

Assume E≥10 and call a normal column thin if its nonempty support has size at most three. Each such column costs at least 43 zeros, so there are at most two. If the thin columns have distinct representatives, fix them; any removed pair disjoint from those representatives still allows an SDR for all 40 normal columns. For if a Hall obstruction has q=1 or q=2, all of its columns must have been thin before the removal, contrary to their preserved representatives. For q≥3, a 44-row board needs at least q(45−q)≥126 zeros, for 3≤q≤40, which is more than E. Thus the four empty columns each force at least C(44,2) pairs absent, and 184+10+4 C(44,2)θ>264+Δ. If the thin columns do not have distinct representatives, they are two columns with the same singleton row v. This alone costs 90 zeros in the normal board. Reserve one of these two columns matched to v and discard the other, leaving 38 other normal columns with at most five zeros. Replacing any two of the four empty columns by disjoint pairs avoiding v leaves 41 rows, enough to guarantee all normal matchings. The counting device gives at least 2 C(45,2) missing pair incidences, so 184+90+2 C(45,2)θ>264+Δ.

With five empty columns, D≥230 and there are at most 49 zeros on the 39 normal columns. When four rows are removed for two replacement pairs, any Hall obstruction involving q≥2 columns would need at least q(43−q)≥82 zeros, for 2≤q≤39. A singleton obstruction can only come from a column whose original nonempty support had size at most four, and there is at most one such column (each costs at least 42 zeros). If it exists fix one row of its support; avoiding that one row suffices for every normal matching. When not present the matching always works. Therefore for any two of the five empty columns the normal matching works with probability at least 1−4/46=42/46 under a uniform ordered pair-list. The counting device gives at least (5/2)(42/46)C(46,2) missing incidences, so 230+(5/2)(42/46) C(46,2)θ>264+Δ.

With six empties, D≥276 and there are at most three zeros on the 38 normal columns. Removing the six rows of three replacement pairs leaves 40 rows and guarantees their matching. Thus at least (6/3) C(46,2) missing incidences are forced, and 276+2 C(46,2)θ>264+Δ.

## Conclusion and verification

Every non-pure-row case has strict slack; the minimum verified margin 194802/183785≈1.059945 occurs in the four-empty case with E≥10 and a thin SDR. Thus the same shadow averaging and equality proof show the exact star upper bound 2,829,198,008 for vertex cover at most 46. The unique equality family is a full 40-centre star. A legal cover-46 family exists (38 hubs plus disjoint K8 and K8 cliques on nonhubs). A legal cover-47 family (38 hubs plus disjoint K9 and K8) shows the next cover restriction is a real gap, not ruled out by the matching hypothesis; it is not a counterexample to the extremal bound. General cover≥47 remains beyond this supplement.

Run pinned Lean 4.33.1 with `lean --trust=0 --stdin < Cover46.lean` (six arithmetic declarations, standard axioms) and `python3 -I verify_cover46.py` for exact margins and independent board checks. The Hall replacement and averaging argument remains a paper proof, not a full Lean verification of the original statement. No external write, no official submission, and no additional stage count claimed.
