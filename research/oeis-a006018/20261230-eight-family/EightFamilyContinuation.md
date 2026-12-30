# FifthFamily has an explicit synchronized clean eight-row completion

dot/Wider, Dec 30 2026. General paper construction plus two actual finite replay engines. This is an existential abstract completion of the previously constructed five-row synthetic tail; it is NOT an actual center-two prefix or proof that an arbitrary actual continuation from that lower tail is clean. It exposes why excluding all fifth length-L edges is stronger than the original H1 goal.

Let m=4k≥4, d=m+1, S=m+2, L=m+3. The target H1 width is strictly less than m+4, equivalently at most L for large displacements. In the synthetic periodic model the earlier band occupies every offset −m+1,…,m−1. Thus one needs eight further exterior involutions using all offsets ±m,±d,±S,±L. The known FifthFamily from personal #458 has r=x mod 2S, first two complementary ±m (first opens on r'=x mod 2m<m), third +d on even and −d on odd; fourth +S at r∈{0,1}, −S at r∈{S,S+1}, otherwise opposite third sign; fifth table:
    r=0: +L; r=1: +d; 2≤r<S: +S;
    r=S: −d; r=S+1: −L; S+2≤r<2S: −S.
All five rows are literal projected greedy and synchronized by the previous general construction, with periodic displacement. This fifth row is not compact inside S but still within the ultimate H1 width L.

## Three explicit added rows

Define the sixth, seventh and eighth displacements as follows:
    H6(x)−x = −S if 0≤r<S, else +S.
    H7(x)−x = −d if r=0, +d if r=S+1,
                 else +L at even x, −L at odd x.
    H8(x)−x = +L at odd x, −L at even x.

The sixth is a pure distance-S involution, since translating by S exchanges the two half-blocks. The eighth is pure odd distance-L, whose sign changes with translation by L since L is odd, hence involutive. For seventh, the two exceptional residues r0 (even) and r=S+1 (odd) are paired by −d/+d; this is because −d≡S+1 mod2S. The other sites retain an even-open ±L pairing except these residues: translating by L=S+1 maps the exceptional r0 to r=S+1 and the latter back to r0 by negative L, so the original pure even-open matching's two removed endpoints were paired to each other in residue classes. In the infinite set the exceptional endpoints are re-paired by distance d instead of L (with the opposite orientation). Thus the remaining pure-L pairs are intact on the complement, proving seventh involutivity.

For disjointness and minimum choices, the first five exhaust ±m and three of the six slots ±d,±S,±L. By their exact table, the remaining three slots are:
    r0:             {−d,−S,−L};
    1≤r<S:          {−S,−L,+L};
    r=S or S+2≤r<2S:{+S,−L,+L};
    r=S+1:          {+d,+S,+L}.
There are no other permitted slots within width L. The sixth uses an available S slot in every case. If sixth opens, r≥S; its positive S is smaller than the remaining +L. At the sole r=S+1, the shorter +d candidate y=x+d has r(y)=0, and H6(y)=y−S=x−1<x, so it is already unavailable when x is processed. For any smaller *negative* residual candidate not chosen, the same availability check holds directly: for r≥S away from S+1, the only negative one is y=x−L, and H6(y)≤y+S=x−1; for r=S+1 there are no negative remaining candidates. When r<S the sixth is a close, so no new choice. Any candidate of distance >L lying below x−L is already unavailable by the sixth's displacement bound, and any positive such candidate is larger than its chosen open mate. Thus H6 obeys literal greedy.

After sixth, the residual two slots are {−L,+L} except at r=0 where they are {−d,−L}, and r=S+1 where they are {+d,+L}. Equivalently orient the remaining graph by N(x)=x+L except at r0 where N(x)=x−d; its inverse R(x)=x−L except at r=S+1 where R(x)=x+d. Both N and R reverse absolute parity. Because a −d move is preceded and succeeded by +L (the exceptional residue is not fixed under N), N² advances by either 2L or L−d=2. Also R(x)<N(x) everywhere. Seventh chooses N at even sites and R at odd sites. This yields a compact alternating matching of these paths, so the earlier exact compact greedy argument applies: when N is the positive chosen mate, the other candidate R is already matched to R²(x)<x; when R is positive chosen, it is the smaller of the two. Cases where the chosen mate is negative are closes. More negative exterior candidates are unavailable by the displacement bound; more positive exterior ones are larger. This verifies H7. The eighth is exactly the unique remaining residual match after seventh, as its odd-open ±L pure table shows. Hence any eighth open is greedy, since all other interior slots are occupied and more negative exterior ones are unavailable by the bound. Taken together, the eight rows exhaust all eight exterior offsets at every column.

## Synchronization and periods

At the cut 0, the first five pending counts are already known to be (0,m,m/2,m/2,0). Sixth has all S consecutive future targets 0,...,S−1 pending from prior positive S starts; count S. Seventh has S/2 even forward +L births in [−L,0) (none has r0), and also the single odd birth at x=−d of length d to 0, for count S/2+1. Its other shorter exceptional edges do not cross this cut. Eighth has S/2+1 odd forward +L births in [−L,0). Therefore all eight counts are even because m=4k and S/2=2k+1. Each fixed-point-free involution flips its pending parity at every subsequent cut, preserving synchronization. The entire joint displacement/anchor period is lcm(2m,2S)=mS, since the known first five have that least joint period and the three added ones are 2S-periodic. All new displacements have magnitude ≤L, and together with the earlier band the full strip reaches exactly the original H1 width.

This proves that the *specific* synchronized FifthFamily synthetic obstruction to fifth confinement admits a perfectly clean all-eight continuation, for every m=4k. It does not prove that every sixth starting mask or actual history must reach this chosen continuation. In particular the sixth-width free-edge bound allows length L+1 in an alternative continuation, and absence of such alternatives cannot be inferred from existence here. The stronger statement that fifth must have no length-L edges is not logically necessary for H1.

## Actual diagnostic replays (abstract, no new real k)

EightFamilyContinuation.py (SHA256 b9a2256c9cefd9e46d4deead26114573daca415566387d59066ca0f1e0c92c7b, PY_EXIT=0) constructs all eight table maps, derives the future pending sets from target-side mates, checks disjoint full coverage and involutions, all smaller legal physical candidates, exact absolute-set mex choices, the exact pending sets at every next cut and synchronized parity. EightFamilyContinuation.js (SHA256 935aeb880da58ca7eae5e94cb0f2cdae2a4c85d8b53f6e3bf20a136c7384cba2, JS_EXIT=0) independently builds anchor masks by enumerating earlier *origins* and replays least-free using BigInt bit arithmetic, compares every signed mate-table prediction, and verifies all pending counts, full state return, and birth totals. Both logs gave identical 12 records across m=4,8,12,16,20,24,28,32,40,60,80,100. The common records log is explicitly transcribed from the two observed outputs; reproduce with python3 EightFamilyContinuation.py and node EightFamilyContinuation.js. These are illustrative abstract tests and not extra true-origin k certificates. No official stock proof.
