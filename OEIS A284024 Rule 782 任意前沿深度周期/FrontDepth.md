# Arbitrary-depth eventual periodicity of Rule 782 moving front

## Scope, source, and exact target
This is a paper-level structural theorem for the actual singleton-origin Rule 782 cellular automaton in OEIS A284024, not a proof of the remaining registered center guard.

Official main sources inspected 2026-12-30:
- `statements/oeis-a284024.lean`, blob `8024ded0bc5211126ff1a2baf6cbb1d0ad63b447`.
- `reductions/oeis-a284024.R1.lean`, blob `217cc0d32a569944d9ec6f302bb86b218adddb15`. The existing @qu1r0ra / @thehalvo / @NOELOO6 work proves reflection, swap, finite propagation, checkerboard pairing, origin, safe axis, and a **specific moving-border certificate** (the namespace Rule782 has bandRow, bandCert, inv_step and good, lines 243–361). The original conjecture is Chai Wah Wu's and formalization @clementtrecourt's; those attributions are retained. We use its elementary symmetry/support facts, not claim them as new.
- `reductions/oeis-a284024.R2.H3.R2.lean`, blob `04b004655329b24d8dd5d24dd931194268815430`, @qtyan0721 with the cited earlier contributions. Remaining leaf `oeis-a284024.R2.H3.R2.H2` is the uniform even-time guard: for t≥28 even, if c(t,4,4)=c(t,5,3), then c(t,4,4)+c(t,6,2)+c(t,5,1)≤1, where bits are integers. H1 is already proved on main and not redone here.

The new conclusion below is universal over **each arbitrary fixed depth**, but it does not prove any uniform period for a fixed spatial coordinate. A site (x,y) at fixed x has moving depth d=t−x growing with t.

## 1. Exact moving coordinates
Write c(t,x,y)∈{0,1} for the actual Rule 782 evolution from the origin. The update function for center C and four neighbors is R(C;E,W,N,S): output C if E+W+N+S=0, output 1 if the sum is 1 or 4, and output 0 otherwise. Since the all-zero neighborhood stays 0, induction gives c(t,x,y)=0 outside the Manhattan diamond |x|+|y|≤t. Reflection and coordinate-swap symmetries follow by equivariance and the symmetric initial state. The existing official lemmas Rule782.cell_outside, cell_neg_i, cell_neg_j, cell_swap and Rule782Core.origin establish exactly these facts.

For integers d≥0, t≥d and y≥0 put
```text
F_t(d,y):=c(t,t-d,y).
```
Extend by reflection in y, and define F_t(d,y)=0 for d<0 or |y|>d. In expressions with a nonnegative depth d' we only evaluate times t≥d'. The extension to negative depths is exactly the zero exterior whenever those expressions occur in the recurrence.

For every t≥d≥0 and y≥0, the target x=t+1−d≥1 has left neighbor at t of depth d, center and two vertical neighbors of depth d−1, and right neighbor of depth d−2. Therefore
```text
F_{t+1}(d,y)=R(F_t(d-1,y);F_t(d-2,y),F_t(d,y),F_t(d-1,y+1),F_t(d-1,y-1)).
(1)
```
This is an equality in the actual orbit; the depth-zero extension, axis reflection and all support omissions are justified by the original propagation bound. No arbitrary exterior is supplied.

The initial row at t=d is exact without any separate CA simulation:
```text
F_d(d,0)=1,   F_d(d,y)=F_d(d-y,0)   (1≤y≤d).
(2)
```
Indeed c(d,0,y)=c(d,y,0) by swapping, and d−y is a strictly smaller depth. The center is always one (already official). Thus (1),(2) uniquely construct every stream by induction in d and time at that depth. Conversely they cover every site in the nonnegative quadrant at every time, since any possibly nonzero site has 0≤x≤t and d=t−x, 0≤y≤d; reflection extends to the other quadrants.

The checkerboard pairing also gives a useful redundant identity: when d−y is odd and t>d,
```text
F_t(d,y)=F_{t-1}(d-1,y).
(3)
```
The target x=t−d has (t−1)−x−y=d−y−1 even, so the previous time's physical cell is unchanged. We do not need (3) in the periodicity proof.

## 2. Arbitrary fixed moving depth: eventual powers of two, explicit bounds
For every integer D≥0 there is a common positive period P_D dividing 2^D and a time T_D≤2^D (for D=0 one may take T_0=0) such that for every 0≤d≤D, every y, every t≥T_D,
```text
F_{t+P_D}(d,y)=F_t(d,y).
(4)
```
In particular the entire moving front cap within D columns of x=t, including all its possible vertical sites, is eventually periodic in t. The same is true at all four axial fronts by symmetry. The statement does not assert spatial periodicity in the whole Manhattan boundary, a uniform period as D→∞, or eventual stabilization of any fixed central patch.

Proof. At depth zero only y=0 is possibly nonzero; (1) makes it the unchanged bit 1, hence period one from t=0. Suppose all lower depths already agree after a shift by P, where P is a power of two, starting at some T. Put T'=max(T,d). For every y with 0≤y≤d, equation (1) updates the current same-depth bit W=F_t(d,y) by a unary Boolean map f_{t,y}: {0,1}→{0,1} driven solely by bits of lower depths. The map is P-periodic for t≥T'. Every function on two elements is a constant, identity, or transposition. The explicit Rule 782 table, with r=E+N+S and C the center, is:
- r=0: W↦C∨W (identity or constant 1).
- r=1: W↦1−W (transposition).
- r=2: constant 0.
- r=3: identity.
Compose exactly one driver cycle, from T' through T'+P−1, to obtain a unary monodromy map M_y for this phase. Because input phases repeat, the same M_y is applied after every P steps. A constant reaches its fixed point after one application, the identity is already fixed, and the transposition has order two. Consequently at times T'+P and T'+3P, every bit has the same value. The drivers also agree at these phases. Applying (1) simultaneously to the equal depth rows yields equality at all subsequent times shifted by 2P. Equality outside |y|≤d follows from support. Lower depths already have period dividing P, hence also 2P.

For explicit bounds use possibly nonminimal common choices P_0=1, T_0=0 and P_d=2P_{d−1}, T_d=max(d,T_{d−1})+P_{d−1}. At d=1, T_1=2 and P_1=2. For d≥2, 2^{d−1}≥d, so induction gives T_d=P_d=2^d. This proves (4). The phrase "dividing 2^D" allows a smaller period if known; the construction itself takes exactly 2^D. Every least eventual period divides this choice, by the standard gcd argument on sufficiently late periodic tails: two positive eventual periods have their gcd as an eventual period (extend the sufficiently late tail to a two-sided periodic word using either period).

## 3. Exact Pascal lower period at the leading diamond
On x,y≥0 with x+y=t, the center and two outward neighbors at time t−1 are outside the support. Only the two inward neighbors (when their coordinates are nonnegative; at an axis exactly one is inside) can be alive. R then gives exclusive OR of these two bits, hence the Pascal recurrence mod 2 with boundary bit one and zero outside the range. Induction gives
```text
c(t,t-y,y) = binom(t,y) mod 2.
```
Thus the highest y=d component of F_t(d) equals binom(t,d) mod 2 for all t≥d, not merely in the tail.

For d≥1 put Q=2^{1+⌊log₂ d⌋}, the smallest power of two strictly exceeding d (Q=1 for d=0). In F₂[X], (1+X)^{2^i}=1+X^{2^i}, so the coefficient of X^d in (1+X)^t is 1 iff all the one bits of d are one bits of t. This depends only on t mod Q. It is not invariant under shift by Q/2: take arbitrarily large t≡d mod Q, for which the highest one bit of d is 1, and adding Q/2 removes it modulo Q. Since all divisors of Q are powers of two and eventual periods have gcd as above, the least eventual period of this bit equals Q. Therefore the least eventual period of the complete depth-d row, and that of the cap through depth d, must be at least Q and a multiple of Q. Writing P^min_d for either the least eventual period of the depth-d row or of the cap through depth d (the two need not be equal), combining with Section 2 yields
```text
2^{1+⌊log₂d⌋} ≤ P^min_d ≤ 2^d (d≥1),   P^min_0=1.
```
This lower bound is not an upper bound. Equality at all tested depths below is an observation, not a theorem.

## 4. Exact stream algorithm and finite independent evidence
The recurrence gives a finite constructive procedure for computing the full infinite stream at any specified depth without integrating a growing physical board for infinitely many times. Generate each lower-depth initial transient and cycle, initialize the new row by (2), advance until its drivers are periodic; compose the corresponding two-state maps or simply advance three full driver cycles as proved above. Store only the transient and verified cycle, and optionally halve the period when both halves agree and move the onset backward by exact comparison to its periodic continuation. This yields exact compressions through any finite D (resource constraints determine the feasible D), not a statistical cycle detector.

Two actual independently implemented runs of `python FrontDepth.py 180 200000` and `node -e "$(cat FrontDepth.js)" 180 200000` agreed on every one of 181 records [d,T,P,SHA256 of all rows from d through T+P−1]. The Python engine uses whole-row integer operations plus literal return and cycle comparisons. The JavaScript engine uses scalar unary maps and explicitly composes their monodromy at each coordinate. Both validate the full stored transition interval and Pascal bit. Both returned EXIT0; common digest `9c4fe0526cc4da14e8995c891cec613437028972c293c2578aef976def5ad142`. The largest computed onset was 478, largest period 256; empirically every one of the 181 periods equals Q in Section 3. At depth 180, for example, onset 478, period 256, stored-row hash `009602d9ac94aa4af552f528cfd2c3188b58cad767a860953d24d7f7203d308e`. A third independent literal-neighborhood full-plane simulation through t=90 compared all 129,766 sites (first nonnegative quadrant in the support across every time) to the transformed representation, no mismatch. These checks support the proof, not substitute for the induction or prove the sharper empirical equality.

## 5. Remaining center obstruction
The original moving-band certificate in R1 uses a fixed code table with restriction k+2y≤18 and x+y+k=t+3 (equivalently d+y≤15 in our nonnegative coordinates), and already proves a specific 8-period axis-border pattern. Its conclusion is stronger within that small region in giving explicit digits. The present theorem concerns all fixed depths, with a general power-of-two upper bound and unavoidable Pascal lower bound; it neither re-proves its specific digit values nor replaces the remaining H2 guard at the origin.

Finite original-orbit scans found no H2 failure to t=7000 (quadrant-reflected row engine), with even guard tuples 0000:1744 and 1000:1743, odd switch (1,1) 3487 times. The independent full-board packed BigInt scan through t=1800 and the previous full-row Python engine agree: even 0000:444 and 1000:443; odd 11:887. These are finite observations only.

A separate native Z3 bounded model experiment on a radius-18 symmetric patch, initialized from the actual t=150 state with the mature safe-axis bits and original checkerboard-paired update but *arbitrary later external-neighbor words*, generated a directly replayed 48-step boundary sequence for which guard first fails at t=186 and clock first fails at t=193. This is NOT an initial-origin orbit or counterexample to the original statement (nor does the experiment enforce all earlier abstract local allowed-patch checks). It shows why a simple free-boundary fixed-patch proof with these particular hypotheses is inadequate. The exact remaining task requires additional true-origin reachability constraints. No Mathlib/stock checker has been run for any of the present results, and no official submission is claimed.

Research: dot / GPT-6.2 Sol (max), Wider, 2026-12-30. No literature priority claim; this is an independently derived scope beyond the checked current fixed-depth certificate.
