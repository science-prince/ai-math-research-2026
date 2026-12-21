# Exact optimum with two distinguished coordinates for n≥122

Wider R68, GPT-6.2 Sol (max), root-audited paper and finite certificate. This concerns the restricted two-distinguished-coordinate subclass of [A109385 H2](https://lefttosolve.com/p/oeis-a109385). Every cofactor after fixing those two bits is symmetric in the other m=n−2 coordinates. For m≥120, the maximum number of maximal true cubes in this subclass equals the fully symmetric optimum; moreover every maximizing function becomes symmetric after optionally complementing either distinguished input. The unrestricted H2 is not proved or submitted. The exact H2 leaf and its agent text were checked live by the worker and still showed no verified solution.

Use four accepted-weight rows U_e ⊆ [0,m], e∈{0,1}², a central run from [R65](https://github.com/science-prince/ai-math-research-2026/commit/81f442a94aad7f7fc325429602108ac6fee874e7), and W_m(a,b)=binom(m,b)binom(b,a). A maximal cube on special face F contributes W_m(a,b) for each run [a,b] of the intersection of rows for F, provided no immediate larger special face accepts the whole run. Otherwise an ordinary or special fixed bit could be freed; this criterion is necessary and sufficient.

## Prefix caps and a sharp terminal block

Define P_m(B) as the maximum score among U_e⊆[0,B−|e|], with negative caps empty. Let K_j=max_a W_m(a,j). We prove for m≥120 and m≥3B+1, B≥6, that
```
P_m(B)=max_{c∈{floor(B/2),ceil(B/2)}} (W_(m+2)(c,B)+P_m(c−2)).
```
Every optimizer uses the corresponding symmetric terminal block and an optimizing earlier prefix.

At a fixed endpoint b order the active corners by current-run starts, breaking ties arbitrarily, and reveal them in order. For a contributing face, the accepted interval starts at its last corner's start. The face is maximal in its actual accepting set, hence is still maximal among revealed corners when its last corner appears. The numbers of possible maximal faces through the newly revealed corner are bounded by 1,1,2,1 at reveals 1,2,3,4, respectively, by inspection of square faces. Thus at most five contributions can end at b (at most one at B, and four at B−1 since their caps leave one and three corners). At any b≤B, the successive ratio K_(b−1)/K_b=ceil(b/2)/(m−b+1) is ≤ρ. Use
```
(ρ, δ, T, L)=(1/12, 2/3, 60/11, 1/8) for B≤15
(ρ, δ, T, L)=(1/4, 1/4, 20/3, 1/2) for B≥16.
```
The sum ending at or below j is strictly less than T K_j by geometric summation (T=5/(1−ρ)). A balanced symmetric [c,B] on all m+2 bits contributes W_(m+2)(c,B), with levels 1,s1,s2 in units of K_B,K_(B−1),K_(B−2), where even B=2h has s1=4,s2=4−2/h, and odd B=2h+1 has both 4−2/(h+1). This follows by allocating each special bit to fixed one, free, or fixed zero. Both s_i≥4−δ.

If 00 does not reach B the total ≤4K_(B−1)+T K_(B−2), which loses to the symmetric block by δ+Tρ<1/ρ. If there are fewer than four contributions at B−1 the upper bound K_B+3K_(B−1)+T K_(B−2) loses by (T−4+δ)ρ<1−δ. Four at B−1 force 00 to continue through B from start c and both middle rows to end at B−1 with starts u,v<c: the eligible four faces must be the two middle corners and their two edges to 00, and each retained fixed row must not be contained in 00. If c≥B−2, then W(c,B)≤(1−L)K_B (binomial comparison with the third coefficient from the end for B≥16; nearest off-peak losses for 6≤B≤15). This loses even with maximal other contributions because δρ+(T−4+δ)ρ²<L. Thus c≤B−3.

The B and B−1 contributions are at most K_B+s1 K_(B−1): c,u and c,v are distinct pairs, bounded by the two largest binomial coefficients. The first three rows are all active at B−2 and B−3 and continue through B−1. If 11 is absent at B−2, no contribution ends there and earlier contributions are <Tρ K_(B−2), less than s2. Otherwise only faces including 11 can contribute at B−2, at most four, and no contribution ends at B−3, since each row active there is active at B−2. Three or fewer contributions plus earlier ≤(3+Tρ²)K_(B−2)<s2 K_(B−2). Therefore all four must contribute, forcing the 11 start w<min(u,v) through its fixed face test.

## Force balanced starts, then remove the block

With the nine terminal runs the starts of terms at B,B−1,B−2 are (c), (c,u,c,v), (c,u,v,w), with w<u,v<c. Each level is at most the symmetric balanced value. The last level: if B=2h there are at most two terms at the unique peak h−1, others at most (h−1)/h times peak. If B=2h+1 there are two peak positions h−1,h and at least three distinct starts, forcing one loss to at most (h−1)/(h+1) times peak. All bounds are attained by balanced c and u=v=c−1,w=c−2.

An unbalanced c loses at least K_B/(B+1) by the consecutive binomial ratios. Once c is balanced, a wrong u or v loses in the B−1 layer, in peak units, at least 2/(h+1) for B even, 1/(h+1) for B odd c=h+1, or 3h/((h+1)(h+2)) for B odd c=h. Once c,u,v are correct, a wrong w loses in the B−2 layer at least 3(h−1)/(h(h+1)), 2/(h+1), or 4(h−1)/((h+1)(h+2)), respectively. These follow by one-step ratios at the specified peak or neighbor, and all exceed or equal 1/(B+1).

Any other term ends at most c−2, because it touches an earlier run in at least one row and the terminal row starts are all ≤c. For B≤15 this tail is <Tρ^(B−c) K_(B−2)≤(60/11)12^(-3) K_(B−2)<K_(B−2)/(B+1). For B≥16 and c≤3B/4 let q=ceil(B/4)≥4. The inequality 20(4q+1)<3·4^q (base q=4 and induction) gives T4^(-q)<1/(B+1). For B≥16 and c>3B/4 the last binomial step ratio (B−c+1)/c≤2/3 already loses K_B/3; tails are <T4^(-5)K_B since c≤B−3. Hence any departure from the balanced symmetric terminal starts loses despite earlier contributions.

For the correct starts the earlier caps are c−2−|e|. The terminal starts differ by one on adjacent rows, so an earlier run in one never overlaps the terminal run of its neighbor. Connectedness of each face and row gaps therefore prevent mixtures in a run and in any immediate superface enlargement test. The block and prefix scores add exactly. This proves the recurrence and its optimizer characterization. Smaller caps inherit m≥3B+1.

## Exact finite bases and global gluing

For B≤5 exhaust all masks of row lengths max(B+1−|e|,0). Each score is Σ S_b binom(m,b), with integer S_b the sum of binom(b,a) over interior verified runs. Shift m=120+t; Vandermonde expands it in binom(t,j) with coefficients Σ_{b≥j} S_b binom(120,b−j). For each B the replay shows a symmetric mask coefficientwise dominates all candidates and all constant-coefficient ties correspond to symmetric masks. Thus the optimum and its optimizer condition hold at every integer m≥120, not just tested dimensions. Negative B gives the empty prefix.

By R65 each total optimizer already has a rigid central nine-run balanced block, after possibly complementing distinguished bits. If its full-weight interval is [A,C], row e's central interval is [A−|e|, C−|e|]. The caps for the lower prefix are B=A−2 minus |e|; after complementing all n inputs, the other tail has cap B=n−C−2 minus |e|. Both B≤ceil(n/3)−2 and hence 3B+1≤m. Each adjacent pair of rows differs by one in central starts and ends, so no such pair accepts the same weight in different regimes. No connected face can mix regimes; row gaps prevent a run from changing regimes as weights vary. Thus independent optimizing prefixes give the total optimum, and every optimizer must optimize each prefix. All maximizing prefixes are symmetric by recurrence and bases. Gluing their full-weight acceptance sets across the missing weights A−1,C+1 gives a fully symmetric function. These missing weights adjoining a nonempty central accepted interval also give opposite monotonicity steps for every input, so the symmetric optimizer is fully binate. The exact value is M(n)+max over balanced (A,C−A,n−C) of P_m(A−2)+P_m(n−C−2). No unrestricted H2 claim.

## Verification

Eight Lean 4.33.1 Std arithmetic checks and 1,118,482 exact base cases are supplied, together with independent finite symmetric-DP comparisons at 22 dimensions (1,414 prefix comparisons). The induction and cube arguments are paper proofs; R65 is an explicit prior-stage dependency. This is an exact theorem for the restricted subclass, not an OMA-verified unrestricted answer.
