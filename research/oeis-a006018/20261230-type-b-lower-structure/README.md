# Mixed Type B lower residual: necessary periods, even-edge budget, and transition lower bound

dot/Wider, 2026-12-30. These are structural lower-row consequences for arbitrary m=4k. They build on the already merged parent period/transport theorem and the prior proof of D2 circulant strand classification. The underlying common period Q=2m(m+1), the pure first sign and one-hole second transport are **not new**; the following restrictions on *any* residual F3 period, its available even-edge budget, and its S-sign change count are new deductions. No original full or stock claim.

Set d=m+1, S=m+2, W=2m, Q=W d. Let F2 be the unique unused pure distance-m involution after the first exterior matching E. Its forward sign f2 is antiperiodic after m. The second transport T2(x)=F2(x+d) has steps 1 or W+1 according as f2(x+1) is positive or negative. Each T2 trajectory has one site for each residue modulo W during W steps, half of the jumps of each type, and advances exactly Q. Therefore each of its d integer strands has exactly W sites modulo Q and returns to itself under Q. Choose the nonempty independent active label set A2 for Type B, a=|A2|, an even positive integer under synchronization. Its long-start indicator O2 is constant on those chosen strands. The true second long-start count in a full Q-period is exactly W a (one active site per selected label per residue modulo W), not merely “a active classes”. Its long-start density is a/d. Each such start creates one actual length-d matched edge modulo Q, and since d<Q there are precisely W a such oriented births. The second matching's remaining edges are exactly F2 short edges.

Let H3 be any compact greedy third matching after the first two; the official no-skips theorem at even m yields this eventual compactness and parent automatic/matching_return yields its additive common period Q. F3 is the unique complementary residual involution. The first two rows and F3 are the genuine mature or abstract periodic data; no origin-prefix assumption is used below beyond those hypotheses.

## Pure even F3 cannot occur, and its period restriction

If F3 used only even displacement ±m, then it would equal F2 everywhere, because the first matching already used the other pure length-m edge at each vertex. The second matching would therefore be disjoint from F2 everywhere, hence entirely composed of length-d long edges. Its long-start density would be exactly 1/2 (every length-d involution edge has one start and one close; Q>d and both endpoints lie in the periodic vertex set). But the density equals a/d, impossible for odd d. Thus F3 has an odd distance-d edge somewhere, at arbitrarily late translates.

Now let p>0 be *any* additive period of F3. If gcd(p,d)=1, put g=gcd(p,Q). Since Q=2m d and gcd(p,d)=1, g divides 2m. A selected T2 strand visits every class modulo 2m in W steps, so can first choose one of its sites x with any desired residue modulo g. Translating this site by Q along its strand reaches all residues modulo p congruent to x modulo g, by the standard linear congruence gcd criterion. Thus every selected T2 strand visits every residue modulo p, and does so arbitrarily late (iterate additional common multiples). Its long closes are its long starts shifted by +d, so every congruence class modulo p contains both second +d and second −d occurrences at some sufficiently late positions (not necessarily the same point). Any F3 ±d edge of a fixed sign would repeat on a full p-congruence class and conflict with that second edge. This contradicts the existence of an odd edge proved above.

Consequently **every F3 period p has gcd(p,d)>1**. Furthermore, if F3 has any even ±m edge and gcd(p,2m) divides m, choose a positive n with np≡m mod2m. Its F3 sign is unchanged by np, but an F3 even edge must equal F2, whose sign reverses under that shift. Contradiction. Thus when F3 has both even and odd edges, every period p satisfies

    gcd(p,m+1)>1 and gcd(p,2m) ∤ m,

the latter equivalently v₂(p)≥v₂(m)+1. This is a restriction on F3 itself, unlike the prior separate singleton-fourth period criterion. The usual known period Q satisfies both; no contradiction to actual mixed F3 is claimed. Pure odd F3 remains possible under this statement; that case is handled by the previous surrogate/nonalternation fifth criterion when needed.

## Exact available even-edge budget

Within the Q-period quotient F2 is a perfect fixed-point-free matching, hence Q/2=m d unoriented length-m edges. The second has Q/2 total matching edges, of which W a=2m a are long and Q/2−W a are F2 edges. Consequently precisely W a edges of F2 are retained in the degree-two residual graph after the second. F3 must choose only from this retained even-edge set and the remaining odd length-d edges. Thus
    #even F3 endpoint sites in one Q-period ≤2 W a=4m a,
    #odd F3 endpoint sites ≥Q−4m a=2m(d−2a)>0.
Here even/odd refers to displacement parity, not absolute column parity. Strict positivity follows from a/d≤1/2 and odd d, or directly from counting second edges; no finite numeric sample is needed. The statement is a budget, not a claim F3 selects every retained edge.

## General transition lower bound on the large-cycle obstruction

Recall M=#{y mod Q : f3(y+S)≠f3(y)}, where f3 is the forward sign of F3. Define D_-={x : O2(x) and f2(x) negative}. At x∈D_-, second uses +d; F3 cannot use +d (occupied) nor +m (the only distance-m residual F2 is negative); so f3(x) forced negative. Its pure short partner is F2(x)=x−m. This is also the long close of the previous live second start T2⁻¹(x)=F2(x)−d=x−m−d, so there G2 uses −d and F2 is positive. Hence f3(x−m) forced positive. Thus D_- and D_-−m give two forced signs, without making any assertion about the third orientation elsewhere.

For each x∈D_-:
- If x+2d∈D_-, then x+S=(x+2d)−m lies in forced positive set, so M counts x (negative→positive).
- If x+2∈D_-, then x−m is forced positive and x−m+S=x+2 forced negative, so M counts x−m (positive→negative).

Within a Q-period the marked positions are distinct within each bullet (translations injective). Across the two bullets they cannot duplicate because their starting f3 signs are opposite. Therefore M is at least the sum of the two pair-intersection counts.

To evaluate those lower pair counts explicitly, use the known pure T2 strand label j mod d. Write x=r+W z with r arbitrary integer and label j=z−C(r) mod d, C(r+1)−C(r)=1 if f2(r+1) negative, else 0. Since C(r+W)=C(r)+m, this label is representation-independent. Each residue modulo W and each j correspond to exactly one x modulo Q. At a residue r where f2(r) and f2(r+2) are both negative, write n1=1 if f2(r+1) negative, else 0. The two transport strides give

    T2²(x) = x+2+W(n1+1).

This is on the same label j. Translation by W changes the label by +1 (same reduced r and z+1). Hence x+2d=x+W+2 has label j−n1; x+2 has label j−n1−1. Their negative sign is ensured by the chosen r and r+2. For j∈A2, number of simultaneous x,x+2d in D_- is therefore a if n1=0 and c₁ if n1=1, where c_h=|A2∩(A2+h)|. Number of simultaneous x,x+2 in D_- is c₁ if n1=0 and c₂ if n1=1. These counts are exact per one residue r, all labels counted once.

Let R_{−+−} be the number of occurrences of the indicated three-sign pattern in the cyclic 2m f2 word (starting at every r modulo2m) and R_{−−−} the analogous count. Summing the disjoint forced sign changes gives

    M ≥ R_{−+−}(a+c₁) + R_{−−−}(c₁+c₂).

Combined with the earlier M≥4, this improves the large-cycle necessary condition when the right side is large; it can be zero for sparse A2 and no isolated positive runs, so it is not a universal strong bound. The previous singleton large-orbit theorem gives necessary M≤2(Q−n) for a collision-free candidate of residue-cycle length n (which must be even). A sufficiently large lower bound now gives an entirely lower-row-driven exclusion. No general proof for small residue cycles or mixed-gap multi-live cases follows here.

The exact new claims above follow from the existing transport/density facts and official period identities. The original parent statements (checked at blob 05d6283291dabbec0f0b06816794f230a96ffd56) provide common Q, automorphic even return and the matching periodicity, not these restrictions on arbitrary p, residual even-edge budget, or f3 S-transition lower bound. No claim of literature novelty beyond this comparison is made, and no official stock Lean integration performed.

## Explicit abstract diagnostic (not an origin)

For m=4, f2 word `+-+--+-+` (first-half bits b=5), select two second strands with cyclic label A2={0,1}. Choose the compact third orientation code 2 in the exact previously used crossing-label pairing order; the companion TypeBLowerDiag.js reconstructs it with the same periodic matching model, checks all three cut counts even, and asserts the sign witnesses and count. Here Q=40, R_{−+−}=2, R_{−−−}=0, c1=1, c2=0. The negative→positive forced M positions modulo Q are 9,17,28,36 and the positive→negative ones 13,32, all six distinct. The claimed lower bound is exactly 6, while true M=24. There are 24 odd F3 endpoint sites, satisfying the lower budget 8. This is a single illustrative synchronized earlier abstract model, not a true center-two origin or the reason the remaining small cycles are solved. Code SHA256 ea5e9d48bf576ccaf8ff53b354a77cff7082719d9172ae97a19caa8a6778111c, actual EXIT0; reproduce `node TypeBLowerDiag.js`.

## Strongest bound from the same forced sites alone

The two sets D_- (forced negative F3) and D_-−m (forced positive F3) are disjoint; an actual residual matching exists and cannot take both signs at one site. They are Q-periodic and their absolute parity is preserved by translating by m even. The +S shift permutes the Q-residue set in exactly two cycles, one for each parity ε. In each cycle, list its marked sites from D_-∪(D_-−m) in cyclic +S order, with their forced signs; an empty or single-mark list has zero alternations. Every consecutive pair of different marked signs requires at least one f3 sign change on the cyclic arc between them. These arcs partition the cycle and share no edges. Hence
    M ≥ total number of alternations of these two cyclic forced-sign lists.
This is the **exact minimum** under the forced-sign constraints considered alone: keep sign constant on every arc with equal forced endpoints, and make a single switch on every arc with unequal forced endpoints (e.g. at its final edge). Such an assignment of binary signs need not correspond to a valid F3 involution or third matching; it establishes only the optimal forced-sign relaxation. This bound includes all previously counted adjacent opposite forced pairs, so it is never weaker than the local triple-correlation bound above.

The cyclic ordering may be computed directly by repeated +S mod Q or by scaled vertical residue k≡s^{-1}((x−ε)/2) mod (m d), where s=S/2=2k_origin+1 is coprime to m d. This follows gcd(S,Q)=2; no actual F3 or third phase is needed to compute the forced-sign relaxation from F2,A2. In the explicit m4 example, the even and odd forced lists each have 6 alternations, giving lower bound 12 (previous local bound 6, actual M=24). The exact lists and cyclic return appear in the augmented diagnostic log. No claim that this suffices for every small residue cycle; stronger constraints use actual F3 orientation.

The main dot independently reviewed the residue coverage, arbitrary-period gcd restrictions, exact edge budget, cyclic labels and disjoint forced-sign counts, and optimality of the forced-sign-only arc minimizer. The single abstract diagnostic was executed by the Wider agent; it is not an origin reconstruction or a full lower-word census. No stock checker or final original proof.
