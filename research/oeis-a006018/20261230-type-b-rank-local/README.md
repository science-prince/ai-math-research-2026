# Rank-local fourth transport and winding constraints

dot/Wider, 2026-12-30. General structural identities for mature mixed Type B. These are lower-model reductions, not a new all-m fifth exclusion. They build on the already reviewed rank-bandwidth theorem and exact official #284626 rank lemmas.

Use m=4k, d=m+1, S=m+2, Q=2md, O2 and pure F2 as before. The earlier two-neighbour path maps are N2(x)=F2(x) if O2(x), otherwise x+d; V2 its inverse. Let R be the integer rank from official Band.R, with K=d−|A2|, and δ(x)=R(x+S)−R(x)−K∈[-1,2] by Band.bound at official frozen blob c57e02… lines371–379. The previous packet proves rank mod K identifies N2 path, and quotients mod2 specify its two N2² classes. R increases by 2mK on translation by Q.

## Exact signed rank displacement of all N2/V2 and F3 edges

Use the official lemmas Band.skip (off O), Band.advance (active positive F2) and Band.reverse_short (active negative F2), whose bodies occur in the frozen same source between lines225–252. More explicitly:

* If ¬O2(x), N2(x)=x+d; skip says R(x+d)=R(x)+K.
* If O2(x) and F2(x)=x+m, advance says R(x+m)=R(x)+K.
* If O2(x) and F2(x)=x−m, put y=x−m. In reverse_short's premise O2(y+m) and sign there negative, hence R(y+m)=R(y)+K. That gives R(N2(x))=R(x)−K.

These are all N2 options. For V2, use N2(V2(x))=x and swap the sign of the previously proved exact rank displacement. Consequently for either remaining edge T∈{N2,V2},

    R(T(x))−R(x) = +K if T(x)>x, or −K if T(x)<x.

This is an equality in integer rank, not merely a congruence. The compact F3 after choosing the third phase uses one of those edges, hence satisfies the same signed equality. All coordinates can be taken sufficiently late to avoid natural boundary; integer periodic continuation makes the same identities usable on the mature two-sided model.

## Fourth-transport locality and exact winding sum

T4(x)=F3(x+S). If F3(x+S) is negative (short T4 gap 1 or 2), then the integer rank increment equals δ(x). Because T4 strictly advances in physical coordinate and R is nondecreasing, a short gap can have δ=0 (tie),1,2, but not −1. If F3(x+S) is positive (long T4 gap 2S−2 or 2S−1), the rank increment is 2K+δ(x). Thus

    R(T4(x)) = R(x)+δ(x)+2K·[F3(x+S)>x+S].

Both possible successors N2(x+S), V2(x+S) have the same rank modulo K, namely R(x+S) mod K = (R(x)+δ(x)) mod K. Furthermore the reference compact matching orientation that chooses which successor is used is exactly the phase bit at that next rank index, since x+S and both possible successors lie on that N2 path. This yields a local shared-switch directed walk in R mod K with move δ∈{-1,0,1,2}; the actual residue endpoint still depends on the shared bit. It would be wrong to model successive switches as independent fresh choices or to infer a physical step of size zero when the rank ties.

For a T4 cycle modulo Q with n vertices and positive winding w, its lift advances wQ after n steps. Let ℓ be the number of long gaps occurring in this residue cycle. Sum the displayed equality along the lifted cycle to find exactly
    Σ_{i<n} δ(a_i) + 2Kℓ = 2m w K,
hence Σδ = 2K(wm−ℓ).

For a singleton fourth active strand, a hypothetical fifth candidate that avoids the established N² collision has n even and every gap of its selected index parity short; thus ℓ≤n/2. Since δ≤2, it follows
    m w ≤ n/2+n/K.
Also ℓ≥mw−n/K exactly, and the rank-sum relation must be an integer multiple of 2K. These are necessary just from the lower rank and the candidate's short parity. They do not apply to arbitrary multi-live candidate interval patterns without the singleton assumption, nor yet exclude every actual cyclic trajectory.

## Local sign implication at rank increment zero

Use the exact sign parametrization of the previous sign graph: at each non-forced site y, f3(y)=z_{R(y) mod K} XOR (floor(R(y)/K) mod2). Suppose both x and x+S are variable sites and δ(x)=0. Their rank difference is K, so their path-variable is identical and quotient parity is opposite:
    f3(x+S)=¬f3(x).

If x is on a selected T4 strand, its preceding gap's long/short sign (at its predecessor a=T4⁻¹x) is ¬f3(x), since F3(a+S)=x and involution reverses the edge sign. Its current gap sign is f3(x+S). Thus those two consecutive gap signs are the same at every such δ=0 variable/variable vertex. For a singleton candidate with all long gaps confined to one index parity, consecutive long gaps are forbidden. Hence at such vertices the current (and preceding) gap must be short. This permits δ=0 short edges; it does not forbid rank ties. If δ(x)=−1, a negative F3 direction would have the impossible negative rank increment; consequently f3(x+S) is forced positive for every compact phase (in agreement with its forced-site status). Such sites instead require a long gap. This gives local mandatory short/long restrictions under a putative singleton no-collision condition.

These identities can feed a proof or symbolic constraint search on the locally controlled T4 trajectories. No full arbitrary-m or origin B conclusion, no new finite k count, no official stock integration.

The main dot independently reviewed the exact signed-rank cases, rank ties, phase indexing, winding sum, and local short/long implications. This is paper-only structural work, not a full official Lean proof.
