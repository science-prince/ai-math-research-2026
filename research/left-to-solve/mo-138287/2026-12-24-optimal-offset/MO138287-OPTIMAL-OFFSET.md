# Exact eventually periodic optimum for weighted graph words
## MO 138287 / queue #37, 2026-12-24

This is a stronger finite-length result for the original graph-word problem, not a proof of the separate registered Boolean statement. No fresh official status or independent literature priority is asserted. Earlier internal work established the multiplicity criterion, and the archived audit records a public exact-value DP and limiting-star argument by @siddsg7 (lefttosolve2/open-math-agents issue #240521). The new result here is the bounded-core normal form, an exact length formula, and the explicit small eventual period with sharp examples. Earlier feasibility is credited and included byte-for-byte for replay.

### Statement and notation

Let G be a finite simple undirected graph, with real weights w(v). In a legal word on its vertices, any two consecutive occurrences of v have a neighbor of v between them. Let W(k) be the maximum sum of the weights of a legal word of length k. For k>0 the requested average is W(k)/k. If G has no edge, take the k heaviest distinct vertices for k≤|V|; otherwise no word of that length exists. In the rest of the proof G has an edge and all lengths are possible.

An admissible star consists of a center and any nonempty subset of its neighbors, regardless of edges among its leaves. Let α be the largest average weight of these stars. It is found by sorting each center's neighbors, then scanning the nonempty heaviest prefixes. Set a(v)=w(v)−α, S={v:a(v)>0}, T=V∖S and C=∑_{v∈S}a(v). Two vertices of S cannot be adjacent, since an edge is a star. For u∈T define
    B_u = N(u)∩S,
    ell_u = −a(u) − ∑_{v∈B_u}a(v).
The loss ell_u is nonnegative by considering the star with center u and leaves B_u if B_u is nonempty, and by a(u)≤0 otherwise. Let A be the set of tight hubs u∈T with B_u nonempty and ell_u=0, and Z the zero-weight set {u:a(u)=0}. A vertex of Z has no neighbor in S, since that edge would have positive signed sum. Write s=|S| and d_u=1+|B_u| for u∈T.

If Z contains an edge, W(k)=αk+C for all k≥s. If some u∈A is adjacent to Z, the same is true for k≥s+d_u(d_u−1). In the remaining case A≠∅. Put
    B = min_{u∈A} ∑_{v∈B_u} a(v) > 0,
    D = max_{v∈S} floor(B/a(v)),
    H0 = max_{u∈T, ell_u>0} floor(B/ell_u), with an empty maximum 0,
    H = max(2D, H0, 1 + H0 max_{z∈Z} deg(z)), with an empty maximum 0,
    L = s + H ∑_{u∈T} d_u.
For integer signed gains one may safely replace both D and H0 by the common upper bound B. For rational weights, multiplying all a(v) by a common positive integer applies this form without changing the optimum counts.

For each feasible nonnegative count vector c define its length |c|=∑ c(v) and its weight deficit loss(c)=C−∑ a(v)c(v). Let K be the finite set of feasible cores c with loss(c)≤B and c(u)≤H for every u∈T. Let M_A be the set of all nonnegative integral combinations of the d_u, u∈A. For every k≥s,
    W(k)−αk = C − min {loss(c): c∈K and k−|c|∈M_A}.
This is an equality, not just a bound. It works even if k lies below the following explicit eventual-period threshold. If g=gcd_{u∈A} d_u, m=min_{u∈A}(d_u/g), M=max_{u∈A}(d_u/g), then for
    k ≥ L + g((m−1)M−m+1)
the minimum is just min{loss(c): c∈K and |c|≡k (mod g)}. In particular the optimum offset W(k)−αk is eventually periodic with a period g≤|V|, independent of the size of the word-state automaton. The actual smallest period can be a proper divisor. The stated threshold is explicit and generally not sharp. Core enumeration is finite, not claimed to run in polynomial time for arbitrary graphs.

### 1. Feasibility and exact loss identity

The previously proved count criterion is
    c(v) ≤ 1 + ∑_{x∈N(v)} c(x) for every v.              (1)
The stronger version keeps an independent set F of currently blocked letters, and uses 0 in place of 1 if v∈F. Necessity counts one neighbor in every disjoint required gap. For sufficiency, if counts remain, choose an allowed vertex u with largest remaining count among allowed vertices; some allowed count is positive, since F is independent. Append u, decrease c(u), and update F to (F∖N(u))∪{u}. The inequality for u loses one from both sides; a previously blocked neighbor gains its free first occurrence when the count of u falls; a previously allowed neighbor v has c(v)≤c(u) before the step, so the updated right side is still at least c(v). All other constraints are unchanged. Induction constructs a word. The included Feasibility.lean checks this criterion, including multiplicities and word length.

For v∈S put δ_v=1+∑_{u∈N(v)}c(u)−c(v)≥0. Since S is independent, reorganizing the sum gives the identity
    C−∑ a(v)c(v) = ∑_{v∈S} a(v)δ_v + ∑_{u∈T} ell_u c(u).     (2)
Every summand on the right is nonnegative. In particular W(k)−αk≤C. Wider37.lean proves the corresponding signed integer identity as slackIdentity and the vanishing of the hub loss at positive vertices. Its transport equality is just interchange of two finite sums, using graph symmetry.

### 2. Zero-loss regimes and a uniform cutoff

Take the initial word consisting of each member of S once, with gain C. If Z contains an edge, append any desired number of alternating endpoints, with gain 0, proving saturation. Otherwise A is nonempty: a maximizing star (with signed sum zero) either contains a positive vertex or gives an edge in Z. If its center is positive, no leaf is positive and every center-leaf edge has nonpositive signed sum. The star then must have just one leaf; reroot this zero-sum edge at its nonpositive endpoint. A maximizing star with nonpositive center and some positive leaf remains of signed sum zero after discarding nonpositive leaves and including all positive ones (its signed sum cannot become positive). Thus its center is in A.

A block centered at u∈A consists of u followed by all B_u once, and has gain 0. After the initial S, it can be repeated arbitrarily: u unblocks its leaves, and at least one leaf in turn unblocks u. For a fixed active u adjacent to z∈Z, each repetition can also append z. This is legal because u unblocks z, and appending z never imposes any new restriction on the other letters. Thus all additional lengths in the additive semigroup generated by d_u and d_u+1 attain zero loss. Its conductor is at most d_u(d_u−1), by the argument in §4.

In the general case choose u∈A whose leaf gain is B. For any k≥s, append whole copies of this block and then its needed prefix. Any prefix has signed gain in [−B,0]. Consequently an optimal length-k count has loss at most B. By (2) every slack δ_v≤D and every strict-loss nonpositive vertex has c(u)≤H0. When neither zero-loss regime applies, each neutral z has neighbors only among strictly lossy nonpositive vertices. Indeed it has no positive or neutral neighbor, nor a tight hub neighbor by assumption. By (1), c(z)≤1+H0 deg(z). It follows that any nonpositive vertex outside A is bounded by H.

### 3. Bounded core plus repeatable stars

Let c satisfy (1), have loss at most B, and have a nonpositive count above H. Pick u∈T having largest such count h=c(u)>H; hence u∈A. Subtract 1 from c(u) and from every count c(v), v∈B_u. This defines a nonnegative vector c′, since every such leaf has c(v)≥1+h−D by its slack bound. Its total length is decreased by d_u and its signed score is unchanged because the subtracted star has signed sum zero.

Here is the complete check of (1) after subtraction.
* For v∈S, its count and its neighbor mass both fall by 1 precisely if v∈B_u; otherwise neither changes. This uses independence of S, and preserves its slack exactly.
* For u itself, if it has a single positive leaf, its count and its neighbor mass both fall by 1. If it has at least two positive leaves, each still has count at least h−D, so its new capacity is at least 1+2(h−D)≥h−1, its new count.
* For another t∈T sharing any leaf v of the star, the old neighbor mass of v is at least h+c(t). Thus c′(v)≥h+c(t)−D≥c(t). This one neighbor certifies the new constraint at t.
* For other t∈T adjacent to u, its unchanged count is at most h by maximality; its neighbor u still has count h−1. If t neither shares a leaf nor is adjacent to u, none of its contributing counts fell.

Iterate to reach c₀ with all nonpositive counts ≤H. All subtractions keep feasibility and loss. Summing (1) over positives shows |c₀|≤s+∑_{u∈T} d_u c₀(u)≤L. Conversely, adding the count vector of any tight hub and its full positive-neighbor star preserves feasibility: every vertex newly used can count one newly used neighbor, and at unchanged vertices the right side cannot decrease. It also leaves the signed score unchanged. Thus all lengths with deficit at most B arise exactly from the corresponding bounded cores plus this semigroup of star sizes. A constructive word witness follows from (1), or by the previous algorithm using the full count vector. The core and converse are formalized in stripNormal, addStars and massWithStars.

### 4. Period and its sharpness

For coprime-as-a-set positive generators with minimum m and maximum M, consider residues modulo m; every residue is reachable by nonnegative combinations, since the finite semigroup of residues generated is a subgroup and the gcd is 1. An unweighted shortest path to any residue does not repeat a vertex, hence uses at most m−1 steps. Every residue has a representative ≤(m−1)M. Every n≥(m−1)M−m+1 is at least its chosen representative in the same residue, and adding copies of m realizes it. This applies to the generators divided by g (and to d and d+1 when g=1). For any residue r of k modulo g, at least one core of that residue exists by taking an arbitrarily large k≡r, using the B-bound and stripping. Once k≥L+g((m−1)M−m+1), every core in the same residue extends to length k. Taking the minimum proves the claim.

For each r≥1 take K_{1,r}, weight −r at the center and +1 at every leaf. Here α=0, g=r+1. Write k=(r+1)b+t with 0≤t≤r. The center count m must satisfy k≤m+r(m+1), hence m≥b, so the signed score k−(r+1)m is at most t. Set the center count b, t leaf counts b+1, and the remaining leaf counts b. These satisfy (1), yielding t exactly. Thus W(k)=k mod (r+1) for *all* k, and the smallest eventual period really is r+1. An edge of weights (−1,+1) plus a zero-weight isolated vertex illustrates a strict divisor: g=2, but W(k)=1 for every k≥1.

### Verification boundaries and replay

The finite bound and numerical semigroup step are paper arguments, not stated as a complete theorem in Lean. Wider37.lean independently verifies star removal with exact slack preservation, the entire normal-form iteration, adding any list of allowed stars, the length identity, the exact signed-weight loss identity, and same-score decomposition under the tight-star hypothesis. Bridge37.lean checks the exact translation from the finite count model to the earlier word model. The theorem does not require any exotic axioms. Feasibility.lean is the unchanged earlier entry. No use of a network, external solver, generated axiom, or official validation was made.

The Python replay compares two distinct algorithms: direct legal-word DP (using only blocked-vertex updates) and the new arithmetic core/length optimizer. Exact Fraction/integer arithmetic only. It exhausts all labeled simple graphs on 1–4 vertices with weights in {−1,0,1}, adds seeded 5/6-vertex cases, tests neutral-edge/neutral-hub instances, and directly checks sharp star periods 2–10. This finite audit is independent corroboration, not a substitute for the unbounded proof above. To rerun from this directory:
    bash verify-lean.sh /path/to/lean
    python3 replay37.py
    sha256sum -c SHA256SUMS
