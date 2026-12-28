# Sharp truncated-tail comparison, arbitrary truth sets

Scope: an asymmetric result for low-rank supported truth sets, not a general bound on arbitrary A109385 functions. Exact finitely certified sharp caps k<=6, a conditional one-step theorem for all k, and an all-k asymmetric perturbation corollary are below. The finite computation is not called Lean verification.

## 1. Notation and the local-to-global charging lemma

A cube is the interval [a,c] between two subsets a subset c of the input coordinates; its head is c. A prime cube is an inclusion-maximal true cube. Let F contain no true vertex above rank k. For any k-set b, restrict to its 2^b subcube. Let q_b be the number of its local prime cubes headed at b, and p_b(j) the number headed at rank j<k. Set
  M_j=C(j,floor(j/2)),
  r0=ceil(k/2), s=r0-2,
  B_n(k)=C(n,k) M_k+B_n(s) for k>=0, with B_n(k)=0 for negative k.
The top minimal keys (lower endpoints) in a fixed head form an inclusion antichain. The Sperner upper bound M_j follows from random permutations: a uniformly random maximal chain through a Boolean j-cube visits a given vertex of rank i with probability 1/C(j,i); it visits at most one member of an antichain.

For a global prime [a,c] headed at rank j≤k and b⊇c of size k, its restriction to 2^b is still prime: its own true vertices remain, and any larger true interval inside 2^b was already larger and true globally. Conversely local primes headed at b are exactly global primes headed at b. A cube outside 2^b containing such a prime has head of rank >k and so cannot be an implicant of F. Its global one-bit extension, if any, would otherwise be inside 2^b, a contradiction.

Each global prime headed at j is seen in precisely C(n-j,k-j) of these restrictions with the identical endpoints. Thus if in every restriction
  sum_{j=s+1}^{k-1} p_b(j)/C(n-j,k-j) <= M_k-q_b,             (1)
all global primes ending in the dangerous head range s<j<k are paid by the summed top deficits. All remaining global primes headed ≤s survive upon deleting every vertex of rank >s. Writing F_low for that truncation (empty when s<0), the conclusion is the exact one-step inequality
  primeCount(F) <= C(n,k) M_k + primeCount(F_low).
This proof overcounts local lower cubes, never undercounts a global one. Every weight denominator is positive for 0≤j<k≤n. Quantitative slack in (1) persists on summing, since the global incidence identity is exact.

## 2. Exact finite certificates for arbitrary local data

For k=1,2,3,4,5,6 the certificates establish (1) at sufficient ambient thresholds n=1,2,5,9,16,19 respectively. Higher ambient n only increase each denominator, so a local inequality proved at threshold continues to hold. The programs check exact integers with a common positive denominator. Descending k to s either reaches the empty support, or has a smaller sufficient threshold, so the one-step inequality proves primeCount(F)≤B_n(k) in these ranges. For k=0 the bound 1 is immediate. B_n(k) is attained by the disjoint true rank run [ceil(k/2),k] and a smaller optimal profile through rank ceil(k/2)-2, by exact counting of that head shape and separation by the false intervening rank. Thus this is a sharp maximum, not merely an upper estimate.

For k≤4 the exact script evaluates every truth function on the local k-cube (2^(2^k) literal inputs). Each face is true iff every vertex in its exact cube mask is true, and is prime iff no immediate parent cube is true; any strict container can be reached by releasing fixed coordinates individually, so immediate parents suffice. The exact vector of counts by head rank supplies the left side of (1).

For any k, irrespective of top shape, p_b(j)≤C(k,j) M_j: each head of that rank contributes an antichain of lower endpoints. Hence the integer conservative weighted sum caps the left side. At k=5,n=16 it is 3210/1092<3, so q_b≤7 automatically pays (1). At k=6,n=19 it is 150300/28560<6, so q_b≤14 automatically pays (1). No other pruning is used when reducing the antichain enumeration.

For the remaining configurations let K be the antichain of all minimal top keys and let U be its union of upwards closures. All vertices of U must be true; the maximal outside vertices G must be false because their strict supersets are all of U and are true. Conversely every assignment of the remaining vertices has exactly these top keys: any vertex outside U is below a maximal outside vertex in G and hence is not a top key. A sorted-subset DFS enumerates every incomparable set K exactly once, including the empty one; after choosing a key, it removes precisely comparable candidates from future choices. The only extra cutoff in the symbolic program is q + remaining-candidate-count < required_minimum_q, so no K of sufficient size can be dropped. An independent generator splits on the last coordinate: an upstairs/downstairs pair of monotone upsets (L,H) satisfies L⊆H and determines a unique whole upset with the minimal-key count |min L|+|min H\L|. It independently reproduces the exact set of high-key upsets as a sorted full-upset digest, as well as the number of allowed truth configurations.

At k=5 there are 7,581 total antichains, of which 137 qualify (q counts: 8→115, 9→20, 10→2). The exact script literally checks all 130,066 truth configurations consistent with them. An independent symbolic bound below also checks them with 137 no-branch certificates.

At k=6 the independent split gives 7,828,354 total antichains; 25,944 qualify (15→19,238, 16→5,325, 17→1,170, 18→190, 19→20, 20→1). Their 5,312,968,578 consistent truth configurations are covered symbolically, not literally iterated. For each partial on/off assignment (starts from on=U, off=G), a lower cube can be prime only if it contains no forced-false vertex and has no immediate larger cube whose extra vertices are all already forced true. Count these possible primes by head and cap each head by M_j; sum weights to obtain an upper bound for every completion of that partial assignment. If this bound exceeds the target, the solver splits on a still-free vertex and tests both descendants, with an explicit guard that never turns an incomplete search into an acceptance. The check at k=6,n=19 needed no branching: one upper estimate for each of the 25,944 exact high upsets sufficed. Max nonsaturated bound-minus-deficit equals -22368/28560 in that check, and max saturated equals zero. Thus all modeled configurations are covered, not sampled. Source and analytic justification are separate from the independently reproduced counts.

## 3. All-k local inequality for centered top keys or a large top deficit

Let k>=2 and n>=3k+1. For h=k-j≥1, the conservative bound for rank j normalizes exactly as
  C(k,h) M_(k-h) / (M_k C(n-k+h,h))
    = product_(e=0 to h-1) ceil((k-e)/2)/(n-k+1+e) <= 4^(-h).
The identity follows because s M_(s-1)/M_s = ceil(s/2) (ratio 1/2 for s even and (s+1)/(2s) for s odd), and factorials cancel. The ratio bound follows from the largest numerator (k+1)/2 and smallest denominator 2k+2. Summing the conservative local upper bounds over the dangerous j gives at most M_k/3. So q_b≤2M_k/3 pays (1) for all k, even for mixed top-key ranks.

Now assume every top minimal key in one local k-cube has the same central size r, i.e., r=floor(k/2) or ceil(k/2). The empty family also qualifies. Let q be its top count and d=M_k-q, the number of missing r-subsets. The desired estimate is stronger: the left side of (1) is at most (4/9)d. Because every dangerous j is ≥r0-1≥r-1, it suffices to sum over all j from r-1 through k-1.

Fix a head c of size j and its antichain of local prime bottoms a. For each a, distribute unit mass uniformly over the rank-(r-1) subsets u of c comparable with a: supersets of a when |a|≤r-1, subsets otherwise. This recipient set is nonempty. For a fixed u, the fractional load from one key a is (C(j,|a|)/C(j,r-1)) times the conditional chance that a uniformly random maximal chain on c passing through u also visits a. This identity is just double counting nested subset pairs; the conditional probability is 1/C(r-1,|a|) in the lower case or 1/C(j-r+1,|a|-r+1) in the upper case. A single such chain meets at most one bottom in the whole antichain, across both cases. Thus all load at u is at most M_j/C(j,r-1); there is no factor two.

If u receives any load, there is at least one x outside c such that m=u union {x} is a missing r-key. To see this for a lower a subset u, suppose that every such m is a top key. All vertices in [u,k-set] inside c are true by [a,c], and those outside c contain some such m and are therefore true by the top-key property. Then u itself is a top key or contains a minimal one, contradicting |u|=r-1. In the other case u subset a, if some such m is a top key then every member of the extra half [a union {x},c union {x}] is true. So [a,c] extends to [a,c union {x}], contrary to primality. The choice of one missing m can be fixed for the pair (c,u), because which m are missing depends only on this pair and not on the bottom originally charged.

For a missing m, its possible pairs (c,u) at head rank j are bounded by r C(k-r,j-r+1): choose the unique x in m outside c (r choices), and choose j-r+1 other coordinates of c outside m; u=m\{x}. Thus the weighted lower head contribution is bounded by
  d * sum_{h=1}^{k-r+1} [r C(k-r,h-1) / C(k-h,r-1)] * M_(k-h)/C(n-k+h,h).
The bracket equals h C(k,h)/C(k,r)=h C(k,h)/M_k by factorial cancellation. Section 3's ratio bound applies termwise to give d sum_(h>=1) h/4^h = (4/9)d. This derivation handles both parity choices separately through r, and charges each lower cube's unit mass once. It neither assumes top keys centered in the remaining smaller cap nor a shared central-rank choice between distinct k-sets.

Consequently if each top restriction either has only one central top-key layer or has q_b≤2M_k/3, the all-k one-step theorem follows. Iterate it only on lower caps where the condition can also be proved, or use the k≤6 unconditional theorems once applicable. The arbitrary mixed-rank, near-saturated local case remains unresolved in general.

## 4. Perturbing the penultimate rank of a terminal band

Let k>=2, n>=3k+1, and a=ceil(k/2). Start with a true terminal band [a,k], false rank a-1, no truth above k, and an arbitrary lower tail on ranks ≤a-2. Delete any subset of rank-(k-1) vertices of this band, when that rank lies in the band (true for k>=2). No hypothesis on how many are deleted. In a k-set b, let J_b be the marker set of coordinates i∈b whose facet b\{i} was deleted. A top lower endpoint d must have |d|≥a (otherwise its interval hits the unchanged false rank a-1), and must contain all of J_b (otherwise the corresponding deleted facet is in its interval). Conversely these two conditions suffice: the only falsified vertices at ranks ≥a are those deleted facets, which are all excluded. The minimal keys are thus all a-subsets containing J_b when |J_b|≤a, including J_b itself in the equality case. If |J_b|>a, there is precisely one minimal key, namely J_b, which is over-central and still true. No other minimal key can avoid J_b. Hence each restriction either has centered keys or q_b=1≤2M_k/3, where M_k>=2.

Let D_total=sum_b(M_k-q_b). In a centered restriction the weighted cost is ≤4/9 of its deficit; in the q_b=1 restriction it is ≤M_k/3≤(2/3)(M_k-1). Summing and retaining slack shows
  primeCount(perturbed) <= primeCount(unperturbed) - D_total/3,
because the unperturbed score equals C(n,k)M_k+primeCount(the same unchanged lower tail). That equality uses the false rank a-1 to separate the earlier and terminal bands; a cube's ranks cannot skip a false rank. The loss is strict for every nonempty deletion, as any deleted facet belongs to some k-set b and lowers its maximum top count strictly. When all affected restrictions remain centered the stronger loss lower bound 5 D_total/9 holds. k=2 is included; no lower tail is then present. This compares with the same arbitrary lower tail, not a claim that its score was symmetric; an absolute B_n(k) bound requires the smaller-tail induction or an independent lower-tail bound.

For the strongly nonorientable family in the separate note (n=3m, k=m-2, three spaced deletions of rank k-1), a k-set b contains at most one hole since two distinct (k-1)-facets have distance two. Thus each affected top loses exactly C(k-1,a) keys, and there are exactly 3(n-k+1) affected tops. The unmodified central band/right tail separate as before. The sharp symmetric score S therefore satisfies
  P(n) <= primeCount(F) <= S(n) - (5/9)·3(n-k+1)·C(k-1,a) < S(n).
The strong nonorientability lower bound concerns a family strictly below, not a counterexample to the conjecture.

## 5. Scope of the finite corollary

A truth set that has exactly the balanced central run [a,b] in the center, false adjacent ranks a-1 and b+1 when within the cube, and arbitrary tails otherwise, splits prime counts into the exact central mass and two truncated tails. Reflection handles the right tail. Apply the unconditional caps when both endpoints a-2 and n-b-2 lie in the proved range with their ambient thresholds, treating negative endpoints as empty. In particular this holds in every dimension 3≤n≤24 for the actual balanced [a,b], as its tail caps are ≤6 and any occurring positive cap meets the corresponding ambient threshold. The same statement holds in any fixed input orientation by invariance of prime cubes. Nothing here proves that a general binate maximizer has such a band or meets the mixed-key condition.
