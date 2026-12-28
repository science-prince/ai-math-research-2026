# A half-Lubell bound for prime Boolean faces and its equality cases

Restricted deliverable in the sense that it does not settle the maximum-count conjecture A109385. The inequality applies to arbitrary truth sets, with no symmetry or binate assumptions. This is an elementary independent proof, not a claim of publication priority. As a comparison only, [Chukhrov 2022, §Introduction (1)](https://doi.org/10.33048/daio.2022.29.725) states the classical upper bound max_s 2^s C(n,s); the sharper normalized estimate below is shown directly. The literature check was not exhaustive.

## Statement

For a proper truth subset F of the n-cube, with n≥1, and prime faces q of codimension s(q),
    ∑_{q prime} 1/[2^{s(q)} C(n,s(q))] ≤ 1/2.
Equality holds exactly when the hole set H is (i) a singleton, (ii) a pair of antipodal vertices for n≥2, or (iii) one parity class. There are overlaps between these cases in the smallest dimensions. In particular
    p(F) ≤ (1/2) max_s 2^s C(n,s).
For the full truth set p(F)=1, so this same unweighted bound also holds for all F when n≥1. This improves the leading constant of the ordinary face-antichain estimate, not its order of growth and not the symmetric conjecture. For n≥4 the unweighted bound is strict: the equality cases of the weighted bound have all codimensions respectively 1, 2, or n, and none of these is a maximizing ordinary cubical layer at the corresponding n≥4. (Compare layers 2 versus 1, 3 versus 2, and n−1 versus n.)

## 1. Prefix faces and disjoint parents

Fix an arbitrary ordering π of the n coordinates. A prefix face fixes exactly the first s coordinates, to arbitrary prescribed values. A prefix prime q of positive codimension has an immediate parent P obtained by freeing the last of these coordinates. Its sibling in P is the half with the opposite value of this split coordinate, while the other prefix literals are unchanged.

No true face wholly inside the sibling can be prime: it fixes the split coordinate, and freeing that coordinate adds a congruent face inside q, entirely true. There are also no other primes inside q by maximality. Thus among prefix primes of π, each parent P contains precisely its own prime q. Any two prefix cylinders of the same ordering are nested or disjoint; if two distinct prime parents were nested or equal, the larger would contain both primes, impossible. These parents are therefore pairwise disjoint. The total uniform vertex measure of the prefix primes is half the total measure of their parents, at most 1/2.

For a given prime with s fixed coordinates, its fixed set is exactly the first s coordinates of π with probability 1/C(n,s). Its uniform vertex measure is 2^(−s). Average over all permutations to obtain the half-Lubell inequality. Because the average is finite and every summand is ≤1/2, equality holds iff every ordering has its prime parents partitioning the entire vertex cube.

Equivalently one may rederive the same bound from the pointwise mixed LYM in the edge-layer note. Around a fixed reference vertex y, make its values the positive directions. A prime containing y contributes 1/C(n,s), and one at face-distance one from y contributes 1/[s C(n,s)]. The total of those contributions is ≤1 by mixed chain exclusivity. A codimension-s prime has 2^(n−s) containing vertices and s·2^(n−s) vertices at distance one; average over y to get the factor two. The direct prefix proof above is shorter and exposes equality.

## 2. Equality forces uniform keys for every hole

Assume equality. Fix a hole y∈H. For a set S of coordinates, say a hole agrees on S if it takes the same values as y there. Say S forces i if every agreeing hole on S also agrees at i. Closure cl_y(S) is the set of coordinates forced by S; it is extensive and monotone, and the agreeing family does not change on adding any forced coordinate. A key is a set of coordinates whose agreeing hole family is exactly {y}, equivalently with closure equal to the whole coordinate set.

Suppose π reads a prefix S and next coordinate i along the branch of y. The sibling at that split is true iff S forces i. It is a prime iff additionally no deletion of one coordinate from S would still force i. The split literal is essential automatically since freeing it includes y. Indeed freeing a preceding literal corresponds exactly to some hole agreeing on the rest of S and disagreeing at i. Thus the parent partition condition says for every ordering and every hole y there is a **minimal forced-bit event**: the next bit is forced by its prefix and the prefix is inclusion-minimal for that implication.

Let T be a minimal antecedent forcing i∉T. Then no z∈T is forced by T\{z}; otherwise adjoining z would not affect the agreeing family, and T\{z} would also force i. Therefore in any ordering of T every step is unforced. If T were not a key, some coordinate j would be unforced by T (and j≠i). Order T first, then j, then i. No step through j is forced. Coordinate i is forced but not minimal, because T alone already forced it. At every later step the prefix R contains T∪{i}; removing i leaves T, so the agreeing family after removing i is identical. Any later forced bit is therefore nonminimal as well. No event occurs, a contradiction. Thus **every minimal antecedent for any forced new coordinate is a key**. It follows that every non-key S has cl_y(S)=S, because any forced coordinate not already in S would have a minimal antecedent contained in S.

Let t_y be a smallest key size. It must be below n: if no proper set were a key, all proper prefixes would have identity closure and no order could have a forced-bit event. More strongly, **all t_y-sets are keys**. Start with any smallest key T. For t_y=0 the claim is automatic. Otherwise exchange any i∈T with any j∉T and call the exchanged set T'. If T' were not a key, read T' first, then i. No step through i is forced, since every prefix through T' is non-key and has identity closure. The prefix T'∪{i} now contains the key T and one extra coordinate j. All later steps are forced but nonminimal, because deleting j leaves the key T; if there are no later steps there is likewise no event. Contradiction. So a one-element exchange preserves being a smallest key, and the exchange graph on all t_y-subsets is connected. This proves the claim.

## 3. Binary geometry enforces the three classes

Choose y with t=t_y minimum over all holes. If t=0 then H={y}. Otherwise take any S of size t−1. It is not a key, so some other hole agrees with y on S. Such a hole cannot agree at any coordinate outside S because every t-set keys y. Hence it must be exactly the bitwise complement of y outside S and there is only one such other hole in the S-fiber. Call it z. Adjoining any one outside coordinate to S distinguishes z as well, so t_z≤t and in fact t_z=t by the minimal choice of t.

Consequently from a minimum-t hole, all vertices at Hamming distance n−t+1 are holes of minimum t, and any two distinct holes one of which has key size t must differ at least n−t+1 times. If 2≤t≤n−2, choose two distinct (n−t+1)-element flip sets differing by one exchange; both corresponding holes exist, but are Hamming distance two apart. This contradicts n−t+1≥3.

If t=1, y's antipode is a hole with the same key size, and no third hole can exist because it would agree with y or its antipode on some coordinate, contradicting a singleton key. If t=n−1, the minimum-key holes are closed under all distance-two flips; these generate exactly a parity class, and no opposite-parity hole can exist since it would be distance one from a hole of key size n−1. When n=2 these descriptions coincide. This proves necessity.

Conversely for a singleton H the prime faces are the n opposite fixed-coordinate facets. For antipodal holes, a prime fixes exactly two distinct coordinates, one excluding each hole, hence two faces for each unordered pair of coordinates. For a parity-class H, all primes are singleton vertices in the other class. In all three cases the normalized sum is exactly 1/2. The antipodal case is restricted to n≥2; at n=1 an antipodal pair is the entire cube and F is empty.

The computational replay independently checks upper and equality classifications on all truth tables through n=4, and random/structured samples through n=7. It does not replace any of the above proof.
