# Exact symmetric maximum and the structure of maximizing profiles

A symmetric Boolean truth set is determined by its true ranks. Write
    W_n(a,b)=C(n,a) C(n−a,b−a)
for the number of prime faces contributed by a maximal consecutive true run [a,b]. A face [L,U] internal to a full run is prime exactly when its minimum and maximum ranks are that run's endpoints; choose L and then the extra elements of U. No such interval can cross a false rank, so prime counts add over runs. This paper analyzes all maximizing rank profiles, not general Boolean truth sets.

Let B_n(k)=0 for k<0, and for k≥0 set
    B_n(k)=C(n,k) C(k,floor(k/2))+B_n(ceil(k/2)−2).
Put w=floor(n/3), a=floor((n+1)/3), c=floor((n+2)/3). The exact symmetric maximum is
    n!/(a! w! c!) + B_n(a−2) + B_n(c−2).                      (A)
This is the formula listed at OEIS A109385. We give a structural proof, independent of large enumeration, and do not claim novelty/priority or the equality of that sequence to the unrestricted one. In particular the registered asymmetric remainder stays open.

## 1. Gaps are isolated and run caps

As a preliminary, every false rank has a true neighbor: otherwise filling just this rank with all its vertices adds isolated true points, all prime, without intersecting any former true run. End gaps thus have length at most one; interior gaps have length at most two. Write ℓ=b−a for a run's width, ignoring possible other runs. Shortening it at the bottom, when ℓ>0, multiplies its score by ℓ/(a+1); shortening it at the top multiplies it by ℓ/(n−b+1). Neither can improve the optimum, so the run caps are ℓ≤a+1 and ℓ≤n−b+1. The caps remain true for ℓ=0.

An interior length-two gap is impossible. If missing t,t+1 separate a left run ending t−1 (width ℓ) and a right run starting t+2 (width r), set v=n−t. Filling t alone does not merge runs and multiplies the left score by (v+1)/(ℓ+1), requiring ℓ≥v. Filling t+1 alone similarly requires r≥t+1. The run caps give 2ℓ≤t and 2r≤v−1, which contradict these requirements. Thus any two neighboring runs are separated by exactly one missing rank.

## 2. The wider neighboring run dominates the opposite margin

Suppose the missing rank is t, the left and right run widths are ℓ and r, and v=n−t, u=t. Orient by reflection so ℓ≤r. If r>0, we claim
    r ≥ u.                                                  (B)
The run caps give u≥2ℓ and v≥2r. Write L,R for the positive scores of the left and right runs. Dropping true rank t−1 while filling t loses L(1−ℓ/(v+2)) and gains R(u−r)/(r+1) by expanding the right run. Dropping t+1 while filling t instead gains L(v−ℓ)/(ℓ+1) and loses R(1−r/(u+2)). These are exact shape ratios; if the first left singleton disappears, the same ℓ=0 expression gives its entire loss. Both rank transfers preserve other runs and leave a false rank between the altered runs.

Suppose r<u, put s=u−r≥1 and combine the two non-improvement inequalities:
    (v−ℓ)s(r+s+2)(v+2) ≤ (ℓ+1)(r+1)(s+2)(v+2−ℓ).           (C)
As the left-to-right ratio increases strictly with v and with s, check first at v=2r and s=max(1,2ℓ−r). For v this follows from
    (v−ℓ)(v+2)/(v+2−ℓ)=v−2ℓ/(v+2−ℓ);
for s use the positive factors s/(s+2) and r+s+2.

If r≥2ℓ−1, then s=1. The left minus right difference of (C), divided by r+1, becomes
    4r²+(6−8ℓ)r+3ℓ²−9ℓ−6.
This increases for r≥ℓ, and at r=2ℓ−1 its value is 3ℓ²−5ℓ−8>0 for ℓ≥3. For ℓ=0,1,2 check the quadratic directly; the only nonpositive pairs are (ℓ,r)=(1,1),(1,2),(2,3). If r≤2ℓ−2, s=2ℓ−r≥2. The same difference divided by (r+1)(ℓ+1) becomes (3s−2)(2r−ℓ)−2s−4. It is positive for ℓ≥3, since 2r−ℓ≥3 and s≥2; the only remaining nonpositive pair is (2,2). Restoring possible larger v or s to these four pairs using strict monotonicity leaves exactly
    (ℓ,r,u,v) = (1,1,2,2), (1,1,2,3), (1,1,3,2),
                  (1,2,3,4), (2,2,4,4), (2,3,4,6).
For example (1,1) already fails (C) at (s,v)=(3,2),(1,4),(2,3); the pairs with equality at the minimum cannot grow; for (2,3) the next choices (s,v)=(2,6),(1,7) both fail. These finite check boundaries establish completeness.

None of the six can be optimal. The first has two runs [0,1] and [3,4], score 8, below [1,3]'s 12 in n=4. The reflected n=5 pair has total 25, below 32 from ranks {0,2,3,5}. The n=7 case [1,2] and [4,6] scores 147, below 218 from [0,1],[3,5],{7}. The n=8 case [1,3] and [5,7] scores 336, below 576 from [0,1],[3,5],[7,8]. The n=10 case [1,3] and [5,8] scores at most 2881 (including optional singleton 10), below 4300 from [0,1],[3,6],[8,9]. This proves (B).

The case ℓ=r=0 occurs only for n=2 among optimum profiles with adjacent runs. If u,v≥2 a full fill would merge both singleton runs into [t−1,t+1] whose score exceeds twice either (ratios C(v+1,2), C(u+1,2)). If u=1,v≥2, changing the ranks {0,2} run pair into [1,2] strictly improves it, since 2C(n,2)>1+C(n,2); reflect for v=1. Hence, beyond the small case n=2, consecutive runs never have equal widths: for an equal positive width, applying (B) to both orientations contradicts the run caps. In every adjacent pair the larger width is at least twice the smaller, because it is ≥u and u≥2ℓ in the orientation with the smaller on the left.

## 3. Unique peak and its balanced shape

For n≥3 the width sequence strictly increases to a unique peak then strictly decreases (either side can be empty). Since consecutive widths differ, otherwise there would be an interior local valley. If the valley occupies ranks [a,b], the larger neighbor to its left would have width at least n−a+1 by (B) applied in reflected orientation to the gap at a−1, and the neighbor to its right at least b+1 by (B) at b+1. Their sum is ≥n+(b−a)+2, impossible for two disjoint intervals of the rank set. A single run also gives a unique peak.

Write its shape as (a,w,c), with width w=b−a and c=n−b. The caps give w≤a+1 and w≤c+1. If the peak has a neighbor to its left, (B) gives w≥a−1, and if not then a≤1 by the end-gap condition, so also w≥a−1. Similarly w≥c−1. Thus a,c differ by at most two, and both differ from w by at most one.

If a,c differ by two, reflect to a=w−1,c=w+1, so n=3w and w≥1. Shift [a,b] to [a+1,b+1]. It gains its old score divided by w, since the ratio is c/(a+1)=(w+1)/w. Drop the first right-hand run if one exists; the modified peak will not touch any remaining run. An old right-hand next run starts at 2w+1 and has some width q. The fraction of the old peak score lost by dropping it is exactly
    C(w−1,q)/C(2w+1,w) ≤ 2^(w−1)/C(2w+1,w) < 1/w.
For the last bound group 2w of the elements as w pairs and leave one extra. The w-subsets picking one from every pair contribute 2^w; those using the extra, omitting one entire pair and picking one from every other pair contribute w·2^(w−1) more. Thus C(2w+1,w)≥(w+2)2^(w−1). This makes the shift strictly improve the score even after dropping the right-hand run, contradiction. The case without a right-hand run strictly improves without any loss. All three peak shape parts therefore differ pairwise by at most one. In particular every optimal symmetric profile for n≥3 has a run attaining the largest possible multinomial single-run score.

## 4. Exact maximum by balanced left and right tails

A run to the left of the peak ends at some k. If it has a preceding run, its width k−a is larger than that predecessor's width. Apply (B) to the gap a−1 to get k−a≥a−1, while shortening the run at its bottom gives k−a≤a+1. Its a is therefore either floor(k/2) or ceil(k/2), and the run contributes exactly C(n,k)C(k,floor(k/2)). The preceding tail ends at a−2 by the one-gap theorem. If there is no preceding run, its contribution, even if not balanced, is bounded above by the same largest binomial factor. The right tail reflects to this statement. The domain of these tail ends lies in k≤floor(n/2), where B_n(k) is nondecreasing: both factors in its main term there are nondecreasing and its smaller recursive argument is nondecreasing.

Inductively a left tail ending at k contributes at most B_n(k): the balanced start cannot exceed ceil(k/2), and moving that bound up can only increase the maximum available earlier tail. The no-predecessor case just uses the main-term bound. Conversely B_n(k) is realized by choosing the run [ceil(k/2),k] and recursively realizing B_n(ceil(k/2)−2), using exactly the required false ranks for separations. This construction does not need any previously asserted optimality of shorter prefixes.

At a balanced peak [a,a+w], tail allowances are a−2 and c−2 (reflected). The peak multinomial is independent of the permutation of the balanced triple. Use the largest two margins for a,c, since B_n is nondecreasing; hence choosing w=floor(n/3), a=floor((n+1)/3), c=floor((n+2)/3) simultaneously maximizes the two tail allowances. Construct both greedy tails and this peak to attain the upper bound (A). At n=0,1,2, direct run-profile enumeration gives maxima 1,1,2, agreeing with (A). All tied true-rank sets are respectively {0}; {0}, {1}, {0,1}; and {0,1}, {1}, {1,2}, {0,2}. The n=2 two-singleton optimizer is the stated exception to the universal peak characterization.

The exact dynamic-programming replay below compares this formula and constructed witnesses with independently optimized symmetric profiles. Its results do not resolve, test, or restrict the genuinely asymmetric target except by determining the comparison value exactly.

## 5. All maximizing profiles, and exact neighboring widths

For n≥3 the preceding inequalities also characterize all optimizers. In the domain used for tails, B_n(k) is strictly increasing as k rises from −1 to floor(n/2) for n≥3: the main-term balanced binomial factor strictly increases for k≥1 except the first transition k=0 to 1, when C(n,k) increases; the child term never decreases. One may stop at the smaller actual domain if floor(n/2) is not attained. Thus at the peak one must leave both largest balanced parts as margins, and the width must equal floor(n/3). Indeed, if a larger balanced part is used for width when the parts differ, a leading tail allowance falls from m−1 to m−2, m=floor(n/3)≥1, and loses a strict amount. The two possible orders of the prescribed margins correspond to reflection.

Within any maximizing tail, the score must attain B_n(k) exactly at its tail allowance k. If k≥0 there is an actual final run ending at k; otherwise either the positive bound is not attained or two false ranks would lie before the next true run. If that run has a predecessor, the balanced bottom was proved above. If it has no predecessor but is not balanced, its score alone is strictly below the main term; hence that too cannot attain the bound. At k even the balanced bottom is unique. For odd k≥3 the smaller balanced bottom loses one unit of prefix allowance versus ceil(k/2), and the corresponding B_n allowance is strictly smaller. Thus each run ending k≥2 must start at ceil(k/2) and recurse at ceil(k/2)−2. For k=1 either [0,1] or singleton {1} attains B_n(1)=n, with no earlier tail; for k=0 singleton {0} is unique. Every combination of those terminal choices (and reflecting the peak margins when distinct) attains the whole optimum, since the construction has exactly the prescribed additive score and separation.

Consequently, in every one-rank gap of an optimal profile n≥3, orient the narrower run left and the wider run right, with missing rank u. The wider run's width is in {u,u+1}: if it is a nonpeak tail run its start is u+1=ceil(k/2) and its width floor(k/2); if it is the peak, the left margin u+1 is either the peak width or one more than it. The preceding narrower run ends at u−1 and therefore has width floor((u−1)/2), except that at u=2 it may make either terminal k=1 choice. In particular a smaller width two forces u=5 or u=6. These statements concern symmetric optimizers only, not arbitrary asymmetric neighborhoods.
