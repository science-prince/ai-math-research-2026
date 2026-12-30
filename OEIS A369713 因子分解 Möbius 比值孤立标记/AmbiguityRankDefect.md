# A369713: exact ambiguity rank and general marked-lift Möbius defect expansion

Authors: dot+GPT6.2Sol(max), Wider, 2026-12-30. Root independently reviewed the general argument and replayed the N≤17 prefix of the rank census. This is a structural reduction for the ordinary numerical factorization Möbius problem. It extends the earlier unique-value and one-leftover marker papers. No unrestricted or fixed-positive-d polynomial bound is claimed; the crucial common-ideal Möbius values remain to be bounded. No Lean/stock or official submission.

## 1. Exact collision degree and pointed lift

Let W be a nonempty finite multiset of integers ≥2, n=prod W, and choose a distinguished occurrence of numerical value w. Let U(W) be the actual numerical coarsenings, obtained by partitioning occurrences into nonempty groups and replacing each by its product, with groupings producing the same numerical multiset identified. Its order is further coarsening. It is exactly the upper interval of W in the registered factorization poset. The ordinary upper Möbius function μ(Y) is 1 on the one-factor top and the negative sum of μ on all distinct proper coarsenings otherwise.

For this marked W define its collision degree d(W,w) to be the maximum number of occurrences remaining outside two disjoint nonempty equal-product submultisets A,B of W with the distinguished occurrence in A. If no such collision exists set d=0. Full-support collisions also have residual count zero. This is an occurrence-based extremum (not simply the number of distinct factor values, prime factors, or numerical collision products). The earlier unique-value marker condition is exactly d=0; the one-leftover condition is d≤1. For a selected marker define A_w(Y) as the set of distinct admissible numerical values of the block containing the distinguished occurrence over all original groupings realizing Y. Call Y ambiguous if this set has size at least two. The ambiguity rank here means the **number of numerical factors |Y|**, the inverse convention to the usual rank above the minimal element. Let a(W,w) be the maximum |Y| among ambiguous numerical coarsenings, or zero if none.

Use the previous pointed lift poset P*: each pointed coarsening is a pair X=(m,S) with unique tagged occurrence of value m and a numerical untagged multiset S, retaining the tag during all coarsening groupings and identifying duplicate pointed pairs. Its numerical forget map πX={m}⊔S has image U(W). The order is well-defined, transitive by composition, and antisymmetric by strict loss of cardinality for proper merges; equal-valued untagged occurrences can always be matched bijectively while retaining the original distinguished tag. The upper interval of any pointed X is precisely its own pointed coarsenings. By the earlier pointed fiber argument (ultimately based on Mirzavaziri–Yaqubi, arXiv:2611.18194v1 Lemma 5/Theorem 6), its ordinary upper Möbius value in P* is
μ_*(X)=(-1)^|S| |S|!/∏ mult_S(a)!.
The actual untagged upper Möbius value μ(πX) can differ. The fiber F(Y)=π^{-1}(Y) has exactly one pointed lift for each distinct admissible mark value in A_w(Y); in particular |F(Y)|≤|Y|.

A useful monotonicity fact is that the collision degree cannot increase under a marked coarsening X∈P*: any disjoint equal-product collision among the occurrences of X containing its tagged occurrence expands to such a collision in original W under a fixed realizing W→X grouping (match equal values, tag to tag). Each leftover X occurrence represents a nonempty group of leftover W occurrences, so the original collision leaves at least as many occurrences as the X collision. Hence d(X,tag)≤d(W,w). This statement concerns each marked state separately and does not assume unambiguous numerical marks.

## 2. Exact ambiguity rank theorem

**Theorem 1.**
If d=0 then a=0. If d≥1 then
a(W,w)=d(W,w)+1.

Proof of the lower bound when d≥1. Choose a maximizing collision A,B of common product q leaving exactly d occurrences L. Pick one leftover occurrence b≥2. The two groupings A, B⊔{b}, remaining L−{b} singleton or A⊔{b}, B, same remaining singletons give identical numerical coarsening {q,qb}⊔(L−{b}), with q and qb distinct admissible mark values and exactly d+1 factors. Thus a≥d+1.

For the upper bound and absence of ambiguity at d=0, suppose an ambiguous Y has ℓ factors, and choose two distinct admissible marked values y,z. Choose two occurrence-level groupings of original W realizing Y, the first marks y, the second marks z. In the first grouping use A_y for the marked y-block and A_z for any chosen z-block. In the second use B_z for the marked z-block and B_y for any chosen y-block. These are disjoint pairs on each grouping side since y,z are distinct. In particular the original distinguished occurrence belongs to A_y∩B_z, and it does not belong to B_y or A_z. The remaining blocks in each grouping form ℓ−2 nonempty groups, so
|A_y|+|A_z| ≤ |W|−(ℓ−2),  and
|B_y|+|B_z| ≤ |W|−(ℓ−2).

The blocks A_y,B_y have equal product y; remove their common original occurrences. Their symmetric-difference sides form a disjoint equal-product collision containing the designated occurrence on A_y’s side, with both sides nonempty because the retained product on the marked side is at least w>1. Analogously B_z,A_z give such a collision containing the tag on B_z’s side. Write d_y and d_z for their numbers of leftover original occurrences. They are bounded by d, and exactly
d_y+d_z = 2|W|−|A_y△B_y|−|A_z△B_z|
       ≥ 2(ℓ−2)+2|A_y∩B_y|+2|A_z∩B_z|.
Consequently ℓ≤d+2. We must rule out the equality case, rather than simply assume a strict inequality.

Suppose ℓ=d+2. All preceding inequalities are equalities: d_y=d_z=d, A_y∩B_y=A_z∩B_z=∅, and all the remaining ℓ−2 blocks in each original grouping are singleton occurrences. Write T_A=W−(A_y⊔A_z) and T_B=W−(B_y⊔B_z) for these singleton occurrence sets. As numerical multisets both equal Y after removal of one occurrence of y and one of z. Define U=T_B\T_A, V=T_A\T_B, subtracting the actual common occurrences; U,V are disjoint original occurrence sets and have equal numerical multisets. Write U_y=U∩A_y, U_z=U∩A_z, V_y=V∩B_y, V_z=V∩B_z. These are partitions of U and V respectively.

If a numerical factor value occurs in both U_y and V_y, remove one such occurrence from each side of the disjoint equal-product collision A_y versus B_y. Neither belongs to the original tag, which lies in A_y∩B_z and therefore neither in T_A nor T_B. The remaining collision still contains the tag and both products remain equal and >1, hence both sides are nonempty. It leaves d+2 occurrences outside, contradicting maximality of d. Likewise no numerical value is common between U_z and V_z. Now fix any numerical value a. If its four multiplicities in U_y,U_z,V_y,V_z are r,s,t,u, they satisfy r+s=t+u, r·t=0, s·u=0. If r,s are both positive then t=u=0, contradiction. If r>0, then s=t=0 and u=r; if s>0 then r=u=0 and t=s; if neither positive all four zero. Thus as numerical multisets U_y=V_z and U_z=V_y.

Put E=A_y∩B_z and F=A_z∩B_y. By the disjoint same-value intersections, A_y=E⊔U_y, B_z=E⊔V_z, A_z=F⊔U_z, B_y=F⊔V_y. Consequently
y=prod(A_y)=prod E·prod U_y=prod E·prod V_z=prod(B_z)=z,
a contradiction. This excludes ℓ=d+2. Therefore any ambiguous Y has at most d+1 factors. A one-factor Y cannot be ambiguous, so d=0 forces no ambiguous Y; for d≥1 the lower construction reaches the bound. This proves the exact maximum theorem without assumptions on primality, multiplicities or numeric overlaps. For d=1 it recovers the earlier coatom-only criterion; for d≥2 it controls the entire ambiguity rank, not just pair-merger rank.

## 3. Exact ordinary Möbius correction for arbitrary forget fibers

This theorem removes the former coatom-only assumption. The upper values in the formula are the ordinary μ of the actual numerical factors and are not presumed known or alternating in sign.

Define δ(X)=μ(πX)−μ_*(X) for **every** pointed X∈P*, including cases with multiple numerical mark values. For Y∈U(W) let
m_X(Y)=#{Z∈F(Y): X≤Z}.
We have m_X(Y)>0 iff πX≤Y. One implication is forget monotonicity. For the other, take a realizing grouping of the numerical occurrences of πX into Y, and match equal-valued occurrences bijectively so that one occurrence of X's marked value is assigned the tag. This determines one marked block in Y and hence a pointed lift Z∈F(Y) with X≤Z. In particular when Y=πX only X itself is above X in that forget fiber, since all members have identical factor count and proper pointed coarsening strictly decreases factor count.

The ordinary upper Möbius recurrences include the top as
Σ_{Z≥X in P*} μ_*(Z)=1_{X=top},
Σ_{Y≥πX in U(W)} μ(Y)=1_{πX={n}}=1_{X=top}.
Therefore, grouping the first sum of numerical μ(πZ) by forget fiber and subtracting,
Σ_{Z≥X in P*} δ(Z)
 = Σ_{Y∈U(W)} μ(Y)[m_X(Y)−1_{m_X(Y)>0}].              (1)

For each Y and each subset I⊆F(Y) with |I|≥2, define the common lower ideal
D_I={Z∈P*: Z≤T for every T∈I}.
It is a genuine lower ideal (not necessarily principal), containing the original pointed bottom. Adjoin a new formal maximum * to D_I to form D_I^+, and set
f_I(X)=μ_{D_I^+}(X,*) for X∈D_I, and f_I(X)=0 outside D_I.
The defining Möbius recurrence including the new top's value1 implies
Σ_{Z≥X in P*} f_I(Z)=−1_{X∈D_I}.                     (2)
If X∉D_I, no upper Z can be inside this lower ideal, so the sum really is zero. If X∈D_I it is precisely the sum over its upper interval within D_I before adding the top.

The elementary finite inclusion-exclusion identity
m−1_{m>0}=Σ_{j=2}^{m} (−1)^j binomial(m,j)
holds also at m=0 (empty sum) by the binomial theorem. The right side applied to the m_X(Y) accessible lifts is equivalently
Σ_{I⊆F(Y), |I|≥2} (−1)^|I| 1_{X∈D_I}.                (3)
All the subset choices refer to distinct numerical marked lifts, not to occurrence-level realizations or labels.

**Theorem 2 (exact general defect expansion).** For every pointed X,
μ(πX) = μ_*(X) − Σ_{Y∈U(W)} μ(Y)
                 Σ_{I⊆F(Y), |I|≥2, X∈D_I} (−1)^|I| μ_{D_I^+}(X,*).      (4)
Proof: use (2) to sum the proposed right-side correction over all Z≥X in P*, and interchange the finite sums. This gives (1) by (3), because the minus sign in (4) cancels the minus sign in (2). On a finite poset a function is uniquely determined by its sums over principal upper sets: start with maximal elements and recursively subtract all proper upper terms. Thus (4) equals the actual δ(X) exactly. No general sign assumption is used. If Y is not ambiguous then its inner sum is empty. For any term at X with |I|≥2, Y is a proper numerical coarsening of πX, since a same-cardinality comparable pointed state must be identical and hence X cannot lie below two distinct same-cardinality lifts. In particular the equation is a triangular reduction rather than a tautological occurrence of μ(πX) on its right.

Special case: all ambiguous Y are coatoms. Every such F has two distinct lifts, μ(Y)=−1, and (4) becomes δ(X)=Σ_Q μ_{D_Q^+}(X,*), the exact earlier coatom quotient correction. Here it applies to arbitrary higher-rank ambiguity, including overlaps among different I and multilift fibers, by explicit inclusion-exclusion and linearity.

## 4. Rank-limited generators of the common lower ideals

Fix a numerical ambiguous Y of factor count ℓ, and I⊆F(Y) of cardinality h≥2. For any X∈D_I, fix one occurrence-indexing of its factors with the tag distinguished. For each T∈I choose a pointed grouping of these same occurrences realizing the order X≤T, respecting the tag (equal numerical values can be matched to the fixed indexing independently for each grouping). Each grouping has ℓ nonempty output blocks; give its blocks arbitrary labels from {1,...,ℓ}, distinguishing the tagged block. Assign each occurrence of X its h-tuple of group block labels, one coordinate for each T∈I. Partition the occurrences by equality of this tuple, discard empty classes, and replace each nonempty tuple class by its product; the class containing the distinguished original occurrence carries the tag. This is a pointed coarsening Z of X, and it is in P* by composition. Merging tuple classes that have the same label in the coordinate for T recovers that exact marked grouping T, because each tuple class is contained in the corresponding T-block, and the unique class holding the tag merges into the tagged T-block. Thus Z≤T for each T∈I, so Z∈D_I. The construction uses at most ℓ^h nonempty tuple classes.

Consequently every maximal element (principal lower-ideal generator) of D_I has at most ℓ^h factors: apply the construction to that maximal element, for which any coarser pointed Z within D_I must be itself. Every X∈D_I lies below an element of this bounded cardinality, and hence below a maximal generator. By Theorem 1, if the original collision degree is d≥1, any ambiguous Y has ℓ≤d+1 and h≤ℓ, so a uniform bound on generator factor count is
(d+1)^(d+1).
For every fixed d, this gives an explicit degree-dependent rank bound on the generating elements of all common lower ideals in (4). It does **not** bound their augmented Möbius values: the ideals can have many generators or complicated common intersections from refinements far below the generators. It does not assert the ideals are principal. The d≤1 case previously had genuinely principal common ideals for the ambiguous coatoms; this additional argument only gives the general generator count/rank reduction.

## 5. Precise conditional fixed-d growth reduction

Fix d≥1. For every ambiguous Y of at most d+1 factors, the number of its distinct numerical coarsenings is at most Bell(d+1), since U(Y) is the numerical quotient of the ordinary set partitions of at most d+1 labeled occurrences. The absolute value of its ordinary μ(Y) is at most the number of chains from Y to top; this follows by the finite alternating chain expansion of Möbius inversion (or expand the defining strict-upper sum), with each chain counted once. A chain has a distinct subset of poset elements, so this number is at most 2^{Bell(d+1)}, an explicit finite constant depending only on d. This does not give the exact μ(Y) in (4), but bounds the absolute coefficients uniformly for fixed d, without a sign conjecture.

There are at most H(n)≤n² numerical factorizations of n, where H counts ordered factorizations, since every numerical factorization admits at least one ordered list and the usual H(n)≤n² induction holds. Each ambiguous fiber has at most d+1 values and thus at most 2^{d+1} subsets I to consider. Also the pointed leading absolute value N(X) at the original bottom is at most H(n) by prepending its marked value to each unmarked order.

For any fixed d, if one could bound all the augmented common-lower-ideal Möbius values |μ_{D_I^+}(X,*)| occurring in (4) by n^{c_d} at original marked bottoms of collision degree ≤d (with some universal constant c_d≥0 depending only on d), then the above gives
|μ(W)|≤ n² + 2^{d+1+Bell(d+1)} n^{c_d+2}.
Summing over at most n² distinct numerical W with such a marker (choose one qualifying marker per W, not all occurrences) would bound their total contribution by n^4+2^{d+1+Bell(d+1)}n^{c_d+4}, a polynomial for every fixed d. This is a conditional reduction to the common-lower-ideal Möbius problem, not a proof of the missing hypothesis, and it supplies no bound uniform in unrestricted d. Previous d=0 and d≤1 theorems remain the only unconditional new marker degree cases in this series. Exact finite diagnostics suggest more structure for d=2 but are not offered as proofs.

## 6. Two independent computational validations

### 6.1 Exact rank theorem, including maximum-witness construction

Python enumerates pointed numerical coarsenings by exact recursive pair merges. Its collision degree enumerates all numerical submultisets A excluding the mark and independently minimizes the cardinality of an opposite equal-sum B in the complementary occurrences using a subset-sum dynamic program. For a maximizing collision with positive d, it explicitly constructs the d+1 factor ambiguous Y and checks both marks. The independent JS engine enumerates coarsenings by assigning occurrences directly to existing/new untagged blocks or to the tagged block at each step, deduplicating the pointed pairs; its collision degree is instead the maximum leftover occurrence count at signed difference zero, obtained by a signed-difference DP assigning each occurrence to the plus, minus, or leftover group, with the tag fixed on plus. Both compare the exact d with the exact maximum ambiguous numerical factor count for each selected marker and validate the lower witness.

The pure exponent input domain is all 2713 partitions of N=1,...,20 (for any prime base), with 8266 distinct marker values checked across those W. The exact common distribution by collision degree is 0:1700,1:591,2:934,3:1042,4:1031,5:859,6:677,7:482,8:345,9:225,10:152,11:93,12:61,13:34,14:21,15:10,16:6,17:2,18:1. Both source executions actually completed EXIT0 and every marker satisfied a=0 iff d=0, otherwise a=d+1. Canonical line digest of [N,W,w,d,a] is 03f5f643731926d8f50ea9f07fd3cc7a378fca37f68616e0d41f1d9b42f1ecaf in both engines. Root independently checked all 1211 partitions and 3370 marker values N≤17 using direct pointed placement and independent DP, with exactly matching restricted distribution 0:869,1:320,2:419,3:459,4:392,5:315,6:217,7:151,8:93,9:61,10:34,11:21,12:10,13:6,14:2,15:1.

### 6.2 General defect (4) and all generator rank checks, at every pointed state

The Python engine independently builds both ordinary numerical and pointed coarsening posets by pair merging and computes ordinary Möbius values in each by the full defining recurrence. For every ambiguous Y and every lift subset I of size≥2, it computes the exact entire common lower ideal D_I, computes f_I by its augmented recurrence, enumerates maximal elements, checks the |Y|^|I| bound, and sums the right side correction at every pointed state (including states with duplicated numeric fibers). JavaScript constructs the same posets using direct occurrence-to-block assignments, independently evaluates Möbius recurrences, D_I ideals, maxima and the entire correction. Both compare (4) to the actual difference of the two ordinary Möbius recurrences, not to a presumed formula for μ(Y).

Domain: all pure positive exponent partitions N=1,...,12, plus four two-prime factor-multiset examples encoded with exponent vector (a,b)↦a+32b (nonnegative coordinates, each total <32, so all subset/group sums have no carry and exactly model product of distinct prime powers). The four vector examples represented are (p,q,pq,p²,q²); (p,p,q,q,pq); (p,p,p²,q,q²,pq); and (p,q,p²,q²,pq,p²q). Totals: 275 W, 637 distinct marker choices, 18632 pointed states (counted per choice), 9562 subsets I and their D_I maxima, 4760 actual nonzero pointwise δ values, maximum observed generator factor count12. Both exact runs completed EXIT0 and identical JSON canonical digest e315215f26789bf7724a967fe09a877f535350e3336acca8d94348f39467ba65. That digest includes each numerical W, marker, full pointed/fiber counts, every D_I size, maximum generator cardinality and bottom f_I, and the full pointwise δ list. Neither finite test proves the structural theorem; they independently confirm its exact formulas in cases with nonzero defects and complex repeated numerical fibers.

## References and novelty scope

The tagged coarsening method and ordinary signed factorial value are founded on Mirzavaziri–Yaqubi, arXiv:2611.18194v1 Lemma 5/Theorem 6; our earlier ratio-isolated, unique-value, and coatom-only defect theorems were separately archived. Related prior work by Kapre, [reverse-column partial](https://github.com/sarveshkapre/discoveries/blob/main/solves/reverse-columns/README.md) and [word-band](https://github.com/sarveshkapre/discoveries/blob/main/solves/word-band/Range.lean), addresses a different filter/row recurrence and short-residual conditions. General inclusion-exclusion and finite Möbius inversion are classical. The structural contributions here are the exact collision-degree/ambiguity-rank equality, its detailed endpoint argument, and this pointed-fiber common-ideal form of the correction with precise degree/rank generator control and conditional growth consequence. No claim of first invention of incidence-algebra identities or absolute historical priority; no new disproof of the already false sign clause or official sign hypothesis. The augmented common-ideal values themselves remain open targets, and a global bound uniform in d remains unproved.
