# Closing the finite gap for two distinguished coordinates in A109385

Scope: exact equality of two maximum prime counts **within a specified subclass**, now in every dimension. The unrestricted OEIS A109385 conjecture is not solved. For m ordinary coordinates plus two distinguished coordinates, the subclass consists of truth sets whose four ordinary cofactors depend only on ordinary Hamming weight. Every symmetric function belongs. The result is
    max_{four arbitrary rank rows} primeCount = S(m+2),
where S(n) is the symmetric optimum. This manuscript fills m=0 through 119 using exact discrete computation and reductions; [earlier personal PR #278/R68](https://github.com/science-prince/ai-math-research-2026/pull/278) already proves m≥120, including rigidity. It uses R65's previously established nine-face central geometry and R68's prefix induction structure. Neither is new here. The all-dimensional conclusion combines those prior results with the finite gap proved here. [Prior #321](https://github.com/science-prince/ai-math-research-2026/pull/321) already supplied the signed-bulk chain averaging theorem on paper, so the resulting subclass bound also applies when the ordinary cofactors are all diamond-closed under one shared orientation, after excluding two distinguished bits.

## 1. Exact score and direct DP for m=0..28

Write the four ordinary rank rows U_v, v∈{00,01,10,11}, and let W_m(a,b)=C(m,b)C(b,a). For a special face s of the distinguished two-cube, take the intersection of its rows. Each maximal interval [a,b] of consecutive accepted ranks contributes W_m(a,b) if and only if it is not contained as a true interval in any immediate larger special face. This tests all prolongations in either block: a larger cube can be reached by freeing a single fixed bit first. The row interval boundaries test the ordinary bits; the next special faces test the remaining fixed bits.

The DP state before rank k is the four start-ranks of active row intervals ending at rank k−1, or an inactive sentinel per row. The old active rows are a mask A. At rank k choose all 16 possible new active masks B. For each special face s⊆A, its current intersection interval begins at the maximum of its active corners' starts. It ends at k−1 iff s is not a subset of B. If it ends, a larger special face can contain that interval iff all its corners were active at rank k−1 with starts no later than s's start. This property only uses the current four starts. Charge exactly the appropriate W at that transition. Update starts for retained and new active rows; after m append a single false sentinel to finish all remaining runs. Thus the DP compares every possible row quadruple and obtains the exact maximum.

The independent runner enumerates all masks outright at m=0..4 and reconstructs rank run intersections and parents directly. In all m=0..28 the DP gives exactly S(m+2), also computed by the separate one-row weighted interval schedule. The implementation forms every binomial via BigInt, then uses exact safe integers for these dimensions. Each score of any prefix is nonnegative and at most 9·3^m (nine special faces, at most all ordinary faces true); even counting every active interval as closed has the same bound. This is safely below 2^53 for m≤28. This stage asserts the optimum value, not uniqueness for these small m.

## 2. Forcing every central prime and then the balanced center, m=29..119

Set c=ceil(m/2). Let D_m(j) be the maximum single-row score using only ranks 0..j, with D_m(j)=0 for j<0. It is the maximum of D_m(j−1) and W_m(a,j)+D_m(a−2) over 0≤a≤j. In particular D_m(m)=S(m). Denote S=S(m+2) and G=S−8S(m).

The entire score associated with each of the nine special faces is at most S(m): its contributing ordinary intervals are a subset of the separated true runs of its row intersection. A global optimizer scores at least S, so every special face must contribute at least G. Without a contributing run through rank c its score is at most D_m(c−1)+D_m(m−c−1), by reflecting the right half. The exact integer certificate proves G exceeds this bound for all m=29..119. Therefore all nine faces have a contributing central run.

From R65's square geometry, here is the short reason this forces a simple endpoint representation. Adjacent corner runs cannot contain each other or the smaller corner would not contribute, so starts and ends are strictly ordered in the same direction on every edge. A corner of largest start and a corner of smallest end cannot coincide (their neighbor would violate the preceding ordering) and cannot be adjacent (their edge would coincide with the whole-square interval and would not contribute). They are therefore opposite and unique. Using ordinary end deficiencies z=m−b, label the bottom corner (a,z) and opposite top (A,Z). Then A≥a+2, z≥Z+2 and the two middle corners (u_i,v_i) satisfy a<u_i<A and Z<v_i<z. The nine central interval pairs are
    (a,z), (A,Z), (A,z),
    (u_i,v_i), (u_i,z), (A,v_i), for i=1,2.
These follow by intersecting the relevant corner intervals. This normalizes labels by flipping distinguished coordinates only.

For a central interval with pair (x,y), the entire contribution of that special face is at most
    U(x,y)=W_m(x,m−y)+D_m(x−2)+D_m(y−2).
Any other contributing interval is separated from the central interval by at least one missing rank in the face's intersection, and the two tails are bounded by their independent symmetric one-row optima. Hence each of the nine pairs must satisfy U≥G. For fixed extremes (a,z,A,Z), enumerate admissible middle pairs (u,v) and maximize U(u,v)+U(u,z)+U(A,v) independently. Two copies of the maximum is a valid upper bound, even when the optimizing middle pairs repeat. Add the three extreme/whole-square terms. The exact integer certificate shows the result is less than S for every unbalanced feasible set of extremes in all 91 dimensions. Balanced here means A−a=z−Z=2 and the triple (A,m+2−A−z,z) differs by at most one between parts. In that case both middle endpoints are forced. The original four central rows are exactly one balanced full-weight interval after optionally flipping the distinguished coordinates.

## 3. Finite verification of R68's cap induction throughout this gap

After the balanced full interval [A,C], the left prefix has full cap B=A−2 (row v at ordinary cap B−|v|); after reflecting all inputs the right prefix cap is B=m+2−C−2. Both B≤ceil((m+2)/3)−2 and 3B+1≤m. The maximal accepted central intervals of neighboring rows have starts and ends shifted by one. The omitted preceding/following rank in each row ensures no earlier run can overlap a neighboring terminal run. Thus within a face (a connected special cube), a common true rank cannot mix earlier/central/later regimes, and a run cannot switch regimes with rank. Immediate special prolongation tests likewise remain in the same regime. The central and two independent prefixes therefore add exactly, as in R68.

Here are the finite cap checks using the same R68 terminal-block logic but exact dimension-specific margins. Put K_j=max_a W_m(a,j), T(j)=5·∑_{b≤j}K_b (zero for j<0). At most 5 prime intervals can end at any rank from the 1,1,2,1 bound as active square corners are revealed in increasing start order; at most 1 and 4 end at B and B−1 respectively. The balanced full terminal block has score
    Q=C(m+2,B)C(B,floor(B/2)).
Its top two ordinary endpoint layers score
    Q1=K_B + 2[W_m(floor(B/2),B−1)+W_m(floor(B/2)−1,B−1)],
and the third layer score is Q−Q1. In this expression either balanced first start gives the same top-two value.

For each of the 1,699 cap pairs m=29..119 and B=6..ceil((m+2)/3)−2, the exact comparisons are as follows:
1. No corner at B has upper 4 K_(B−1)+T(B−2)<Q.
2. Fewer than four runs at B−1 gives K_B+3 K_(B−1)+T(B−2)<Q.
3. Top start c_0≥B−2 gives max_{c_0≥B−2} W_m(c_0,B)+4 K_(B−1)+T(B−2)<Q.
4. With the four terms at B−1, the top two layers are bounded by Q1: those terms must be the two middle corners and their edges to 00, and their starts must be smaller than 00's start for the fixed corner to contribute. If 11 is absent at B−2 there is no term ending there and T(B−3)<Q−Q1.
5. If 11 is present at B−2 but supplies at most three terms, no term ends at B−3 (all rows active there are still active at B−2), and 3K_(B−2)+T(B−4)<Q−Q1.
6. All nine terminal runs now have top start c_0≤B−3, two intermediate starts u,v<c_0, and bottom start w<min(u,v). For every nonbalanced pair (c_0,w), the maximum terminal score plus T(c_0−2) is strictly less than Q; for fixed pair use
    W_m(c_0,B)+2W_m(c_0,B−1)+W_m(c_0,B−2)+W_m(w,B−2)
      +2 max_{w<t<c_0}[W_m(t,B−1)+W_m(t,B−2)].
All other runs end at most c_0−2, since at least one corner lies in an earlier run separated from its terminal run. If c_0 is balanced and w=c_0−2, there is only the one possible intermediate start u=v=c_0−1, exactly the symmetric terminal block. The union caps force the indicated endings; no other terminal rank can contribute in the top three layers.

These checks force a balanced terminal block. Removing the block leaves an earlier prefix with full cap c_0−2 and score additive by the same adjacent-row gap argument. For B≤5, adapt the credited R68 exact base enumeration: all 1,118,482 row masks are scored as Σ L_b C(m,b). Substitute m=29+t and use Vandermonde; the vectors of coefficients of C(t,j) are bounded coefficientwise by those of the selected symmetric mask. All ties at t=0 are already symmetric; the comparison for all t≥0 is exact. Thus finite strong induction over B proves optimal tails are symmetric. We also replay 2,275 explicit prefix comparisons to the independent symmetric DP and check the final balanced-center computation against S(m+2) in all 91 dimensions.

Together these three parts fill m=0..119. The earlier R68 result supplies m≥120. Therefore the symmetric optimum is an exact all-dimensional answer in the two-distinguished-coordinate subclass, and the finite gap argument also forces symmetry up to distinguished-bit complements for m≥29. This is computationally proved for the finite ranges, not claimed to be fully Lean formalized. Broader signed-bulk comparison applies as in #321. The arbitrary fully binate case of A109385 remains open.
