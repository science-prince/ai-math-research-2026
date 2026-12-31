# Two-bit graph selectors: affine derivatives, the three-value obstruction, and block weights

**Research stage only.** This is an independent partial theorem for the planar-tiling end of the K=4 reduction. It does not prove the conjecture for arbitrary two-bit graphs. The universal structural arguments below are paper proofs; only the elementary finite masks and block-weight counts are checked in standalone Lean.

## Linear selectors and their exact space of affine-compatible values

For f:U→F_2², with dim U=m, write Γ_f={(u,f(u)):u∈U} and define
\[
 R_h=\{f(x+h)+f(x): x\in U\}.
\]
A linear map L:U→F_2² with L(h)∈R_h for all h gives a genuine linear subspace \(\{(h,L(h)):h\in U\}\) of codimension **two** inside Γ_f+Γ_f. For arbitrary h and y, the definition of R_h is exactly equivalent to (h,y) belonging to this graph sumset.

Write g_1,g_2 for the two scalar coordinates of f and g_3=g_1+g_2. For i=1,2,3 let K_i⊂U consist of the directions having constant scalar difference \(g_i(x+h)+g_i(x)\), and denote the value by \(\lambda_i(h)\). The identity
\[
\Delta_{h+k}g_i(x)=\Delta_hg_i(x+k)+\Delta_kg_i(x)
\]
shows that each K_i is a subspace and \(\lambda_i:K_i\to\mathbb F_2\) is linear. The intersection of any two K_i lies in the third, and their three values add to zero on the common intersection.

Let C be the set of L=(L_1,L_2) satisfying **all** constant-coordinate derivative constraints:
\[
 L_1(h)=\lambda_1(h)\ (h\in K_1),\quad
 L_2(h)=\lambda_2(h)\ (h\in K_2),\quad
 (L_1+L_2)(h)=\lambda_3(h)\ (h\in K_3).
\]
Identify L with a linear functional on U⊕U by (x,y)↦L_1(x)+L_2(y). The constraints prescribe one functional on
\[
 W_0=(K_1,0)+(0,K_2)+\{(h,h):h\in K_3\}.
\]
Indeed, a zero expression (a,0)+(0,b)+(c,c) has a=b=c in the common intersection, where the three prescribed values add to zero. Extend the prescribed functional from W_0 to U⊕U to prove C nonempty. The space of differences of elements of C is precisely the annihilator of W_0.

**Exact value lemma.** For each h∈U, \(\{L(h):L\in C\}=\operatorname{aff}(R_h)\).
To see this, the first coordinate of L(h) is constant on C iff (h,0) lies in W_0. A representation (h,0)=(a,0)+(0,b)+(c,c) forces b=c∈K_2∩K_3⊂K_1, and hence h∈K_1; the converse is immediate. The second coordinate similarly corresponds to K_2. For the sum of coordinates, (h,h)∈W_0 forces a=b∈K_1∩K_2⊂K_3 and hence h∈K_3; again the converse is immediate. The fixed values are exactly the corresponding \(\lambda_i(h)\). These three tests exhaust the nonzero linear forms on F_2². They precisely describe the affine hull of R_h and also describe the nonempty affine image of C, proving equality.

Every nonempty set in F_2² of size 1,2, or 4 is affine. It follows that L∈C automatically gives L(h)∈R_h at all such directions. In particular this proves **codimension two for every two-output quadratic map f** (indeed for every f whose R_h are affine): a degree-≤2 map over F_2 has, for fixed h, a difference of the form \(f(h)+f(0)+B_h(x)\) with B_h linear in x.

**Ternary quantitative extension.** If T is the number of h with |R_h|=3, then Γ_f+Γ_f has a linear subspace of codimension at most 2+k for any integer k≥0 with \(T<4\cdot 2^k\). In particular T≤3 gives codimension two. For each such h, the value lemma makes the evaluation map on C surjective to the four tags, with equally sized fibers, so the one missing tag forbids exactly a quarter of C. At most three forbidden fibers cannot cover C. For the general bound, choose a uniformly random linear map F:U→F_2^k. Each nonzero h is in ker F with probability 2^{-k}; all ternary directions are nonzero. The expected number in the kernel is T·2^{-k}<4, so some kernel U_0 contains at most three of them. Choose L from the **global** C avoiding those at most three bad evaluations and take its graph over U_0. Here \(R_h\) always uses the **full U domain**; we do not restrict f before forming differences. That is sufficient for containment in Γ_f+Γ_f, and dim U_0≥m−k proves the exact codimension bound.

For example the normalized m=3 table f=[0,0,0,1,0,2,3,1] (binary labels 0..7 for U and 0..3 for tags) has R_7={1,2,3}, so the zero selector does not work. The selector L(h)=h mod 2 does work, checking the masks [0], [0,1,2], [0,1,3], [0,1], [0,2,3], [0,1,2], [0,1,3], [1,2,3] in order. No assumption of affine derivatives was used in the finite enumeration below.

## A full finite selector audit for m≤4

Adding an affine function to f corresponds, on graph sums, to a linear shear by its linear part (the constant cancels). Normalize f(0)=0 and f(e_i)=0 for each basis vector: subtract \(f(0)+\sum_i x_i(f(e_i)+f(0))\). Every f has a unique normalized representative after this adjustment. Exactly \(4^{2^m-m-1}\) maps are tested; for each h the tabulation tries all paired inputs, then one of the \(4^m\) linear maps is searched.

A second implementation independently enumerates the two scalar truth tables, constructs their differences as machine-word masks, and solves for the second linear coordinate via intersections of parity masks after fixing the first. The two implementations agree on the full ranges, including 4,194,304 normalized maps for m=4. There were no failures. Zero already suffices for 2,834,854 of the m=4 maps, and a nonzero selector is necessary and was found for the other 1,359,450. The per-m counts and actual local replay are included. This is a finite proof for all such graphs at m≤4, not an inference about arbitrary m.

Consequently all K=4 covers in ambient dimensions n≤6 have a codimension-≤2 affine subspace, and the same holds for simplex complements at n=7 by the preceding note. The bound two is sharp already for linear complements of a plane. No unrestricted m≥5 graph enumeration is claimed.

## Odd Hamming blocks: compress to central two layers

More generally, let U be split into b disjoint odd-sized blocks of lengths 2r_i+1 and let f(x)=F(wt(x_1),…,wt(x_b)) depend only on their Hamming weights. Define the surjective linear map \(\pi:U\to\mathbb F_2^b\) by block parities, and define \(g(a)=F(r_1+a_1,\ldots,r_b+a_b)\) on \(\mathbb F_2^b\), with a_i read as ordinary bits in the weight arguments. Then
\[
 \Gamma_f+\Gamma_f
 \supseteq (\pi\times{\rm id})^{-1}(\Gamma_g+\Gamma_g).
\]
For a shift h, fix any a∈F_2^b. In block i with shift size t_i=2s, choose x_i with s ones in the support of h_i and r_i+a_i−s outside. The two endpoint weights are both r_i+a_i. Here s≤r_i, so these are allowable counts. If t_i=2s+1, choose s+a_i ones inside and r_i−s outside. The two weights are respectively r_i+a_i and r_i+(1−a_i), again allowed since s≤r_i. Combining choices independently in the blocks, the resulting derivative is \(g(a)+g(a+\pi(h))\). This works for each a and each h irrespective of the block lengths. The displayed inclusion follows.

Therefore any affine subspace in the compressed graph sumset pulls back at equal codimension. In particular, a linear selector L_0 for g becomes the linear selector \(L_0\circ\pi\) for f. This gives codimension two for **any target two-bit function of at most four odd block weights** by the exact finite check, and for any number of such blocks when the compressed g falls in the affine-derivative (including quadratic) subfamily. An even block of positive length can be split into one odd block and a singleton, preserving weight-dependence on the refined partition, so one may also use the finite result whenever “odd original blocks + twice even original blocks” is at most four. No general forcing of large affine subspaces for arbitrary two-bit f or larger K is asserted.

The two integer-weight existence identities, along with the finite Q_3 mask statements in the first note, are the **five local Lean checks**. They do not formalize the global selector theorem, the finite m=4 enumeration, the block use of \(\pi\), or the official Green52 leaf.
