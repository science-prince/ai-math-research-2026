# A clique normal form for two-bit graph selectors

Supplement to the Green 52 four-point research stage; this does not resolve arbitrary two-bit maps. Write \(R_h=\{f(x+h)+f(x):x\in U\}\) for \(f:U\to\mathbb F_2^2\).

## When there is a bad-step 2-plane

Suppose there is a linear two-plane W≤U with \(0\notin R_w\) for each nonzero w∈W. This gives a K4 through the origin in the cubelike graph with connection set \(\{h:0\notin R_h\}\): a K4 through 0 with other vertices a,b,c need not itself be a plane, but its subclique {0,a,b} forces the fourth vertex a+b since all nonzero differences of this plane (a,b,a+b) are present. Thus the existence condition is equivalent to that graph having a triangle, as well as to its containing such a planar K4. There is no assumption that an arbitrary four-colorable cubelike graph has a triangle.

In every W coset the four f-values are distinct, hence form a bijection. Every bijection of four points of a binary two-plane to a binary two-plane is affine (there are 4 translations and 6 invertible maps, all giving distinct bijections). Fix a complement Z, then write
\[
   f(x,z)=A_zx+b_z,\qquad x\in W,\quad A_z\in{\rm GL}_2(\mathbb F_2).
\]
Here the sign of A_z is its permutation sign on the **three nonzero** vectors, not a determinant in characteristic two.

## Same-sign patches and whole-domain selectors

For a shift (w,h), using an input (x,z) produces the tag
\[
 (A_z+A_{z+h})x+A_{z+h}w+b_z+b_{z+h}.
\]
If A_z and A_{z+h} are distinct of the same sign, their relative permutation is a 3-cycle on the three nonzero vectors. It fixes no nonzero vector, so A_z+A_{z+h} is invertible. Thus for this quotient shift h, **every** w and every tag occur.

Suppose on an affine patch z_0+Z_0⊂Z the signs agree but A_z is not constant. Let H be the period subspace of the map \(u\mapsto A_{z_0+u}\) on Z_0. It is proper. Each h∈Z_0\H changes the matrix somewhere within the patch, hence gives all input w and tags as above. Choose an affine hyperplane in Z_0 disjoint from H and take its product with the full W and full tag space. This is an affine subspace in the graph sumset of codimension exactly \(1+\operatorname{codim}_Z Z_0\). In particular all-same-sign nonconstant A gives codimension at most one. If the sign map is a nonconstant affine character, a varying sign class is a patch of codimension one, giving codimension at most two.

There is also a selector reduction when the signs agree on the whole quotient. Put H equal to the global period space of A (including H=Z if A is constant). For h outside H every tag is allowed. For h in H, fix one H-coset z_*+H and set \(b_*(u)=b_{z_*+u}\) on H. The matrix is the constant A_* there. If b_* has a linear selector L_* on H, extend L_* to a linear form-valued map \(\widetilde L\) on Z. Then \(L(w,h)=A_*w+\widetilde L(h)\) is a selector for f: for h∈H take the difference in the chosen coset, while for h∉H all tags are possible. In particular this holds when \(\dim H\le4\) by the previous complete audit, or when b_* lies in any proved selector class. If a counterexample to the unrestricted selector claim of **smallest domain dimension** exists, all functions on lower-dimensional domains have selectors by definition. Since \(\dim H\le\dim U-2\), that counterexample cannot have a bad-step two-plane with all-same-sign A.

## Two matrices of opposite sign, and the actual sign gap

If only two distinct matrices occur and their signs are opposite, the relative permutation is a transposition, fixing one nonzero w_0. Consequently A_z w_0 is independent of z and f has constant derivative at (w_0,0) across the whole domain. Subtract a linear map sending (w_0,0) to that constant, then the resulting f is periodic along this one-dimensional input line and descends to the quotient. The corresponding linear shear preserves graph-sum codimension, and the quotient graph sumset pulls back with a full free line factor. For selectors this is an equivalence: a quotient selector lifts; a selector on the periodic map is zero on the period line because the derivative set there is {0}, so it descends. Constant A similarly lets one strip the whole W factor. Thus a smallest selector counterexample with such a W would have both signs and at least three matrix types. In the affine-sign case, if neither sign class varies, this opposite-two-matrix or constant reduction applies; if a class varies, the preceding affine codimension-two conclusion applies (not an unconditional linear selector claim).

A large sign-constant patch does **not** follow merely from the K4 condition. For any fixed d, choose Z of sufficiently large dimension m and independently random signs on its vertices. There are at most \((d+1)2^{(m+1)d}\) affine subspaces of codimension at most d (enumerate c≤d affine equations), each has at least \(2^{m-d}\) sites, and each is monochromatic with probability at most \(2^{1-2^{m-d}}\). The union bound is below one for m sufficiently large. For any resulting sign pattern choose a fixed positive and a fixed negative matrix and assign A_z according to the signs, using b_z=0. Then the bad-step W persists and there is no sign-constant affine patch of codimension ≤d. If desired introduce a third matrix of either already-occupied sign without changing the sign pattern. This only disproves forcing a large sign patch by the clique condition; it is **not** a counterexample to Green 52 or even a demonstration of a selector failure.

A separate finite matrix check found 6 equal ordered pairs (sum rank 0), 12 distinct pairs of the same sign (rank 2), and 18 opposite-sign pairs (rank 1), and directly checked a nonconstant same-sign example with input dimension 5 and an entire affine half of direction slices at all four tags. The above statements are paper lemmas; no new whole-leaf or stock Lean claim is made.
