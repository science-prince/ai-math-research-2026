# Three retained edges: anchor paths and an arbitrary repeated-color forest

Continuation of the independent wedge-recovery theorem. This paper theorem covers a further restricted subclass on the two still-open official equal-cut branches. It does not claim that every repeated-color forest can be read without an anchor condition.

## The three-edge remainder

Use the weighted core of a proper tree, write P for the product of all vertex-weight variables, and first use only the unmarked z=0 coefficient of the marked polynomial. If an edge e has endpoint weights x,y, put \(D_e=p_{x+y}/(p_xp_y)\). For adjacent edges e,f forming a wedge of weights x,y,t, put \(W_{ef}=p_{x+y+t}/(p_xp_yp_t)\). Let V_3 be the layer of three retained core edges divided by P. As before, the layer is selected by its number of non-z factors before dividing. The edge types and centered wedge types are already known by the preceding theorem. Therefore the following remainder is an invariant:
\[
 R = V_3-\sum_{\{e,f,g\}}D_eD_fD_g
       -\sum_{\{e,f\}\ {\rm adjacent}} (W_{ef}-D_eD_f)
                        \sum_{g\ne e,f}D_g.
\]
The first sum is over distinct edge instances; it only uses their types and multiplicities. The last inner sum is the sum over all edge instances minus \(D_e+D_f\), subtracting twice if they have the same type. Thus the correction also only uses known counts.

For a given three-edge set, the first subtraction models all three as disjoint. If none are adjacent this is exact. If just e,f are adjacent, its actual term is \(W_{ef}D_g\) and the second subtraction changes the baseline to exactly this term. If exactly two pairs are adjacent, the actual connected block is a path, and if all three pairs are adjacent it is a star (a tree has no triangle). In either connected case the remaining term, where d=2 for the path and d=3 for the star, is
\[
 C-\sum_{\{e,f\}\ {\rm adjacent}}W_{ef}D_g+(d-1)D_eD_fD_g .
\]
Here C is the single-block monomial. The residual positive coefficient of the disjoint term thus comes from subtracting it once, then adding it once per adjacent-pair correction; the coefficient is 1 for a path and 2 for a star. No contribution from a disconnected three-edge set remains.

## Reading one anchored path count in that remainder

Let b,c be **distinct globally unique weights**, different from a, with
\[
 2a\notin\{b,c\},\qquad |b-c|\ne a,\qquad b+c\ne a.
\]
All weights in the following Laurent argument need only be **positive**. Other weights may repeat arbitrarily; only the use of b,c as single actual vertices matters. Define
\[
 \begin{split}
 D_0 &= \frac{p_{2a}p_{a+b}p_{a+c}}{p_a^4p_bp_c},\\
 D_b &= \frac{p_{2a}p_{a+b}p_{b+c}}{p_a^3p_b^2p_c},\qquad
 D_c = \frac{p_{2a}p_{a+c}p_{b+c}}{p_a^3p_bp_c^2},\\
 J &= \frac{p_{2a}p_{a+b+c}}{p_a^3p_bp_c}.
 \end{split}
\]
Each is reduced by the displayed local exclusions and positivity. Write P_0 for the number of paths b–a–a–c (endpoint weights naming their actual vertices), and S_0 for the number of stars with center a and leaves of weights a,b,c. Write P_b,P_c for the counts of c–b–a–a and b–c–a–a, respectively. Then
\[
 [D_0]R=P_0+2S_0,\quad
 [D_b]R=P_b,\quad
 [D_c]R=P_c,\quad
 [J]R=-(S_0+P_b+P_c).
\]
Consequently all four counts can be read, including P_0.

**The three terms with three numerator factors.** They can only come from uncancelled D_eD_fD_g terms of actual connected blocks. Indeed all other summands start with fewer numerator factors, and any cancellation only decreases the count (including repeated factors by their exponents). The D_0 denominator contains b,c to degree one. Global uniqueness makes each an actual leaf of the connected four-site block. The other two sites have weight a; their degrees are (2,2) or (3,1), giving exactly the claimed path and star. The D_b denominator fixes b as degree two and c as degree one. Since there are four sites, the other two are weight a with degrees one and two. The only paths are c–b–a–a and a–b–a–c; only the first joins the two a-sites and gives the numerator factor p_{2a}. In the other path every edge sum is a+b or a+c, neither equal to 2a. D_c is symmetric. These cases have the requisite residual coefficients 1 or 2.

**The term with two numerator factors.** Consider first a W_e,f D_g contribution to J. It must be uncancelled, and the wedge and the third edge meet in one actual vertex. The denominator a³bc therefore identifies a as the weight of that shared vertex and fixes the actual four-site multiset {a,a,b,c}. To produce the factor p_{2a}, the remaining edge must join the two a-sites: with a third edge of weight type (a,b) or (a,c), neither its mass nor that of the remaining wedge is 2a. The other two edges then make a wedge on {a,b,c}, whose center can have weight a, b or c. These exactly give S_0, P_b or P_c and account for the negative contributions in [J]R. C itself cannot contribute because it starts with one numerator factor.

The only remaining possible contamination is a three-disjoint-edge monomial losing **exactly one** numerator factor, since its unreduced numerator has three factors and J has two. Its original denominator would have to be a³bcx for a canceled weight x. Several or chained cancellations cannot result in this reduced numerator count. The possibilities are exhaustive:

* If x differs from a,b,c, then b,c,x are uniquely occurring within the four-site block because they each have degree one there, and the fourth vertex is the degree-three center of weight a. Cancellation at x would be x=a+b or x=a+c. In the first case the remaining two edge masses are a+c and a+x=2a+b, neither 2a; the second case is symmetric.
* If x=a, then b,c are leaves of a connected four-site block and every edge meets a weight-a vertex. No edge mass can equal a.
* If x=b, then b has degree two and c is a leaf, with the other two sites of weight a. An edge not incident to b can have mass 2a or a+c, neither equal to b by hypothesis, and an edge incident to b has larger mass. The case x=c is symmetric.

Thus no cancelled three-edge product spoils [J]R. This also shows why excluding multiple cancellations by the reduced numerator count is essential. The local exclusions are sufficient for these four readings; they are not asserted to be jointly necessary.

### An additional safe option from the highest marked coefficient

In the layer of j retained core edges, the coefficient of \(z^j\) takes the highest z-term from each component, because \(\sum_C(|C|-1)=j\). Its sign is \((-1)^j\) and its block index is \(h-|C|+1\). Renaming \(q_i=p_{i+1}\), the sign-corrected highest coefficient is exactly the unmarked j-edge inventory for the weight function \(\widehat a(v)=a(v)-1\). These shifted weights are positive, though they may equal 1. The unmarked proof just given uses positivity, the specified local exclusions, and the global uniqueness of the two anchor weights, not weight≥2. In particular every comparison of an edge mass with either of its own endpoint weights is strict even if the other endpoint is 1; in the x-new case 2a+b>2a still holds; and the endpoint exceptions remain precisely the stated local exclusions. Thus for a particular pair b,c one may use either the original labels or the labels all decreased by one, provided the respective triple passes the test. The shifted approach uses the marked coefficients \(z^1,z^2,z^3\) for the corresponding selected layers, or the already known edge and wedge counts relabelled by subtracting one.

## The nonstar reconstruction theorem

Assume a proper core has just one repeated weight class a. As in the preceding reconstruction note, the typed wedges with center a and two unique endpoints recover the B-neighborhood multiset of its repeated sites using maximal cliques; this step did **not** require a star. Let N be the known 0–1 incidence matrix of repeated sites (rows) versus unique labels (columns), up to a simultaneous row permutation. Let A_a be the unknown adjacency matrix induced on repeated sites. On any set J of anchor columns such that every distinct pair in J is admissible in at least one of the two weight conventions above, the path counts give the matrix
\[
 B_{bc}=(N_J^{\mathsf T} A_a N_J)_{bc}.
\]
For b≠c each summand is exactly one distinct path from b through two adjacent repeated sites to c; their orientation is fixed by the unique endpoints. Diagonal entries are zero, since otherwise one unique vertex would meet two adjacent repeated sites, forming a triangle. If \(N_J\) has full row rank over Q, take a right inverse R_J. Then
\[
 A_a = R_J^{\mathsf T} B R_J .
\]
The core edges between distinct weights and its known incidence N were recovered before; this fixes the whole remaining repeated graph, **with no star or connectedness condition on that repeated induced forest**. An equal invariant rival has the same N up to permutation, the same admissible weight pairs, the same B, and therefore the same A_a. Reattaching the leaf stars restores the original unweighted tree. Having a private admissible anchor at each repeated site is one sufficient rank condition, but not necessary.

## Exact certificates and limits

For a literal 38-vertex pair use four repeated sites 0,1,2,3 of weight 2 and unique sites 4,5,6,7 of weights 5,6,9,10. In both cores put edges 14,24,05,26,37. In the first also put 01,23; in the second instead put 02,13. Both original trees are proper of diameter eight; they are obtained by attaching w−1 leaves. The repeated induced subgraph has two separate nontrivial edges, so the old one-star lemma does not apply. All first three marked core layers coincide exactly (zero, one and two retained edges). Their common incidence, in the stated order, is
\[
 N=\begin{pmatrix}
 0&1&0&0\\1&0&0&0\\1&0&1&0\\0&0&0&1
 \end{pmatrix}.
\]
It is invertible, despite site 1 having no private unique neighbor. The four anchor weights meet the original exclusions for every pair. The 6–2–2–9 path count is 0 in the first and 1 in the second, and the reconstructed matrices are exactly the two displayed edge pairings. The weighted cores are nonisomorphic: the repeated sites have distinct known B-neighborhoods so no row can be exchanged while preserving the unique labels. This is a **lower-layer rival**, not a full CSF collision. The paper theorem excludes any full-invariant nonisomorphic rival in this rank class.

The audit also reconstructs a 69-vertex diameter-ten example with two disjoint repeated two-edge stars and a different 69-vertex diameter-nine example with a repeated path on six sites. Each is formed by the standard pendant leaf expansion, with exact core edges and matrices printed in the log. At least some of the local avoidance assumptions genuinely matter for these raw monomial readings: the exact connected-block columns logged for (a,b,c)=(2,4,5) or (5,2,3) violate the unshifted formula when the corresponding exclusions are dropped. This is not a necessity theorem for the hypotheses, or a counterexample to CSF reconstruction.

Actual local Python checked 42,000 symbolic four-vertex columns and 2,528 anchored readings from complete three-edge remainders of random weighted cores, in addition to the explicit reconstructions. Independent Node used an injective signed base-17 encoding of Laurent exponent vectors and all labelled four-vertex trees to check 151,488 columns on positive weights 1..10, including intentionally repeated extra weights. These are audits of the exact finite algebra and examples; the uniform reconstruction is the paper proof. This supplement is not an official stock-verified full leaf.
