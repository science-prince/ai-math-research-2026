# All multiscale limits of the marked killed-chain resolvent

**Original queue #34, MO 102017.** This is a personal-stage mathematical answer about the killed-chain product in the motivating practical question, not a proof of the stock universal-invertibility claim. That false claim was already refuted and merged upstream. Earlier personal #180 handles sparse boundary changes; #328 derives a first-order crossover provided the reduced leakage matrix is nonsingular and gives a flat nonlimit example. Here we treat arbitrary relative scales in a specified positive monomial family, including singular first-order leakage, and give a sharp uniform error certificate. Classical harmonic forests, exponential-family face closure, and the sharp Hilbert-to-TV inequality are credited explicitly. This note proves the stated results on paper; the attached Lean certificate checks named rational algebra, not the general forest or convergence theorems.

## 1. Formulation, including physical versus observation killing

Let I be a finite collection of transient-state *labels* (no transience is assumed yet), with a finite set J of marked exit labels. For each j in I there are weighted arcs from j to other states i, or to exits s in J. Several arcs with identical endpoints are allowed and are distinguished. Remove all zero-weight arcs. Let A have column j equal to the sum of w(j→i)(e_j−e_i) over state transitions and w(j→s)e_j over exits. Let K_sj sum exit weights from j with mark s. Independent common positive rescaling of each column leaves the walk and its absorption unchanged, because at each j the next arc is selected with probability proportional to its weight.

For a column-stochastic M in the source post, put d_j=M_jj and R=M−diag(d). With off-diagonal survival probability 1−δ, use transition weights (1−δ)R_ij, physical exit weight d_j to mark j, and observation exit weight δ(1−d_j) to one separate mark ★. The column total is exactly one, A=I−(1−δ)R, and the physical rows of K A⁻¹ are D[I−(1−δ)R]⁻¹. In particular, artificial observation killing need not be conflated with physical outputs.

A directed exit forest F selects exactly one outgoing arc from every j in I, has no internal directed cycle, and therefore all selected paths end at some exit mark. Define w_F as the product of selected weights, and B_F as the matrix with entry (s,j) equal to one iff j's path ends at s. B_F is column-stochastic, including the ★ row.

**Exact marked identity.** Assuming each state can reach some mark along positive-weight arcs, let H denote the stochastic matrix of exit distributions. Then
\[
 \det A=Z=\sum_F w_F>0,\qquad
 H=K A^{-1}=\frac{\sum_F w_F B_F}{Z}.                         \tag{1}
\]
These are the classical directed harmonic forest identities. To see the exact marking in this convention directly, use determinant multilinearity over outgoing arcs. An internal selected directed cycle makes the chosen columns dependent since the cycle columns sum to zero. With no cycle, order the states by distance in the selected forest to the exit; the selected column matrix is triangular up to simultaneous relabeling with ones on its diagonal, so the determinant is one. For existence choose any shortest path to an exit from each state and pick its first edge, decreasing the distance. Conversely a forest exhibits a path from every state to an exit. These observations also prove the determinant assertion without invoking the open-ended claim from the source.

For one exit arc j₀→s of weight k, change its contribution to column j₀ from k e_j₀ to k(e_j₀−u e_j), while leaving all other contributions unchanged. In a forest selecting that arc, the chosen matrix before the mark change has inverse with column j the vector of states on the selected path from j (including j and the last internal vertex); this follows by telescoping the columns along the path. Thus rank-one determinant expansion multiplies that term by 1−u iff the path from j uses this terminal arc. Cyclic selections still vanish, as their cycles cannot include the selected exit and their zero column sum is unaffected. Expanding the full determinant by the same rank-one formula subtracts u k(A⁻¹)_j₀j times Z. Sum over arcs with mark s to obtain (1).

For the probabilistic identity, divide each outgoing column by its positive total. The resulting transition matrix P has column sums at most one. From any state there is a path with positive probability to an exit of length at most |I|; the minimum of these chosen path probabilities is positive. Thus the column sums of P^{|I|} are bounded above by 1−c for a fixed c>0, so the geometric series converges. The marked sum per internal step is its exit-rate matrix multiplied by this series, equal to K A⁻¹ by the column normalization. This argument includes periodic internal blocks. If some states cannot reach a mark, the unrestricted inverse is singular and (1) **is not applied** to it. The zero-absorption set is closed under internal transitions. For the physical baseline response on its complement, count all transitions into that set using extra trap marks and then discard their rows; a state already in the zero-absorption set has physical column zero. The reduced graph fits (1). This gives the termwise physical absorption law at the singular baseline without pretending the universal inverse exists.

## 2. Exact arbitrary-path cluster set for monomial perturbations

Let t=(t_1,…,t_d), with each t_r→0 through positive values and **no restriction on relative rates**. On a fixed arc list suppose every weight has
\[
 w_e(t)=c_e t^{a_e}(1+o(1)), \qquad
 t^{a_e}=\prod_{r=1}^d t_r^{a_{er}},\quad
 c_e>0,\quad a_e\in[0,\infty)^d.                              \tag{2}
\]
The little-o is simultaneous as all coordinates tend to zero. Assume the positive support admits a forest. This includes a finite positive sum of monomials on an arc by giving the alternatives separate parallel labels, and includes normalized transitions with constant leading coefficient. Unsupported arcs are absent. Flat relative paths such as t₂=e^{−1/t₁} are allowed; a fixed chosen parametrization does not magically approximate arbitrary oscillating coefficients, which must meet (2) or be modeled as separate positive parameters. We allow d≥1, and allow d=1 with a sole active exponent vector.

For a forest set a_F=∑_{e∈F} a_e and c_F=∏_{e∈F} c_e. Group identical exponent vectors into a finite set E and put
\[
 C_a=\sum_{F:a_F=a}c_F>0,\qquad
 B_a=\frac1{C_a}\sum_{F:a_F=a}c_F B_F .
\]
Every B_a is column-stochastic, but need not be an individual routing matrix. Let x_r=−log t_r and define the finite normalized weights
\[
 p_a(x)=\frac{C_a e^{-a\cdot x}}{\sum_{b\in E} C_b e^{-b\cdot x}}.
\]
Because there are finitely many edges and each forest has |I| factors, all its relative errors are o(1) uniformly over the forests as min_r x_r→∞. It follows that the exact H differs in induced ℓ¹ norm by o(1) from ∑ p_a(x)B_a. No subtraction of two large terms occurs in this reduction.

For u in the *strictly positive* orthant write
\[
 S(u)=\{a\in E:a\cdot u=\min_{b\in E} b\cdot u\}.
\]
The sets S(u) contain **all** the exponent points on the exposed face, not just its vertices. The complete cluster set of H as all t_r→0 is
\[
 \boxed{\ \bigcup_{u\in(0,\infty)^d}
   \left\{
    \frac{\sum_{a\in S(u)} C_a e^{-a\cdot z} B_a}
         {\sum_{a\in S(u)} C_a e^{-a\cdot z}}
     :\ z\in\mathbb R^d\right\}. \ }                         \tag{3}
\]
This is a finite list of face types, each with a potentially continuous set of responses. It is not in general the set of individual minimum-forest outcomes or their full convex hull.

**Every limit lies on a positive-normal face.** Given a sequence with H convergent, take a subsequence on which all p_a converge in the compact simplex. Let S be the positive-mass exponents and fix a₀ in S. Logarithms of probability ratios show that (a−a₀)·x has a finite limit if a lies in S, while it tends to +∞ for a outside S. Let V be the real span of the differences with a in S. The projection z_ν of x_ν onto V converges to some z: choose a basis among those differences and invert its fixed Gram matrix (for V={0}, take z=0). Subtracting this bounded projection leaves y_ν in V⊥, so all its coordinates still tend to +∞. Every outside difference (a−a₀)·y_ν still tends to +∞. Since E and d are finite, **one sufficiently late y_ν** already has all coordinates positive and strictly separates all outside differences; it is an exposing u with S(u)=S. This step avoids merely finding a nonnegative limiting normal with zero coordinates, which would not prove (3). The limiting ratios on S are precisely proportional to C_a e^{-a·z}, giving necessity. Repeated exponent vectors were grouped before taking any ratios.

**Every profile is realized by one monomial ray.** For the chosen u,z set t_r=e^{-z_r} ε^{u_r}. Then x=(log(1/ε))u+z. Cancel the common exponent across S(u); every outside term has a strictly higher exponent. The limit is exactly the corresponding profile in (3). Even if a desired convergent sequence originally has unbounded log-ratios in several nested scales, one ray with positive u and constant offsets realizes its *limiting response*. This does not assert it reproduces the entire path or relative errors along it. If each relative remainder along the ray is O(ε^η), the displayed response is attained with error O(ε^{min(g,η)}) in the entire matrix, where g is the minimum outside exponent gap (ignore g when the outside is empty). This follows by factoring out the common positive denominator order; the leading denominator is strictly positive. This works equally for nonintegral real powers fixed by the family.

For a single entry, its leading exponent along a ray is
\[
 \min_{F:(B_F)_{sj}=1} a_F\cdot u-\min_F a_F\cdot u,
\]
using the canonical monomial powers with positive coefficients. If the numerator set is empty the entry is identically zero. With a nonempty numerator this is a genuine asymptotic with a positive leading coefficient, not a cancellation-prone determinant estimate. We do not assert this entrywise valuation for signed linear combinations of columns, which can cancel.

**Path-independence test.** Let E₊ be the union of S(u) over strictly positive u. The limit is path independent iff all the matrices B_a, a in E₊, coincide. The same statement holds for any fixed linear observation, e.g. the physical rows alone or an output applied to one fixed input. Sufficiency follows from (3), since the responses are bounded and every convergent subsequence has that limit. For necessity, if every limit equals B, then for every face set we have
\[
 \sum_{a\in S(u)} C_a (B_a-B)e^{-a\cdot z}=0
\]
for all z. Choose a line z=r v such that all a·v are distinct (avoid finitely many hyperplanes). The exponentials are linearly independent: order the exponents, divide by the largest exponential as r→∞, and repeat. Every coefficient matrix B_a must equal B, including those belonging to nonvertices in S(u). Membership in E₊ is a finite feasibility test of linear weak inequalities with u_r>0 (normalize all u_r≥1 by rescaling). The formula certifies a property of the specified family; it does not claim that enumeration of all forests is a scalable implementation for a million states.

**An actual two-state counterexample to checking just vertices.** At the loopless two-cycle, add physical diagonal kill rates d₀=t₁²+t₂² and d₁=t₁t₂ by reducing each corresponding outgoing probability to 1−d_j. Use zero observation discount. The first-order leakage matrix vanishes if both t are of order ε; the graph is absorbing for each positive t. The two-state inverse, or (1), gives probability of absorption at state 1 from state 0 equal to (1−d₀)d₁/(d₀+d₁−d₀d₁), and from state 1 equal to d₁/(d₀+d₁−d₀d₁). Their difference tends to zero; both are asymptotic to
\[
 \frac{t_1t_2}{t_1^2+t_1t_2+t_2^2}.
\]
This is 1/3 when t₁=t₂ and tends to zero when one dominates; every intermediate limiting value is realized by a fixed ratio. The range is exactly [0,1/3], since the denominator minus 3t₁t₂ is (t₁−t₂)². The only exposed vertex exponents for positive normals are (2,0),(0,2), each assigning all mass to state 0. The interior exponent (1,1) assigns mass to state 1 and appears at the tie. If the relative rate is oscillatory, the physical outcome can oscillate although first-order leakage still cannot distinguish it. This example is not the flat oscillating one already in #328 and does not imply that artificial regularization should be used when the baseline physical response is desired.

## 3. Sharp marked-output stability despite an ill-conditioned inverse

Consider two absorbing weighted networks on the *same* positive arc list, weights w_e,w'_e. Write
\[
 \Omega=\sum_{j\in I}
  \big(\max_{e\text{ out of }j}\log(w'_e/w_e)
       -\min_{e\text{ out of }j}\log(w'_e/w_e)\big).
\]
For each source state j the full marked output distributions satisfy
\[
 d_{\rm TV}(H_{\cdot j},H'_{\cdot j})
 \le \tanh(\Omega/4).                                        \tag{4}
\]
The dependence on Ω is sharp already with two states and one varying column. In particular this is insensitive to arbitrarily small common rescalings of a column and to inverse norm, which can blow up when there is vanishing leakage. It does not control deleting a positive arc, adding one with a new label, or arbitrary absolute weight errors; zero support or loss of a small leakage can change the outcome by order one.

For proof sample F with probability w_F/Z; its unnormalized likelihood ratio for the next network is L_F=w'_F/w_F. Because F selects one edge from each column, m≤L_F≤M with log(M/m)≤Ω (products of respective minimal and maximal column ratios). Normalize by μ=E L. The TV distance of forest distributions is E[(L−μ)_+]/μ. If m=M this is zero. Otherwise secant interpolation gives
\[
 (L-\mu)_+\le \frac{(L-m)(M-\mu)}{M-m}.
\]
Hence TV≤(μ−m)(M−μ)/((M−m)μ). Set r=√(M/m). The difference after multiplying the proposed bound (r−1)/(r+1) by positive denominators is exactly (r+1)(μ−mr)² (after the respective factor r+1 is included). Thus the maximum is (r−1)/(r+1)=tanh(log(M/m)/4), attained only at μ=√(mM) and supported endpoint likelihoods in the nondegenerate case. Pushing forward to each source's terminal mark cannot increase TV. This is a direct proof of the sharp Hilbert-to-TV bound in the present finite setup, a general inequality already proved by Cohen–Fausti; the forest application and attainable column-oscillation constant here distinguish it from perturbation results stated in terms of a spectral inverse norm. Restricting to physical outputs bounds each total ℓ¹ error by 2 tanh(Ω/4); thus the same is an induced ℓ¹ bound for the matrix difference. It extends linearly to signed input vectors.

For equality, take state 1 to have one certain physical exit of its own. State 0 either exits to its own mark or goes to state 1, with first-network weights 1,r and second-network weights r,1 respectively, for r>1. Normalize the column to obtain actual stochastic matrices if desired. Both forest patterns are legal and map to distinct marks from state 0. Their probabilities are (1,r)/(1+r) versus (r,1)/(1+r), giving TV=(r−1)/(r+1) and Ω=2 log r. This proves that the universally sharp function of column oscillation cannot be improved even on a tiny example.

The same finite forest law gives a useful local identity. When one log weight varies freely in the proportional-rate model, the derivative of H_sj with respect to it is Cov(1_{j ends at s},1_{edge in F}), under the forest distribution. Differentiate the finite quotient; its absolute value is at most 1/4 by Cauchy–Schwarz and the Bernoulli variance bound. The derivative identities apply on fixed positive support, and a common per-column log direction gives zero because exactly one indicator in that column is one. Equation (4) is a global finite-error guarantee, not a floating-point performance claim. One can use it to interpret a well-described relative uncertainty in rates even when ordinary additive perturbation estimates on the inverse turn vacuous.

## 4. Boundaries and verification

The exact finite forest algebra and four rational consequences are independently replayed: determinants and marked probabilities versus exact rational linear solves, symbolic coefficients versus signed permutation determinants with mark rank-one edits, a two-parameter complete positive-normal slope subdivision for the finite examples, and the sharp likelihood inequality/equality. Lean proves the named two/three-state polynomial identities, split/scaled columns, secant/optimum inequalities, and interior-exponent example arithmetic. It does **not** formalize the general directed graph proof, projection argument, or real asymptotics. There is no upstream submission: the accepted disproof of stock universal invertibility is credited, and the present paper analysis treats a legitimately different part of the mathematical/numerical question.
