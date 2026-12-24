# MO 131787: fixed-sample geometry of labelled LCA (Greg) trees

**Scope.** This note studies the uniform **labelled** rooted non-plane model on
$n$ seeds, not the uniform law on unlabelled shapes. MO 131787 asks an
enumeration question about structures obtainable by LCA closure; the official
Left to Solve file only formalizes a size bound. This note supplies a
model-specific metric and rare-event theorem, not another proof of that
registered statement. The analytic/probability argument is a paper proof;
Core.lean checks its finite skeleton charge ingredients and a small exact
census, not analytic transfer or weak convergence.

## 1. Model, statement and constants

Start from a finite nonempty seed set in a rooted tree. In the union of paths
needed to connect the seeds, a nonseed vertex belongs to the closure exactly
when two different child directions contain seeds. Such a vertex is their
pairwise LCA. Conversely every rooted, non-plane tree with distinct labels
$1,\dots,n$ on $n$ vertices and with every other vertex having at least two
children can be realized by taking the tree itself as ambient, with its
labelled vertices as seeds. The latter trees are classical rooted Greg trees.
There is no external root above the root of a Greg tree.

Choose uniformly among these rooted Greg trees, with label set $[n]$ fixed.
By invariance under permuting these labels, taking labels $1,\dots,r$ as
distinguished marks has the same distribution as choosing $r$ distinct
labels in uniform order, independently of the tree. Here $r\ge1$ is fixed
and $m=n-r$ tends to infinity. Names of marks are retained.

Take the union of paths from the root to each of the marks. Collapse every
unmarked unary vertex of this union, including any initial chain at the
original root. The retained vertices and their ancestor edges form a
skeleton. A neutral branch is a retained nonmark, which can itself carry a
label from the other $m$ labels. On each skeleton edge record the number of
collapsed vertices, and record a stem count above the top retained vertex.
The original depth of the retained top is the stem count; an actual
between-retained-vertices edge length is its recorded count plus one. Fix
any deterministic ordering of the stem and edge slots for each topology.

Write
\[
\rho=2e^{-1/2}-1,\qquad \eta=\rho e^{1/2}=2-\sqrt e,\qquad a=2\sqrt{\eta}.
\]
A skeleton is **generic** when its marks are leaves and every neutral
branch has exactly two children. Its $s=2r-1$ slots include the stem.
The conclusions are:

1. Conditional on the generic event, each of the $(2r-3)!!$ rooted binary
   topologies with named leaves is exactly equally likely for every
   $n\ge r$; the convention is $(-1)!!=1$. Its slot vector has the same law
   for every topology. If $H=(H_0,\dots,H_{s-1})$ is this vector, then
   \[
   \frac{a}{\sqrt m}H\ \xrightarrow{\ d\ }\ S P,\qquad
   S=2\sqrt G,\quad G\sim\operatorname{Gamma}(r,1),\quad
   P\sim\operatorname{Dirichlet}(1,\dots,1),
   \]
   where the Gamma parameter $1$ is the rate, and $G$ and $P$ are independent.
   The topology is independent of $(S,P)$. The generic event tends to
   probability one, and the alternative convention of using actual edge
   lengths has the same limit.
2. For $r\ge2$, put $\gamma_r=\sqrt{\eta}\,\Gamma(r-\tfrac12)/\Gamma(r-1)$.
   The probability some mark is an ancestor of a different mark is
   $r\gamma_r m^{-1/2}+O(m^{-1})$. The probability of a neutral branch
   of degree at least three **in the skeleton** is
   $(r-2)\gamma_r/(3\sqrt m)+O(m^{-1})$; it is identically zero at $r=2$.
   The probability both events occur is $O(m^{-1})$.
3. Conditional on a generic topology, the indicators that its neutral
   branches carry ordinary labels converge to independent
   Bernoulli$(\eta/2)$ variables, independent of the limiting slot vector.
   For $r=1$ this assertion about indicators is vacuous.

For example, the depth of one sampled label and the distance between two
sampled labels have the same limit under scaling by $a/\sqrt m$: density
$t e^{-t^2/4}/2$ on $t>0$. Two sampled labels are comparable with probability
$\sqrt{\pi\eta}/\sqrt m+O(m^{-1})$. The rescaling $a/\sqrt{2m}$ instead gives
the standard Brownian CRT finite reduced-tree normalization (Aldous);
we claim only convergence of the specified fixed-size samples.

## 2. Exact factorization

Let $T(z)$ be the exponential generating function in the number of original
labels. Labelled structures use specified label sets: an EGF coefficient
$[z^m]$ multiplied by $m!$ counts structures on a fixed set of $m$ ordinary
labels. The root is either labelled, with an unordered set of children,
or is unlabelled with an unordered set of at least two children. No subtree
is label-free since every finite subtree has a leaf and all leaves have
labels. Thus, with $T(0)=0$,
\[
T=z e^T+(e^T-1-T),\qquad 2T=(1+z)e^T-1.
\]
For a fixed marked skeleton, its sample-bearing children are distinguished
by their disjoint, nonempty sets of marks. Only the side subtrees are freely
unordered. The weights of three types of vertices are as follows.

| Type | EGF | Reason |
|---|---|---|
| Collapsed neutral unary vertex | $A=z e^T+(e^T-1)=2T$ | If it has an ordinary label, side subtrees are arbitrary; if truly unlabelled, it needs at least one side subtree to have original outdegree at least two. |
| Retained neutral branch | $B=(1+z)e^T=1+A$ | Two or more sample-bearing children already provide the necessary outdegree, so either label status allows arbitrary side subtrees. |
| Retained named mark | $C=e^T$ | Already labelled with a fixed mark, and any set of side subtrees is allowed. |

A skeleton with $r$ marks and $b$ neutral branches has $s=r+b$ slots,
since it has $r+b-1$ edges. Decorations reconstruct the full rooted tree
uniquely: insert the recorded chains, then graft at each vertex its
unordered set of side subtrees. Conversely pruning restores every mark,
vertex type, chain and side set. Therefore, if $u_i$ marks each slot length
and $v_j$ marks whether neutral branch $j$ has an ordinary label, the exact
fixed-topology EGF is
\[
F_{\cal S}(z;\mathbf u,\mathbf v)=
 C^r \left(\prod_{j=1}^b C(1+zv_j)\right)
 \prod_{i=0}^{s-1}(1-u_i A)^{-1}. \tag{1}
\]
In particular, specified chain counts $h_i$ and a specified labelling
pattern with $\ell$ of the $b$ neutral branches labelled give
$A^{\sum_i h_i}C^{r+b}z^\ell$. These weights depend only on $b$,
$\sum_i h_i$ and $\ell$, not on the topology or order of the slots.
Even finitely, conditional on a chain total $K$ and topology, the slot
vector is uniform over all weak compositions of $K$ into $s$ parts.

The forest-size accounting is also exact: summing (1), at all variables 1,
over all rooted skeletons with $r$ named marks gives $T^{(r)}(z)$, since
differentiating removes $r$ labels from the size variable while putting
fixed distinct names on them. Explicitly,
$[z^m]T^{(r)}(z)=g_{m+r}/m!$ for the classical count $g_{m+r}$.
As a check, for $r=2$ the two comparable skeletons and the one binary one
give
\[
T''=\frac{2C^2}{(1-A)^2}+\frac{BC^2}{(1-A)^3}.
\]
The two events correspond to the two terms, not to truncating the original
tree at the original root.

## 3. Defect, topology counts and coefficients

Let $q_v$ count skeleton children of each retained vertex. Put
\[
d=\sum_{\rm marks} q_v+\sum_{\rm neutral}(q_v-2)=r-1-b.
\]
The second identity follows from $\sum_v q_v=r+b-1$. Consequently
$s=2r-1-d$; for $d=0$ precisely the generic case occurs. For $d=1$ either
one mark is unary with all neutral branches binary, or all marks are
leaves and exactly one neutral branch is ternary. If both kinds of
exception occur, $d\ge2$. At most $2r-1$ vertices are retained, so there
are finitely many possible skeletons for fixed $r$.

Let $N_r$ be the generic topology count. In a topology with $r-1$ named
leaves, insert one binary neutral vertex into any one of the $2r-3$
stem/edge slots and attach mark $r$ as its new leaf. Removing that leaf
and suppressing its parent, including when it was the top vertex, is the
inverse. It yields $N_1=1$ and $N_r=(2r-3)N_{r-1}$. Exact uniformity follows
from (1) because $b$ and $s$ are fixed across generic topologies.

A unary marked vertex may be created in any of the $2r-3$ slots of a binary
topology on the other $r-1$ named marks. There are thus $rN_r$ such defect-one
topologies. A ternary branch is obtained by contracting an edge between
two neutral vertices of a generic topology. There are $r-2$ such edges.
Each ternary topology has exactly three binary resolutions, indexed by the
pair of child clades grouped below the inserted neutral vertex. The child
clades have distinct nonempty mark sets, so no division by automorphism
is hidden here. The ternary count is $(r-2)N_r/3$; this also gives zero
when $r=2$.

Here is the singularity calculation. The real inverse of $T$ before the
critical point is $f(y)=(1+2y)e^{-y}-1$, with
$f'(y)=(1-2y)e^{-y}$. The first critical point is $y=1/2$, where
$f(1/2)=\rho$ and $f''(1/2)=-2e^{-1/2}$. The Taylor series of $T$ has
strictly positive coefficients in all positive degrees (the entirely
labelled trees alone suffice). Pringsheim and analytic inversion on
$[0,\rho)$ exclude a smaller radius; a larger radius would make
$f'(T(\rho))T'(\rho)=1$ impossible. Monotonicity along the positive radius
implies that the series sums absolutely on $|z|=\rho$ and $T(\rho)=1/2$.
Off the positive point of this circle, the strict triangle inequality
using the positive coefficients of $z$ and $z^2$ gives $|T(z)|<1/2$ and
hence $1-2T(z)\ne0$. Analytic implicit inversion at those points
therefore extends the branch, and local inversion of the quadratic
critical point at $\rho$ gives a convergent Puiseux series in a slit
neighborhood (hence a Delta domain for transfer):
\[
T=\tfrac12-\sqrt\eta\sqrt{1-z/\rho}+O(1-z/\rho),
\quad 1-A=a\sqrt{1-z/\rho}+O(1-z/\rho).
\]
It follows that for any fixed skeleton,
\[
[z^m]\frac{B^b C^r}{(1-A)^s}
=\frac{2^b e^{r/2}}{a^s\Gamma(s/2)}
  \rho^{-m}m^{s/2-1}\bigl(1+O(m^{-1/2})\bigr). \tag{2}
\]
For detail, the leading term has exponent $-s/2$ and the next possibly
nonanalytic term has exponent at least $-s/2+1/2$; the convergent
Puiseux series and the standard transfer expansion apply. Nonnegative
integer exponents in the finite truncated expansion contribute zero
for all sufficiently large indices. The same argument applies when the
numerator is modified by any fixed products of $A,z,C$ that are nonzero
at $\rho$.

Relative to one generic topology, a defect-one topology loses one
slot and one factor $B(\rho)=2$. Its coefficient ratio from (2) is
$\gamma_r m^{-1/2}(1+O(m^{-1/2}))$. Each defect-$d$ topology is
$O(m^{-d/2})$ relative to a generic one; in particular the sum over
all $d\ge2$ is $O(m^{-1})$. Divide the defect-one totals by the generic
total $N_r$ and normalize by $1+O(m^{-1/2})$ to obtain statement 2.
This gives the comparability coefficient
$2\gamma_2=\sqrt{\pi\eta}$.

## 4. Joint metric and branch colours

Write $(h)_k$ for the falling factorial. For fixed generic topology and
$k_i\ge0$, differentiating (1) in each $u_i$ and setting them to $1$ gives
the mixed falling-factorial-moment EGF
\[
\left(\prod_i k_i!\right)
  \frac{A^L B^{r-1} C^r}{(1-A)^{s+L}},\qquad L=\sum_i k_i.
\]
The unmarked coefficient ratio with (2) proves that the scaled moments
for $Y_i=aH_i/\sqrt m$ tend to
\[
\frac{\Gamma(s/2)\prod_i k_i!}{\Gamma((s+L)/2)}. \tag{3}
\]
Pass from falling factorials to ordinary moments by polynomial expansion;
the terms of lower total degree vanish under the corresponding scaling.
For the proposed law $Y=SP$, independence gives the same moments:
\[
\mathbb E[S^L]=2^L\frac{\Gamma(r+L/2)}{\Gamma(r)},\qquad
\mathbb E\prod_i P_i^{k_i}=\frac{\Gamma(s)\prod_i k_i!}{\Gamma(s+L)}.
\]
The resulting product equals (3) by the duplication formula for Gamma
with $s=2r-1$; for $s=1$, $P=(1)$.

For rigor of the method of moments, first moments give tightness in the
nonnegative orthant, and bounded higher moments of the sum imply uniform
integrability of each fixed monomial, so every subsequential law has all
moments (3). The candidate has a Gaussian tail in the sum and has finite
MGF at any real vector. The equality of moments for any subsequential
law initially gives equality of the MGFs at positive vectors by
monotone summation of the exponential series, and absolute domination
there extends the equality near zero. This determines the joint law.
Every generic topology has the exact same slot law and exact uniform
probability conditional on being generic. Nongeneric probability is
$O(m^{-1/2})$, so the limit is unaffected by adjoining nongeneric cases
or by adding one to each non-stem coordinate.

Conditional on generic topology, repeat the same coefficient ratio for a
fixed branch labelling pattern. Each labelled branch supplies the
critical factor $zC|_{z=\rho}=\eta$, each unlabelled branch $C(\rho)=\sqrt e$,
and the unconditioned branch factor is $B(\rho)=2$. The critical factors
therefore give the product Bernoulli probabilities, each with parameter
$\eta/2$. The limiting mixed moments conditional on that pattern still
equal (3), since both numerator and denominator have the same
pattern-specific critical factors. This proves joint independence of all
the branch indicators and the limiting lengths conditional on the
topology.

The conditional density of $Y$ for each binary topology is
$(N_r/2^r) t e^{-t^2/4}$, where $t=\sum_i Y_i$, by changing from total and
Dirichlet proportions to the slot coordinates. Multiplying by the
topology probability $1/N_r$ and rescaling $Y$ by $1/\sqrt2$ gives the
joint density $u e^{-u^2/2}$ per rooted binary topology, with
$u=\sum_i Y_i/\sqrt2$. This is the standard finite Brownian CRT density,
not an originality claim for the continuum model. For $r=1$, the depth
law is read off directly. For pair distance at $r=2$, the limit is the
sum of the two non-stem coordinates (the two added edge units vanish).
Its $L$-th moment by (3) is
\[
\frac{\Gamma(3/2)}{\Gamma((3+L)/2)}
 \sum_{j=0}^L \binom Lj j!(L-j)!
=2^L\Gamma(1+L/2).
\]
These are the moments of the same Rayleigh law and determine it.

## 5. Status

Classical Greg-tree enumerations and the CRT density are credited in
SOURCES.md. The new direction here is the exact fixed-mark chain/branch
factorization in this model, its concrete metric scale, ordinary-label
colour probabilities, and the two leading rare-event constants.
No claim of literature priority is made. No global metric-space
convergence or official verifier result is claimed. The archived
unlabelled shape census and the official closure bound are different
results and were not resubmitted.
