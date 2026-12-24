# Transcendental slopes and isolated monodromy for MO 129710

## Statement and scope

Write F(t) for the normalized real integral in
[Silagadze's MathOverflow question](https://mathoverflow.net/questions/129710/irrationality-of-the-integral),
from [Alexandrov, arXiv:1304.7464](https://arxiv.org/abs/1304.7464).
The ordinary real branch has F(0)=0. Below are three unconditional **paper**
results, not a point-value irrationality proof:

1. On the rational **closed** window [-1/10,1/10], F'(t) is transcendental
   except for F'(0)=1/2 and F'(-1/10)=4/5. At each nonzero rational t of
   the **open** window, 1,F'(t),F'(-t) are linearly independent over the
   algebraic numbers.
2. For any finite complex shifts a_j distinct modulo 2Z, take any local
   analytic continuations f_j(z)=F(z+a_j) at a common nonsingular point.
   The 2m germs f_j,f'_j are algebraically independent over
   K = the field of single-valued meromorphic functions on C. In particular,
   F(z),F(-z) have no algebraic function relation over K. More precisely,
   the f''_j generate a degree 2^m multiquadratic extension of K; all higher
   derivatives are already in that extension.
3. For every nonempty real open subinterval I of the open original window
   there are c_I>0 and N_I such that, for every n>=N_I, either some
   F(k/n), k/n in I, is irrational or the least common denominator of
   these finite rational values is at least exp(c_I n). This strengthens
   the earlier negative-grid bound in scope (including positive intervals
   and every sufficiently fine mesh), via rational-center interpolation.
   It is not a large-denominator claim for individual values.

Only the arithmetic and affine-action lemmas in Core.lean were checked
by Lean. Classical transcendence theorems, complex continuation and
analytic estimates in this document are not formalized.

## 1. Rational inputs, transcendental slopes

Set s(t)=sin(pi t), h(t)=s(t)/(1+2s(t)), and A(t)=F'(t)=arccos(h(t))/pi
by the fundamental theorem of calculus and the derivative of the upper
limit. On the closed window, |s(t)| <= sin(pi/10)
= (sqrt(5)-1)/4 < 1/3, so h(t) lies strictly between -1 and 1 and the
real F extends analytically about each of these points. For rational t let

    zeta = exp(2*pi*i*(1/4-t/2)), x = zeta+zeta^(-1) = 2*s(t),
    U = exp(i*pi*A(t)), U+U^(-1) = x/(1+x).

The last equation shows U is algebraic. If A(t) is rational, U is a
root of unity, so all algebraic conjugates of U+U^(-1) are in [-2,2].

Let n be the order of zeta. Unless n is one of 1,2,3,4,6,10, here is
an explicit k coprime to n in (n/3,n/2):
- odd n>=5: k=(n-1)/2, n=2k+1;
- n divisible by 4, n>=8: k=n/2-1 is odd, n=2k+2;
- n=2 mod 4, n>=14: k=n/2-2 is odd, n=2k+4.
Coprimality and the two inequalities follow directly from these
identities. A cyclotomic automorphism sends the given primitive zeta
to exp(2*pi*i*k/n). It sends x to x'=2cos(2*pi*k/n) in (-2,-1), and thus
x/(1+x) to x'/(1+x')>2 (put c=-x' in (1,2): c/(c-1)>2).
This contradicts the root-of-unity bound. In [1/5,3/10] the only reduced
fractions with one of the exceptional denominators are 1/4 and 3/10.
They give t=0 and t=-1/10, respectively. At the latter point,
with phi=(1+sqrt(5))/2, x=1-phi and x/(1+x)=-phi=2cos(4*pi/5).
At t=0, h=0. These verify the two stated values. In all other cases
Gelfond--Schneider applies to (-1)^(A(t)), with the logarithm i*pi:
if A(t) were algebraic irrational then the algebraic U would be
transcendental, a contradiction.

For the stronger mirror-pair statement fix nonzero rational |t|<1/10.
The same embedding of Q(x) as above extends to Q(x,U,V), where
V=exp(i*pi*A(-t)) and V+V^(-1)=x/(x-1). At the chosen embedding, U
maps to a number whose modulus differs from one (absolute real trace
above 2), while V maps to a number on the unit circle (its trace
x'/(x'-1) is in (0,1)). A rational linear relation between 1,A(t),A(-t)
can be made integral; exponentiating yields (-1)^e U^a V^b=1.
After applying the embedding and taking absolute values, a=0. Since
A(-t) is irrational, b=e=0. Baker's linear independence theorem for
the logarithms i*pi, i*pi*A(t), i*pi*A(-t) of nonzero algebraic numbers
upgrades rational-linear independence to algebraic-linear independence.
This statement concerns slopes, never the values F(t).

## 2. Exact local actions and isolation of any shifted germ

Work on the complex plane minus the singularities of the finite family.
For one unshifted branch, keep the notations h,A,U. The equation
U+U^(-1)=2h and A=log(U)/(i*pi) describe analytic continuation; the
quadratic roots have product 1. Let b=arcsin(1/3)/pi in (0,1/2).
The singular points, given modulo 2Z, are:

- At -b and 1+b, where sin(pi z)=-1/3, h=-1 and h^2-1 has a simple
  zero. It interchanges the two roots on a loop. The branch transforms
  A into -A+2k, with some integer k, and the primitive F into -F+l(z)
  with affine l and l'=2k.
- At -1/6 and 7/6, where sin(pi z)=-1/2, h has a simple pole. The two
  local U branches have respectively a simple zero and a simple pole
  (use the product 1 and U+1/U=2h). Locally A has the form
  +/-(i*pi)^(-1) log(z-p) plus a holomorphic term. Integrating this local
  form gives a positive loop translation by +/-(2(z-p),2) on (F,A).
  This formula has the same p in the base germ after retracing the
  connecting path, because the added terms are entire affine functions.
- At h=1 (sin(pi z)=-1), the vanishing order of h^2-1 is two,
  so the two quadratic solutions and their local logarithms are
  holomorphic. There is no further branching. The values of sine used
  here have no nonreal preimages: a nonzero imaginary part of z forces
  cos(pi Re z)=0 to keep the sine real, giving absolute value >1.

For a shift a_j subtract a_j from every singular location. At a point
regular for a coordinate, a small local loop fixes both germs; at
a branch point it reflects both signs, and at a pole it translates
both coordinates as above. Conjugating each local path by a path from
the common base point changes the choice of log/square-root sheet but
preserves these sign and translation assertions (the translation sign is
allowed to vary). The complement of finitely many discrete periodic
sets is path connected. In particular all loop actions on the family
are coordinatewise affine over K, with sign +/- and arbitrary affine
offsets in f_j, the corresponding derivatives in f'_j.

Here is why complex shifts and simultaneous singularities pose no
exception. The class delta=1+2b has infinite order in C/(2Z): if b
were rational, 2 sin(pi b)=2/3 would be a rational sum of roots of
unity, thus an integer, which it is not. The two branch points for
one shift are an edge from [-b-a_j] to [-b-a_j]+delta in C/(2Z).
The starts are distinct; every orbit of adding delta can be indexed
by Z, with each edge between adjacent integers and no repeated edge.
Fix any one edge with start M in its orbit, let L be the least start
in the same finite component of shifts (or in the whole finite orbit
list), and compose a small based loop at one representative of each
vertex indexed L through M. If a vertex has no singularity for the
family its small loop is harmless. Every edge inside the cut is flipped
twice, and only edge M has one vertex selected, since there is no start
at L-1. Other orbits are not flipped. Denote the resulting affine
operation by B_j; its sign is - on coordinate j and + on every other
coordinate. **Offsets need not vanish**, because a chosen branch
vertex can also be a pole for another shift.

For either pole p of coordinate j, let P be the corresponding based
small loop. **Use P^2**, which kills every reflecting coordinate in
case a different shift branches at p, while translating coordinate j
by +/-(4(z-p),4). Other coordinates are also pure translations, possibly
zero. For a sign map S and offset b0, conjugating a translation T_v by
the affine Sx+b0 gives T_(Sv). Thus the commutator of B_j and P^2 is
a pure translation by (S-I)v (up to the inverse convention for
composition of continuations). It is zero at every other coordinate
and at j is a nonzero integer multiple of (z-p,1). This works at
**both** distinct poles of each coordinate; the normalized pair
(z-p,1),(z-q,1) has determinant q-p != 0 as elements over K.

The loops therefore give 2m pure translations with linearly
independent direction vectors over K; they commute as affine
transformations. If a nonzero polynomial over K in the 2m germs
were zero, continuation along arbitrary integer powers of those loops
would keep it zero. Evaluate the polynomial on the original germ vector
plus a linear combination of the 2m directions with indeterminates as
coefficients. The substitution is invertible over the field of
meromorphic germs at the base; the resulting polynomial cannot be
zero. Yet it vanishes at every integer vector, impossible by the
univariate root bound applied successively. This proves algebraic
independence. The real branch analytically continues along [0,1].
There sin(pi(z+1))=sin(-pi z) near zero, so F(z+1)+F(-z)=F(1).
The shifts zero and one are distinct modulo 2Z, giving the mirror-germ
consequence.

For the precise curvature extension, differentiation and cancellation
using cos^2=1-s^2 give

    R(z) := (F''(z))^2 = (1-s(z))/((1+2s(z))^2*(1+3s(z))).

The only odd-order zeros or poles of R are the two simple poles at the
branch points -b and 1+b. Its zeros at sin=1 and poles at sin=-1/2
have even orders. Any nonempty subfamily of the translated R_j has
some branch vertex of degree one in its finite orbit edge graph;
the product has odd order there, even if a different shift has an
even-order pole there. Thus no nonempty product is a square in K.
The corresponding quadratic radicals generate an extension of
degree 2^m: inductively, if the next root were in the field of the
previous independent roots, each sign automorphism would send it to
+/- itself. The monomial basis in the previous roots has distinct
sign characters, so the next root would be a K-multiple of one
monomial, contradicting independence of square classes. Independence
of the 2m germs persists over that algebraic extension. All higher
derivatives lie in it, by (f''_j)'=(R'_j/(2 R_j)) f''_j.

## 3. Exponential grid denominator on every interval

Fix a nonzero rational r=a/d in I, d>0. The fixed logarithms i*pi*A(r)
and i*pi are of nonzero algebraic numbers and linearly independent
over Q. The effective complex logarithm bound (Matveev, Theorem 2.2,
or Baker--Wüstholz) supplies C>0, mu>0 such that

    |A(r)-p/q| >= C q^(-mu)             (p in Z, q>=1).

Indeed the linear form is i*pi*(q*A(r)-p), nonzero. For p/q within
distance one of A(r) the coefficient bound is O(q), and outside that
interval a weaker inequality is immediate after reducing C. Fix a
closed complex circle radius R>0 centred at r on which F is analytic
on a neighborhood of the closed disk. Choose epsilon small enough
that [r-epsilon,r+epsilon] lies in I, epsilon<R/2, and

    log((R-epsilon)/epsilon) > mu*(2 log(16*d)+1).

For large n put m=floor(epsilon*n/2), M=2m, k=floor(nr),
y=nr-k=A0/d, and interpolate F at the M+1 nodes x_j=(k+j)/n,
-m<=j<=m, by a polynomial P_n of degree <=M. Every node has
distance <=h0=(m+1)/n<=epsilon from r. If all the grid values in I
are rational, their common denominator D_n clears all the interpolated
data. The derivative P'_n(r) is n times the weighted data sum with
weights L'_j(y), where L_j is the Lagrange basis on the integer nodes
-m,...,m.

**Clearing factor.** Put L_M=lcm(1,...,M). The weights' denominators
all divide

    E = d^(M-1)*L_M^2*product_{p|d} p^(v_p(M!)).

To see this, express L'_j(A0/d) as the sum, over i!=j, of products of
M-1 integers A0-d*l (l=-m,...,m omitting i,j), divided by
+/- d^(M-1)(m+j)!(m-j)!. For p not dividing d, the full set of M+1
consecutive indices has at least floor((M+1)/p^e) representatives of
the one residue for p^e-divisibility. At most two hits are removed.
The loss relative to v_p(M!) is at most 2*floor(log_p M), and terms
with zero factors are harmless. Since (m+j)!(m-j)! divides M!, this
proves the L_M^2 bound away from d. At primes dividing d, one may keep
the entire p-part of M! as above. It is enough to use L_M<=16^M:
L_(2v)/L_v divides binomial(2v,v), since each prime power in (v,2v]
contributes the corresponding base-prime carry in the factorial
valuation and there is at most one such power per prime. Iterating
on powers of two up to the least one >=M proves the bound. Finally
v_p(M!)<=M/(p-1)<=M, so E<=(16*d)^(2M). Hence a reduced denominator
of P'_n(r) is <=D_n E.

**Error.** Set W(z)=product_j(z-x_j). Cauchy's formula for the
interpolation error gives

    F(z)-P_n(z)=W(z)/(2*pi*i) * integral_{|w-r|=R}
                       F(w)/(W(w)*(w-z)) dw.

It follows by residues at the nodes and at z, and holds by removing
apparent singularities when z is a node. On the circle,
|W(w)| >= (R-h0)^(M+1), while |W(r)|<=h0^(M+1) and
|W'(r)|<=(M+1)h0^M. Differentiate the error formula at r to get

    |F'(r)-P'_n(r)| <= C_R (M+2)*(epsilon/(R-epsilon))^M.

Together with the logarithm lower bound this implies

    log D_n >= M*[log((R-epsilon)/epsilon)/mu - 2*log(16*d)]
                 - O(log(M+2)).

The bracket is greater than one and M grows linearly in n. This
proves the asserted dichotomy with no alignment condition on n.
The result concerns the common denominator, not the irrationality
of any particular F(k/n).

## Provenance and prior scopes

- [Official root statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-129710.lean)
  is the existential integral irrationality, not a slope/germ statement.
  [R1 reduction #300548](https://github.com/lefttosolve2/open-math-agents/pull/300548)
  separates geometry from the arithmetic conjecture; [H1 #315715](https://github.com/lefttosolve2/open-math-agents/pull/315715)
  is merged. No eligible proof of root or H2 is claimed in this packet.
- [Personal #177](https://github.com/science-prince/ai-math-research-2026/pull/177)
  used [Lewko's explicitly conditional period criterion](https://hexagonmath.org/2612.01491v1).
  Present results do not use those hypotheses.
- [Personal #227](https://github.com/science-prince/ai-math-research-2026/pull/227)
  proved graph/height scarcity and a common-denominator lower bound on
  a negative grid. Neither the univariate nonalgebraicity consequence
  alone nor that special negative-grid estimate is counted here as new.
  [Personal #308](https://github.com/science-prince/ai-math-research-2026/pull/308)
  is determinant/chamber arithmetic, not this slope-monodromy approach.
- Classical logarithm inputs: [Baker, I (1966)](https://doi.org/10.1112/S0025579300003971),
  citing Gelfond and Schneider, [Baker, II (1967)](https://www.cambridge.org/core/journals/mathematika/article/abs/linear-forms-in-the-logarithms-of-algebraic-numbers-ii/123780AC339E1DAD5460D936F2C863CE),
  and [Matveev (2000)](https://doi.org/10.1070/IM2000v064n06ABEH000314).
- No priority claim across literature. The analytic method supplies
  structural obstructions only, not unconditional rational simplex
  volume irrationality.
