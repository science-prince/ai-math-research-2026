# An entropy transfer and a 2-adic spectrum for the odd-term density problem

**Original queue #18, MSE 158293.** The original starts at \(u_0=2\), and asks
whether the odd-term frequency is \(2/3\). This packet does **not** prove that
claim or the corresponding Left to Solve H2. It gives a strictly weaker
sufficient criterion, a sharp entropy cost for deviation from the target
frequency, and a classification of generic and exceptional 2-adic seeds.
The finite cylinder classification is formalized in Lean; the analytic
and measure-theoretic parts below are paper proofs.

## 1. The missing bit of the parity dynamics

Write the four-branch map as
\[
  f(x)=\frac{3x+c(x)}2,\qquad
  c(x)=
  \begin{cases}
  2&x\equiv0\pmod4,\\
  1&x\text{ odd},\\
  0&x\equiv2\pmod4.
  \end{cases}
\]
The rules extend to \(\mathbb Z_2\), the inverse limit of the rings modulo
powers of two. In particular \(c=1\) records an odd state, and \(c=0,2\)
supply an additional bit at even states. An even state always maps to an
odd one. For a given output \(y\) the three putative inverse maps are
\(g_d(y)=(2y-d)/3\). The branch \(d=1\) is valid for every \(y\); the
branches \(d=0,2\) are valid exactly when \(y\) is odd. These assertions
follow by reduction modulo four, including their converses. We may divide
by 3 in \(\mathbb Z_2\) because it is a unit.

Consequently the possible infinite correction words are *exactly* the
words on \(\{0,1,2\}\) with no adjacent non-1 letters. Indeed, a nonempty
finite admissible word \(w=(d_0,\ldots,d_{n-1})\) is obtained by composing
its \(g_d\)'s starting with any tail \(y\in\mathbb Z_2\) if its last letter
is 1, or with any odd tail if its last letter is 0 or 2. Every earlier
inverse is then legal by admissibility. The affine composition is
\[
 x=\frac{2^n y-T(w)}{3^n},
 \quad T(w)=\sum_{i=0}^{n-1}2^i3^{n-1-i}d_i.
\]
Its range is one residue class modulo \(2^{n+\epsilon(w)}\), with
\(\epsilon(w)=\boldsymbol 1_{\{d_{n-1}\ne1\}}\). Nested prefix classes
define a unique 2-adic starting value for an infinite word; every possible
tail cylinder is nonempty and the radii tend to zero. This gives a
homeomorphism under which \(f\) is the left shift. Lean proves the
parallel exact integer-cylinder assertion, all-length feasibility, and the
finite affine identity. The passage to the inverse limit is on paper.

For a uniformly chosen 2-adic seed (Haar measure), the above formula for
the cylinder mass is \(2^{-(n+\epsilon(w))}\). Summing out the extra bit,
the ensuing odd indicator \(Z_j=\boldsymbol 1_{\{c_j=1\}}\) obeys the
Markov law already proposed heuristically in the original thread and
used in reduction R1. Initially the two states are equally likely.
The transitions are \(0\to1\) with certainty and \(1\to0,1\) with equal
probabilities. The exact Haar probability of a specified admissible
parity word with \(k\) ones is
\(\pi_L(w)=2^{-k-\boldsymbol 1_{\{w_{L-1}=0\}}}\).
One way to see it is that the fixed parity prefix costs one initial bit
and one bit after each nonfinal 1. Equivalently, each of the other
\(L-k\) positions has two correction labels in the cylinder calculation.

## 2. A weaker transfer than the collision criterion H2

Write \(S_L=\sum_{i=0}^{L-1}(Z_i-2/3)\). Under the reference law
\(\pi_L\), set \(M_{i+1}=Z_{i+1}-(1-Z_i/2)\). Conditionally on
\(Z_0,\ldots,Z_i\), this is zero if \(Z_i=0\), or an equally likely
\(\pm 1/2\) if \(Z_i=1\). Its conditional moment-generating function
is bounded by \(\cosh(t/2)\le e^{t^2/8}\) (e.g. compare the coefficients
of the two power series). With \(s_i=Z_i-2/3\) the exact identity is
\[
 S_L=\frac23\sum_{i=0}^{L-2}M_{i+1}+\frac23s_0+\frac13s_{L-1}.
\]
The last two terms have absolute sum bounded by \(2/3\), so iterated
conditional expectation gives, for all real \(t\),
\[
 \log \mathbb E_{\pi_L} e^{tS_L}
 \le \frac23|t|+\frac{L-1}{18}t^2.
\]
The reference law has positive mass on every admissible word. For any law
\(\rho\) supported there, Jensen's inequality applied to
\(e^{t S_L}\pi_L/\rho\) on the support of \(\rho\) yields
\(t\mathbb E_\rho S_L\le D(\rho\Vert\pi_L)+\log \mathbb E_{\pi_L}e^{tS_L}\),
where \(D\) is relative entropy in natural logarithms. Apply it with both
signs, then minimize over \(|t|>0\) (use a limit at zero if \(D=0\)).
Hence
\[
 \frac{|\mathbb E_\rho S_L|}{L}
 \le \frac{2}{3L}
      +\frac{\sqrt{2(L-1)D(\rho\Vert\pi_L)}}{3L}.
\]
The inequality also holds at \(L=1\) directly.

For a *single fixed seed* \(x\), let \(\rho_{L,K}\) be the empirical law
of its parity blocks of length \(L\) starting at \(0,\ldots,K-1\), and
let \(p_K=K^{-1}\sum_{k<K} Z_k\). Averaging the same indicator over the
shifted windows instead of the first \(K\) terms changes its value by
at most \((L-1)/(2K)\): shift \(i\) replaces at most \(i\) positions and
the sum changes by at most \(i\). Thus
\[
 \boxed{|p_K-2/3|\le
 \frac{L-1}{2K}+\frac{2}{3L}
       +\frac{\sqrt{2(L-1)D(\rho_{L,K}\Vert\pi_L)}}{3L}.}
\]
In particular, \(\liminf_{L\to\infty} L^{-1}\limsup_{K\to\infty}
D(\rho_{L,K}\Vert\pi_L)=0\) suffices. Choose an arbitrarily large good
\(L\), then send \(K\) to infinity. There is no independence assumption
on the actual orbit or on its overlapping windows.

For comparison, let \(Q=2^{L+1}\), let \(v_r\) be the empirical
frequencies of the \(Q\) starting residues, and \(E_{L,K}=Q\sum_r v_r^2\).
The grouping map from residues to length-\(L\) parity words is well
defined by Section 1 and takes uniform residues to \(\pi_L\). The
log-sum inequality and Jensen give
\[
  D(\rho_{L,K}\Vert\pi_L)\le D(v\Vert U_Q)
  =\sum_{r:v_r>0}v_r\log(Qv_r)\le\log E_{L,K}.
\]
Therefore even subexponential collision growth along a subsequence of
precisions, in the stated order of limits, is sufficient. In contrast,
H2 requires sublinear normalized collision growth. This full-residue implication is a comparison, not a novelty claim:
[personal PR #302](https://github.com/science-prince/ai-math-research-2026/pull/302)
already proves a stronger collision-rigidity dichotomy for stationary
limits (subexponential full-residue collision along a subsequence
forces the canonical law), and [#210](https://github.com/science-prince/ai-math-research-2026/pull/210)
gives a related adaptive-depth formulation. The new criterion here
is the *projected parity-block* entropy bound and its finite deviation
constant, which do not require convergence of the full residue tables.

The weakening is strict among 2-adic seeds. Choose a stationary
Markov-typical parity path with the above transitions and put \(c=0\)
at **every** even state, and \(c=1\) at odd states. This defines an allowed
correction path and hence a unique seed. Its odd density is \(2/3\).
At each fixed precision \(m\), all starting residues modulo \(2^m\)
come from the at most \(F_{m+2}\) possible length-\(m\) correction words
on \(\{0,1\}\) with no adjacent zeroes (a length-\(m\) word already fixes
the residue modulo \(2^m\)). Here \(F_0=0,F_1=1\). Consequently its
normalized full residue collision is at least \(2^m/F_{m+2}\)
for every \(K\), exponential in \(m\). Nevertheless, for fixed \(L\)
its empirical parity law tends to the stationary one, whose relative
entropy from \(\pi_L\) is the constant
\(\frac13\log(2/3)+\frac23\log(4/3)\), coming entirely from the initial
parity. This is an example for the dynamical system on \(\mathbb Z_2\),
not a counterexample to H2 at the integer seed 2. The periodic examples
in #302 already separate the *one-point* parity marginal from H2;
this example has the usual stationary distribution of **every finite
parity block**, not just the usual single-time odd frequency.

### Sharp entropy cost of a different density

For any distribution \(\rho_L\) on admissible parity words let
\(\bar k\) denote its mean number of ones. There are exactly
\(\binom{k+1}{L-k}\) words with \(k\) ones (choose the gaps for the
isolated zeroes). Conditional entropy is bounded by the log of this
count. The binomial entropy bound and concavity of the perspective
of the binary entropy \(H(q)=-q\log q-(1-q)\log(1-q)\) give
\[
 H(\rho_L)\le\log(L+1)+(\bar k+1)
    H\left(\frac{L-\bar k}{\bar k+1}\right).
\]
For completeness the binomial bound comes from
\(1\ge\binom ab q^b(1-q)^{a-b}\) at \(q=b/a\); perspective
concavity follows by Jensen with weights proportional to \(a\).
The cross entropy against \(\pi_L\) is at least \(\bar k\log2\).
If \(\bar k/L\to p\), then \(1/2\le p\le1\), and
\[
 \liminf_{L\to\infty}\frac{D(\rho_L\Vert\pi_L)}{L}
 \ge p\left[\log2-H\left(\frac{1-p}{p}\right)\right].
\]
This lower bound is sharp for every \(p\): use the stationary Markov
law with \(0\to1\) certain and \(1\to0\) with probability \(q=(1-p)/p\).
It has mean \(pL\), entropy \(H(p)+(L-1)pH(q)\), and cross entropy
\(pL\log2+O(1)\) by the exact formula for \(\pi_L\). This also applies
to the period-two and all-ones boundary laws. The asymptotic cost
vanishes exactly at \(p=2/3\).

## 3. Almost-everywhere collision law and the dimension spectrum

The stationary correction law has masses \(1/6,2/3,1/6\) on \(0,1,2\).
Its transitions are those determined by the Haar cylinder masses:
from 1 the next label has probabilities \(1/4,1/2,1/4\), from 0 and 2
the next label is 1. Hence it defines the invariant measure
\(d\mu/dx=2/3\) on even 2-adic seeds and \(4/3\) on odd ones, because
only the initial probabilities differ from Haar by those factors.
The finite-state chain is irreducible and aperiodic. For each fixed
modulus \(2^m\), membership in a residue class is a function of the
first \(m\) correction labels. The ergodic theorem on these cylinders
therefore applies simultaneously to all countably many moduli.
Haar and \(\mu\) are equivalent. Thus for Haar-almost every seed the
individual residue frequencies tend to \(2/(3Q)\) on each even residue
and \(4/(3Q)\) on each odd residue when \(Q=2^m\), \(m\ge1\). The
normalized collision then tends to
\[
 Q\left[\frac Q2\left(\frac{2}{3Q}\right)^2+
        \frac Q2\left(\frac{4}{3Q}\right)^2\right]=10/9.
\]
The invariant weights and value \(10/9\) were already obtained in #302;
the cylinder representation gives the stated almost-everywhere orbit
law. In particular these seeds satisfy the two-step limit in H2. A null
exceptional set can contain a specified integer seed, so this says
nothing by itself about \(x=2\).

Equip \(\mathbb Z_2\) with the metric \(d(x,y)=|x-y|_2\).
For \(1/2\le p\le1\), the set \(E_p\) of seeds with limiting odd
frequency \(p\) has dimension
\[
 \boxed{\dim_H E_p=
 \frac{pH((1-p)/p)+(1-p)\log2}{\log2}.}
\]
There are no other frequencies. To prove the upper bound, the number
of length-\(n\) correction words with \(k\) ones is
\(2^{n-k}\binom{k+1}{n-k}\) by the gap construction and independent
labels at each zero position. The associated cylinders have diameter
at most \(2^{-n}\). For every fixed tolerance on \(k/n-p\), the binomial
entropy bound and the continuity of the entropy rate bound the
exponential rate of this cylinder cover, uniformly over the allowed
\(k\). Apply the cover to the seeds satisfying the tolerance for every
sufficiently large \(n\), a countable union over the start index,
and then let tolerance decrease to zero.

For the lower bound, use the stationary parity chain in the
previous section at the specified \(p\); give each non-1 position its
independent fair label 0 or 2. The ergodic law gives the frequency
\(p\) and almost-sure negative log cylinder mass per unit length
\(pH(q)+(1-p)\log2\), by the transition frequencies of
\(1\to0\) and \(1\to1\) and the independent label factor.
A depth-\(m\) dyadic ball around such a typical point lies between
the cylinders of lengths \(m\) and \(m-1\); these cylinders have
depth \(n\) or \(n+1\). Its local mass exponent is the asserted
dimension. The mass distribution inequality gives the lower bound
(restrict to a positive-mass subset where the small-radius mass
bound is uniform). At \(p=1/2\) one can fix a phase of the strict
alternation and use the independent labels, giving dimension \(1/2\).
At \(p=1\) the lower bound is zero and the all-1 word is realized.
The range is forced by the forbidden adjacent zeroes of the parity
word. The dimension is one at \(p=2/3\).

## 4. A bounded real coordinate, with sharp constants

Let \(\lambda=2/3\) and define the real, nonnegative coordinate
\(B(x)=\frac13\sum_{i\ge0}\lambda^i c(f^i x)\) on \(\mathbb Z_2\).
This is the shifted form \(B=1+\delta(x+1)\) of #302's
round-to-even shadow on nonnegative integers. Their branchwise bounds,
sharp endpoints and residue aperiodicity are prior work. The new
statements below are exact interval images on all 2-adic seeds and
sharp Hölder control. It obeys \(B(x)=(c(x)+2B(fx))/3\).
Its exact image is
\(I=[2/5,8/5]\), with branch images
\[
  I_0=[2/5,14/15],\quad I_1=[3/5,7/5],\quad I_2=[16/15,8/5].
\]
Indeed \(I_1=(1+2I)/3,\ I_0=2I_1/3,\ I_2=(2+2I_1)/3\), and
their union is \(I\). Every finite admissible prefix extended with
all 1's has value in the announced intervals by backward induction.
Taking limits proves inclusion. Conversely, for a point of \(I\)
choose a branch interval containing it, then invert its affine map
and continue. If its label was not 1 its inverse image is in \(I_1\),
so next choose label 1. The bounded tail remainder vanishes, and
the resulting admissible word is realized. Endpoints occur at the
periodic corrections \(01\,01\ldots\) and \(21\,21\ldots\).

The global Hölder exponent \(\alpha=\log(3/2)/\log 2\) and constant
\(9/5\) are sharp:
\[
 |B(x)-B(y)|\le (9/5)|x-y|_2^\alpha.
\]
If the first differing correction is at \(j\), the difference of
the real coordinates contracts by exactly \(\lambda^j\) from the
shifted pair. While corrections agree, the equality
\(2(fx-fy)=3(x-y)\) expands 2-adic distances by 2. At the
first difference the distance is 1 for an odd/even pair
(real difference at most 1 by the branch intervals), or \(1/2\)
for labels 0 versus 2 (real difference at most \(6/5\)).
The latter gives exactly \((6/5)/(2^{-\alpha})=9/5\);
the endpoint pair attains it. Prepend arbitrarily many 1's
to the endpoint words to see that no larger exponent works.

For any nonnegative integer orbit, telescoping gives
\(\gamma=\lim_{n\to\infty}\lambda^n u_n=u_0+B(u_0)\) and the
sharp all-seed bound
\[
 \frac25\le (3/2)^n\gamma-u_n=B(u_n)\le\frac85.
\]
The bounds are attained over \(\mathbb Z_2\), and are sharp as
infimum and supremum over nonnegative starting integers, since
every finite endpoint prefix has infinitely many nonnegative
integer representatives. No assertion of endpoint attainment for
a positive integer is made.

An additional finite check follows from this coding. There are
\(2^n+(-1)^n\) 2-adic points fixed by \(f^n\). Their length-\(n\)
words are precisely cyclically admissible words; the \(3\times3\)
adjacency matrix for labels \(0,1,2\) is
\(\left(\begin{smallmatrix}0&1&0\\1&1&1\\0&1&0\end{smallmatrix}\right)\),
with eigenvalues \(2,-1,0\), so its \(n\)-th power has that trace
for \(n\ge1\). The point of a periodic word is
\(x=-T(w)/(3^n-2^n)\); as a real rational number it lies in
\([-8/5,-2/5]\). Any positive integer evolves to larger positive
integers, so its **correction** word cannot be eventually periodic.
The aperiodicity consequence is an alternative derivation of #302's
mod-four aperiodicity: at odd states the next parity distinguishes
residues 1 and 3, so correction labels recover the mod-four word by
one-step lookahead. This does not establish aperiodicity of the parity
word, or the fixed-seed frequency.

## 5. What remains

R1's collision property remains open at 2. The parity entropy
criterion reduces what needs to be controlled but still needs a
nontrivial bound for this deterministic orbit. Neither the exact
finite prefix diagnostics nor the generic 2-adic theorem supplies
it. No official submission claimed.
