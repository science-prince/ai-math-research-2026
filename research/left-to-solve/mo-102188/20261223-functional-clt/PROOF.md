# Uniform Gaussian fluctuations of the Markov-set cardinality

**Scope.** [MO 102188](https://mathoverflow.net/questions/102188), original
list #54. The public [upstream #268776](https://github.com/lefttosolve2/open-math-agents/pull/268776)
already gave a paper proof of the one-time Gaussian limit via the
matching and diagonal approach (credited there to @alecdibble). That is
prior work. This packet gives a new same-history functional limit and
uniform moment estimate by strengthening cut localization quantitatively.
It is a paper theorem, not an official submission or priority claim.

## Theorem

Use one stream \(U_1,U_2,V_2,\ldots\) of independent uniform heights
on \([0,1]\). Let \(C_m\) count the survivors after \(m\) insertions
and right-neighbor deletions in the original sense, and put \(C_0=0\).
For \(m>0\) define
\[
 X_m=\sum_{i=1}^m{\bf1}_{U_i\le i/m}-\sum_{i=2}^m{\bf1}_{V_i\le i/m},
 \qquad X_0=0.
\]
The superscript \(c\) means subtract the exact expectation. For every
fixed \(p\ge1\),
\[
 \left\|\max_{0\le m\le n}|C_m^c-X_m^c|\right\|_{L^p}
 \ \le\ C_p\sqrt n(\log n)^{-1/16}\sqrt{\log\log n}
 \quad\text{for all sufficiently large }n.                         \tag{1}
\]
In particular the polygonal interpolation of \(C_m^c/\sqrt n\) on
the grid \(m/n\), \(0\le m\le n\), converges weakly in \(C[0,1]\) to
\[
 G(0)=0,\qquad G(t)=B(t^3)/(\sqrt3\,t)\quad(t>0),
 \qquad K(s,t)=\frac{\min(s,t)^2}{3\max(s,t)}\quad(s,t>0),
\]
where \(B\) is standard Brownian motion and \(K\) is the covariance.
In log time the process \(e^{-u/2}G(e^u)\), \(u\le0\), is the
restriction of a stationary Ornstein--Uhlenbeck process of variance
\(1/3\) and decay rate \(3/2\). This describes the dependence across
times, not just the marginal laws. We retain the exact means.

## 1. Matching and mean increments

Place positive points \((i/m,1-U_i)\) and negatives
\((j/m,1-V_j)\), \(j\ge2\). A negative can match a positive
coordinatewise below it. The original algorithm chooses the eligible
available positive of greatest height. This greedy matching is
maximum by an exchange: process the negatives in order and fix each
earlier greedy choice in a maximum matching. If the desired positive
was assigned to a later negative, transfer the other available
positive formerly assigned to the current negative to that later
one. It is no higher and was available earlier, hence eligible.
With either old assignment missing, the same change preserves or
improves cardinality; with no eligible positive no earlier
agreement can be retained and match the current negative.
Ties of heights are null. By Hall deficiency,
\[
 C_m=\max_{D\text{ upper}}\mu_m(D),
\]
where \(\mu_m\) is signed count. The negative neighbors of a subset
of positives are the negatives in its upward closure, and for an
upper set all neighbors of the positives it contains are in it.
Taking upward closures of finite point sets also proves measurability
of the maximum. \(D_0=\{(t,y):t+y\ge1\}\) has score \(X_m\).

The cardinality is nondecreasing. Splitting any upper set into the
old \(a\) times and the next \(d\) shows
\(C_{a+d}\le C_a+\widehat C_d\), where \(\widehat C_d\) is the
algorithm on the fresh draws with the first of its deletions
omitted. Indeed maximize the two scores separately after rescaling
time, and removal of the first new negative cannot decrease the
second maximum. The fresh block has the law of \(C_d\), so, by the
classical matching order bound and the coupling below,
\[
 0\le\mathbb EC_{a+d}-\mathbb EC_a\le\mathbb EC_d
 \le C\sqrt d(\log(2+d))^{3/4}.                                    \tag{2}
\]

## 2. Quantitative Poisson comparison

Let \(F(s)\) be the expected optimum for independent positive and
negative uniform Poisson lists of intensity \(s\) each on the square.
Conditioning on total count gives independent fair signs. By
symmetry the expected unmatched positive count equals half the
expected total unmatched count. The stochastic upright matching
bound of [Coffman--Shor](https://doi.org/10.1137/0404005), together
with the lower bound credited there, gives
\(F(s)\asymp\sqrt s(\log s)^{3/4}\) for large \(s\): using
\(\lfloor2s\rfloor\) instead of the Poisson count costs \(O(\sqrt s)\)
in expectation, since changing one marked point costs at most one.
In an axis-aligned rectangle of area \(c>0\) the expectation is
\(F(cs)\) by an increasing affine rescaling.

We need the following uniform rate, strengthening the comparison
in the one-time argument:
\[
 \frac{F(cr)}{F(r)}
 =\sqrt c\left[1+O\big((\log\log r/\log r)^{3/4}\big)\right],
          \qquad (\log r)^{-2}\le c\le 1.                           \tag{3}
\]
Here are details, including the uniformity as \(c\) decreases.
For a Poisson score \(Z\) given by a cut maximum, or a sum of local
maxima over disjoint cells, of total intensity \(q\), we have
\[
 \Pr\{|Z-\mathbb EZ|>C(\sqrt{(q+1)v}+v)\}\le C e^{-c_1v},\quad v\ge1.
                                                                    \tag{4}
\]
Conditioned on the total \(l\), bounded differences applies with
a replacement costing at most two. The conditional means are
one-Lipschitz in count, because an addition costs at most one.
On the Poisson concentration event
\(|l-q|\le C(\sqrt{qv}+v)\), their deviation from the unconditional
mean is at most \(|l-q|+\sqrt q\); also \(\sqrt{lv}\) is then
\(O(\sqrt{(q+1)v}+v)\). This proves (4) by the Poisson Chernoff bound.
Fixed signed counts have the same bound.

Set \(h=\lfloor\sqrt r/(\log r)^6\rfloor\), use an \(h\times h\) grid,
and take \(s=cr\). The cell mean per color \(\lambda=s/h^2\)
lies between fixed positive multiples of \((\log r)^{10}\) and
\((\log r)^{12}\). For an upper set the wholly included cells
and the touched cells are both upper sets in the grid order
(open cell interiors suffice, since grid lines have zero risk).
There are at most \(16^h\) pairs of these two sets by the monotone
path enumeration. Two partially cut cells cannot have both
indices strictly increasing. Consequently their sequence, sorted
by first index increasing and second decreasing within a tie,
has at most \(2h-1\) elements: after the first, at least one of
the two indices strictly advances in its allowed direction.
Thus the extra score over grid full cells is at most the sum
of the local optima in one of at most \(16^h\) patterns of at most
\(2h\) cells. Writing \(M_h(s)\) for the whole-cell optimum,
(4), a union bound with \(v=C'h+w\) and integration give
\[
 0\le F(s)-\mathbb EM_h(s)
 \le 2hF(\lambda)+O(h\sqrt{\lambda+1}+h)
 =O\big(\sqrt s(\log\log r)^{3/4}\big).                              \tag{5}
\]

To compare \(M_h(s)\) across intensities on the same grid, use the
Poisson \(\lambda\)-quantile \(Q\) of the probability \(\Phi(G)\)
for a standard normal \(G\). Set \(T=\sqrt{32\log r}\) and
\(\sigma=\sqrt\lambda\). Uniformly when \(|G|\le T\),
\[
 |Q-\lambda-\sigma G|\le C T^3.
\]
Indeed at standardized lattice \(z=(j-\lambda)/\sigma\) with
\(|z|\le3T\), Stirling and Taylor give the Poisson mass as
\(\varphi(z)/\sigma\,(1+O(T^3/\sigma))\).
The matching normal lattice interval has relative error
\(O(T/\sigma)\) from this leading mass, and both tails outside
\(3T\) are \(O(e^{-3T^2})\) by Chernoff. Summing toward either
side shows that at lattice points \(|z|\le T+1\) the strict
Poisson CDF and \(\Phi(z)\) differ by at most
\(C(T^3/\sigma)\min(\Phi(z),1-\Phi(z))\).
The discarded tails are negligible compared with the smaller
normal tail at these points. That smaller tail is bounded by a
constant times the normal density; on intervals of length
\(O(T^3/\sigma)\) in this range the density ratio tends to one
since \(T^4/\sigma\to0\). Bracket the quantile just outside
\(G\pm C'T^3/\sigma\) on the lattice to obtain the stated bound.

Couple the colors independently on each cell. Errors in the
differences \(Q_+-Q_- -\sigma(G_+-G_-)\) are independent across
cells and symmetric. Truncate them to zero unless both normals
have modulus at most \(T\); this preserves independence and
symmetry. The expected total discarded absolute error is
\(O(h^2\sigma e^{-T^2/4})=o(1)\) by Cauchy--Schwarz and the
\(O(\lambda)\) second moment bound. For independent symmetric
errors bounded by \(b\), the expected maximum absolute cut score
is at most \(2b\sqrt{\pi/2}\,W_h\), where \(W_h\) is the cut
maximum expectation for iid standard normal weights. To see
this, condition on the amplitudes, randomize signs, and observe
that expectation of the maximum is even convex in each amplitude
separately, hence increases when they are raised to \(b\).
Then compare the deterministic amplitude to the mean absolute
normal \(\sqrt{2/\pi}\) by Jensen. The empty cut and symmetry
give the factor two for absolute values. It follows that
\[
 \mathbb EM_h(s)=\sqrt{2\lambda}\,W_h+O(T^3 W_h)+o(1).
\]
We have \(W_h\ge h/\sqrt{2\pi}\) by choosing the empty or full grid.
The errors in (5) are relatively
\(O((\log\log r/\log r)^{3/4})\) by the matching order estimate
for \(F(s)\), uniformly over the prescribed range. The relative
Gaussian error \(O(T^3/\sqrt\lambda)\) is smaller, giving (3)
by comparing \(s=cr,r\) on the identical grid.

Next, there is a coupling comparing all Poisson cut scores at
intensity \(m\) to the alternating process:
\[
 \Pr\{\sup_D|\mu_m(D)-\mu_m^{\rm P}(D)|
              >C(\sqrt{mv}+v)\}\le C e^{-c_2v},\quad v\ge1.          \tag{6}
\]
Construct each color from an infinite iid planar list, retaining
first \(m\) or \(m-1\) for the fixed list and first independent
Poisson(\(m\)) count for the Poisson list. Difference in counts
costs at most the number differing, with the displayed tail.
Sort the two fixed lists independently in time and move their
times to \(i/m\) or \(j/m,\ j\ge2\). The [DKW bound](https://doi.org/10.1214/aop/1176990746)
on empirical CDFs and the \(O(1/m)\) offset for the missing negative
give maximal movement \(H\le C(\sqrt{v/m}+1/m)\) off an event of
size \(Ce^{-c v}\). Sorted heights are independent uniforms
conditional on the time lists.
In a height strip, horizontal slice time thresholds of an upper
set vary between its infimum and supremum. Summed over \(h'\)
strips for \(h'=\lceil\sqrt m\rceil\), these ranges total at most
one by monotonicity. A point of changed membership has deterministic
time in the strip's threshold range expanded by \(H\) on both
sides. Round endpoints outward onto the \(h'\) time grid
(clipping to the square). There are at most \(\exp(O(h'))\)
possible rounded lists, since the two lists of endpoints are
monotone; their total interval lengths are at most \(3+2h'H\).
Given the iid times, a fixed list captures a sum of independent
height indicators with mean at most \(C(m/h'+mH+1)\):
an interval of length \(l\) contains at most \(ml+2\) deterministic
times per color, and a strip has height \(1/h'\).
Take its exponential moment at parameter 1 and a union bound over
all lists. The maximum is at most \(C(h'+mH+1)+v\) off a conditional
event of probability \(e^{-v}\). This proves (6). Integration
also gives an \(O(\sqrt m)\) mean difference, justifying (2).

## 3. Shrinking band localization at a fixed horizon

Put \(\epsilon=K(\log m)^{-1/8}\) for any fixed \(K\ge1\). For large
\(m\) (depending on \(K\)), the probability that any maximizing
cut fails to agree with \(D_0\) outside the closed band
\(|t+y-1|\le\epsilon\) is at most
\[
 C_K(\log m)^C m^{-c_3 K^4},                                       \tag{7}
\]
with \(c_3>0\) independent of \(K\). Indeed, an offending upper set
has a vertical slice threshold \(y=y(t)\) with
\(|t+y-1|\ge\epsilon\). This remains true for empty/full slices
and for a choice of including or excluding the threshold point.
Bracket \(t,y\) by a deterministic mesh box of side
\(\delta=1/\lceil(120/\epsilon^2)^2\rceil\). Below-left of the
lower box corner the cut is empty; above-right of the upper
corner it is full, contributing just a fixed signed count.
The remaining three rectangles are left of the box above its
lower height, right of it below its upper height, and its entire
time strip. Each part of the cut is bounded above by the upper-set
optimum of its rectangle. There are only \((\log m)^{O(1)}\)
mesh choices (boundary lines null for Poisson). Every positive
rectangle area is at least \(\delta^2\ge(\log m)^{-2}\) eventually.
Thus (3) bounds the expected sum divided by \(F(m)\) by
\[
 \sqrt{t(1-y)}+\sqrt{(1-t)y}+4\sqrt\delta
       +O((\log\log m/\log m)^{3/4}).
\]
The first two terms are the dot product of the unit vectors
\((\sqrt t,\sqrt{1-t})\) and \((\sqrt{1-y},\sqrt y)\).
Their gap from one is half the squared distance, at least
\((t+y-1)^2/8\), by taking only the first component and bounding
the sum of its two square roots by 2. The area rounding errors
are bounded by \(\sqrt{2\delta}\) on each side and \(\sqrt\delta\)
for the strip; the displayed \(4\sqrt\delta\) is at most
\(\epsilon^2/30\). The relative rate in (3) is \(o(\epsilon^2)\).
Hence the expected rectangle upper bound is smaller than
\(F(m)\) by at least a fixed multiple of \(\epsilon^2 F(m)\).
Concentrate simultaneously the rectangle maxima, fixed full
scores and unrestricted optimum using (4), with errors smaller
than this gap divided by a sufficiently large constant.
At deviation scale \(c_4\epsilon^2 F(m)\) the concentration
exponent is \(c\epsilon^4(\log m)^{3/2}=c K^4\log m\).
Use (6) with \(v\) a small constant multiple of \(K^4\log m\)
to transfer the inequalities for all cuts without exhausting the gap.
This yields (7) by a union bound. In particular, for any
desired fixed polynomial failure exponent one can choose \(K\)
large enough.

## 4. Small conditional variances and a polylogarithmic mesh

Set \(R_m=C_m-X_m\). Restrict the cut maximum in \(R_m\) to upper
sets agreeing with \(D_0\) outside the band, and call it
\(\widetilde R_m\). This is measurable by considering the compulsory
upper region joined to the upward closures of finite subsets of
band points: every admissible cut membership on the sample is
represented this way, and no closure reaches the forbidden lower
region. Point contributions to a difference of scores are zero
outside the band. For a single height, all off-band values give
the same \(\widetilde R_m\), a move from off-band to in-band
changes the value by at most one, and arbitrary replacement costs
at most two. A uniform height is in-band with probability
at most \(2\epsilon\).

Expose the heights one at a time in the Doob martingale of this
restricted residual. Given past heights, the conditional-mean
function of the next height is a fixed sentinel value outside
the band and differs by at most one inside (integrate over an
identical future). Thus its conditional variance is at most
its second moment about the sentinel, at most \(2\epsilon\).
Martingale differences are bounded by two. For a centered
difference \(D\) bounded by two, Taylor expansion gives the
conditional exponential bound
\(\mathbb E(e^{\theta D}\mid\mathrm{past})
 \le\exp(C\theta^2\mathbb E[D^2\mid\mathrm{past}])\)
when \(|\theta|\le1/4\). Iterating and optimizing \(\theta\)
gives
\[
 \Pr\{|\widetilde R_m^c|>C(\sqrt{m\epsilon v}+v)\}
          \le C e^{-c v},\quad v\ge1.                              \tag{8}
\]
No conditioning on a random optimizer is used.

For horizon \(n\) sample the integer multiples of
\(d=\lfloor n/(\log n)^4\rfloor\) in \([0,n]\), plus \(n\).
There are \(J=O((\log n)^4)\) times, and every nonzero one is at least
\(d\). Choose \(K=K_p\) so (7) is \(O(m^{-4p-10})\).
The two residuals are bounded by \(2m\) and coincide on
localization, so their centered differences at the mesh have
\(L^p\) maximum \(o(\sqrt n/\log n)\), by a union bound and
the deterministic bound. In (8) use
\(\epsilon_m=O_p((\log n)^{-1/8})\) at the mesh times.
Applying a union bound with \(v=C'\log(2J)+w\) and integrating
the \(e^{-c w}\) tail proves
\[
 \|\max_{m\text{ on mesh}}|R_m^c|\|_p
 =O_p(\sqrt n(\log n)^{-1/16}\sqrt{\log\log n}+\log\log n).
\]
Between consecutive mesh endpoints \(a,b\) the centered actual
cardinal is bracketed by \(C_a^c-h,C_b^c+h\), where
\(h=\mathbb EC_b-\mathbb EC_a\le C\sqrt d(\log(2+d))^{3/4}\)
by (2). For integers \(l\ge j\), \(X_l-X_j\) is a signed sum
of independent indicators for old threshold switches from
\(i/j\) to \(i/l\), and for new indices. The switch probabilities
sum to at most \((j+1)(l-j)/(2l)\le l-j\) per color when \(j>0\);
the new indicators have sum of probabilities at most \(l-j\).
At \(j=0\) there are just new indicators.
Bernstein and a union bound on at most \(2n+2\)
endpoint/interior pairs give \(L^p\) maximum centered diagonal
oscillation \(O_p(\sqrt{d\log n}+\log n)\).
Subtracting \(X_m^c\) from the monotone bracket proves (1),
since both interpolation errors are smaller than the mesh error.
The first mesh interval uses \(C_0=X_0=0\), so no cutoff near
time zero is required.

## 5. The limiting dependence law

At \(1\le m\le l\), the two thresholds of a shared uniform
height are nested, with indicator covariance \((i/l)(1-i/m)\).
Both colors contribute except the first negative missing. Hence
\[
 \mathrm{Cov}(X_m,X_l)
 =2\sum_{i=1}^m (i/l)(1-i/m)-(1/l)(1-1/m)
 =\frac{m^2-1}{3l}-\frac{m-1}{ml}.                                 \tag{9}
\]
A fixed linear combination across several scaled times is a sum
of independent centered bounded terms, one per draw. After
division by \(\sqrt n\) the Lindeberg condition is automatic and
(9) gives the Gaussian finite-dimensional laws, including
degenerate combinations. To show tightness, the switch bound
in §4 bounds the sum of second and fourth moments of individual
centered contributions to \(X_l-X_j\) by \(O(l-j)\).
Expanding the fourth power using independence gives
\(\mathbb E|X_l^c-X_j^c|^4\le C(l-j)^2\) for \(l>j\).
Linear interpolation and division by \(\sqrt n\) yield fourth
moment increment bound \(C|t-s|^2\) at all continuous times:
inside a cell use the fourth power of the interpolation factor
times \(C/n^2\), and for a longer interval split into at most
two end-cell pieces and the middle grid stretch. Kolmogorov
tightness in \(C[0,1]\) follows. The limit covariance is that of
\(B(t^3)/(\sqrt3\,t)\), continuous at zero by any Brownian
Hölder exponent between \(1/3\) and \(1/2\). The bound (1) transfers
the limit uniformly. The centered cardinal step functions also
have the same limit in the usual Skorokhod space, since their
individual jumps are at most \(1/\sqrt n\).
Substitution gives log-time covariance
\(\frac13 e^{-3|u-v|/2}\), as claimed.

**Verification boundary.** The full probabilistic argument is on
paper. Core.lean checks the algebra of (9), localization gaps,
switch counts, monotone interpolation and finite conditional
second-moment bounds. The rational replay checks literal greedy
histories, independent matching and cut algorithms, covariance
from interval masses, and the band variance in finite examples.
These do not replace the limiting proof.
