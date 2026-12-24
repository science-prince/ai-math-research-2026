# MSE 158293: a count-only entropy transfer and strictness in the 2-adic model

**A new adjacent result, not a solution of the integer seed 2.** The
earlier [Wider stage in personal PR #302](https://github.com/science-prince/ai-math-research-2026/pull/302)
already gives the 2-adic correction coding, Haar parity-word law,
word-projected entropy sufficient condition, its sharp rate function,
separation from H2 by omitting a branch, and the dimension spectrum
of all seeds with a prescribed limiting odd frequency. Those conclusions
are credited and not counted here. We keep only a new projection to
the **number of odd terms** in a moving block, its exact rate and
finite transfer, a single-observable mean-square characterization,
individual fibre dimensions, and sharper strictness constructions.

## 1. The reference distribution on counts

Write Z(x) = x mod 2, taking values 0, 1, and let f be the four-branch
map in the original question. Use it also on the 2-adic integers
via the same inverse branches. E means Z=0, O means Z=1.
There is no adjacent EE. Under a Haar starting seed, the first
parity is fair, E goes to O with certainty, and O goes to E or O with
equal probabilities. Hence a specified admissible length-L word
with k odd entries and last parity b in {0,1} has probability
2^(-(k+1-b)). This is the prior parity-word formula.

Let T_L count odd entries, and let κ_L be its Haar law. Write
e = L-k. The e isolated even entries occupy e distinct gaps around
the k odd entries, out of k+1 gaps, including both ends. The count is
binom(k+1,e), while binom(k,e) of the words end in O (the last gap
is empty). Thus, with binomials zero outside their natural range,
the exact **count law** is
$$
 κ_L(k)=2^{-(k+1)}\left[\binom{k+1}{L-k}+\binom{k}{L-k}\right].
$$
This includes L=1, k=0 and the all-odd word. The gap encoding,
weight and final-gap identifications and binomial count are proved
in Lean for finite lists; the reference Markov law is prior work.

Use natural logarithms. For t in [0,1], let
h(t) = -t log t -(1-t) log(1-t), with 0 log 0 = 0. Put
$$
 I(s)=s\left(\log 2-h((1-s)/s)\right),\qquad 1/2\le s\le1.
$$
It is continuous, convex (the negative entropy perspective), and
zero precisely at 2/3. With s=(k+1)/(L+1), m=k+1, q=e/m, the
binomial coefficient is between exp(m h(q))/(m+1) and exp(m h(q)).
For the lower bound the binomial probability at e with parameter
q is a mode, as the consecutive probability ratios show, hence is
at least 1/(m+1); the boundary modes have mass 1. The upper bound
uses that this probability is at most 1. Since binom(k,e) is at most
binom(k+1,e), we obtain
$$
 (L+1)I(s)-\log 2\le-\log κ_L(k)
 \le(L+1)I(s)+\log(L+2).
$$
For **any** supported law P of k, write D(P||κ_L) for relative
entropy. The entropy of P lies in [0, log(L+1)]. Therefore
$$
 (L+1)\mathbb E_P I(s)-\log(2(L+1))
 \le D(P||κ_L)
 \le (L+1)\mathbb E_P I(s)+\log(L+2). \tag{1}
$$
This is uniform in P, without a concentration hypothesis. It is
exact to order O(log L) even for distributions mixing a few widely
separated count values. In particular, the point mass at any k with
k/L tending to θ has entropy cost per position tending to I(θ);
this gives direct sharpness in the collapsed reference law.

For later use, Bernoulli entropy has the elementary bounds
$$
 2(q-1/2)^2 \le \log2-h(q) \le 4(\log2)(q-1/2)^2.
$$
For the first inequality integrate -h''(q)≥4 twice from q=1/2.
For the second, put x=2q-1. The expansion of log2-h(q) is
sum_{j≥1} x^{2j}/[(2j)(2j-1)], obtained by integrating
the series for arctanh x. Its nonnegative coefficients sum to log2
by continuity as |x| increases to 1, so it is at most x² log2.
The endpoints follow by continuity. Substitution in I gives
$$
 \tfrac92(s-2/3)^2\le I(s)\le18(\log2)(s-2/3)^2. \tag{2}
$$

## 2. A quantitative criterion for one fixed seed

For one orbit x_j=f^j(x), let p_K = K^{-1} sum_{j<K} Z(x_j).
Let P_{L,K} be the empirical **count** law over the K length-L
blocks starting at indices 0,...,K-1, and define
D_{L,K}=D(P_{L,K}||κ_L). The double limit always takes K to
infinity first. This definition uses only at most L+1 bins, not an
exponential-size dyadic residue table or a parity-word table.

Write α = E_P[k]/L. Then |p_K-α|≤(L-1)/(2K), since moving
the start by i replaces at most i terms in either direction; the
two replaced sums both lie in [0,i], so their difference is at
most i. With s=(k+1)/(L+1), the mean change also satisfies
α-2/3 = ((L+1)/L)(E s-2/3)-1/(3L). Using (1), (2), and
the fact that the square of an expectation is at most the expected
square proves the unconditional finite inequality
$$
 |p_K-2/3| \le \frac{L-1}{2K}+\frac{1}{3L}
 +\frac{L+1}{L}
  \sqrt{\frac{2[D_{L,K}+\log(2(L+1))]}{9(L+1)}}. \tag{3}
$$
In particular, the count-only condition
$$
 \liminf_{L\to\infty}\frac{1}{L+1}\limsup_{K\to\infty}D_{L,K}=0 \tag{C}
$$
suffices for p_K→2/3: fix successively arbitrarily large good L,
then send K to infinity in (3).

For comparison, denote by (W) the same condition using the empirical
full parity-word law and its Haar reference. Let the normalized
collision energy of raw residues modulo Q=2^(L+1) be
E_{L,K}=Q sum_r v_r^2, where v_r is empirical residue frequency.
Log-sum along the projections and Jensen's inequality give
$$
 D_{L,K} \le D(\text{word law}||\text{Haar word law})
 \le D(v||U_Q)=\sum_{v_r>0}v_r\log(Qv_r) \le \log E_{L,K}.
$$
The projection is well defined because the parity prefix of length
L depends only on the residue modulo Q. Hence official H2 implies
(W), which implies (C), which implies the density. We **do not**
prove (C) at the specified integer seed 2. Sections 4 and 5
distinguish all three arrows for other 2-adic seeds.

## 3. The zero-frequency component is the only mean-square obstruction

Set s_j=Z(x_j)-2/3 and
$$
 B_{L,K}=K^{-1}\sum_{k<K}
  \left(L^{-1}\sum_{i<L}s_{k+i}\right)^2.
$$
Equations (1),(2) show that (C) is equivalent to
liminf_L limsup_K B_{L,K}=0: replacing (k+1)/(L+1) by k/L
changes the expected square by at most 2/(L+1). More explicitly,
write C_h(K)=K^{-1} sum_{k<K} s_k s_{k+h}. Expanding the
square and moving the start of the pair (i,j) back by min(i,j)
gives the single-observable test
$$
 \left|B_{L,K}
 -\frac{L C_0(K)+2\sum_{h=1}^{L-1}(L-h)C_h(K)}{L^2}\right|
 \le \frac{(L-1)(2L-1)}{9LK}. \tag{4}
$$
Indeed each product is in [-2/9,4/9], so the shift error is
at most (2/3)min(i,j)/K. The sum of min(i,j) over the L²
pairs is (L-1)L(2L-1)/6. Only the weighted average is asked
to vanish, not every lag.

Equivalently use a single residue imbalance observable
R(x)=1_{x=3 mod 4}-1_{x=1 mod 4}. The four branches give
R(x_j)=2s_{j+1}+s_j, so the sum over a block equals
3 times the sum of s plus 2(Z(x_{k+L})-Z(x_k)).
The endpoint contributes at most 2/L to the block average.
Consequently (C) is equivalent to the mean-square and triangular
tests for R itself. This endpoint identity for the fixed orbit is
related to the prior R1 discrepancy formula; the reduction to
this moving-block mean-square condition is the new use of it.

Here is an invariant-measure formulation without a hidden
uniformity assumption. The empirical measures on the binary
one-sided shift (obtained from the time-shifted parity word)
have a nonempty compact accumulation set E, whose members
are shift-invariant: the interval average changes by only
two endpoints on shifting. For fixed L, the squared block
average is a continuous cylinder function. Thus limsup_K B_{L,K}
is its maximum integral over E.

For any ν in E, let U be the shift isometry on L²(ν) and let
g be the centered parity at the first coordinate. The Cesàro
averages of U^j g converge in L² to the orthogonal projection
onto the invariant functions. To see this directly, split the
space into the invariant subspace and the closure of the range
of I-U. The orthogonal complement of the latter is ker(I-U*);
if U*x=x, the isometry gives ||Ux-x||²=0, so this is the fixed
space of U. The average on (I-U)h telescopes, and contraction
extends the convergence to the closure. The limiting projection
is equivalently the conditional expectation of g on the invariant
sigma algebra: indicator functions of invariant sets and their
linear combinations span that fixed space. In particular a zero
projection means that the ergodic component frequencies equal
2/3 almost everywhere, not just that their mixture has mean 2/3.

If (C) holds, each ν has zero such projection, since every block
average has the same projection. Conversely, suppose all members
of E have zero projection. Along lengths 2^m the squared norms
are nonincreasing by the isometry and Jensen, and converge to zero
for each ν. They converge uniformly over E: otherwise compactness
and continuity of each fixed-length cylinder integral would yield
a limit measure with a positive lower bound at every dyadic
length. For general long L, tile its average by fixed dyadic
blocks of length b, with at most b leftover terms. The norm is at
most the b-block norm plus b||g||∞/L. Thus (C) follows, indeed
with an ordinary L-limit for the mean squares. These are the
equivalent zero-frequency or invariant-component formulations.
No independence, mixing or equidistribution is assumed or
derived for x=2.

## 4. Exact fibres, and explicit separators in Z₂

For clarity recall the edge version of the existing coding.
At x=0,1,2,3 mod 4 the branch edges are respectively
E→O, O→E, E→O, O→O. The two E→O edges are distinct.
Each valid edge is affinely inverted as (2y-c)/3 on the
appropriate target parity, with c=2,1,0,1 respectively, and
3 is a unit in Z₂. Fixing m parity vertices and the m-1 edges
between them fixes one residue class modulo 2^m: each inverse
adds one bit of precision, and the last vertex fixes one bit.
Conversely all the corresponding nested classes are nonempty.
Thus every admissible infinite parity path, with any choices on
its parallel edges, occurs.

Fix **one prescribed admissible parity word**. Let e_m count even
positions among its first m-1 parities. Its fibre has exactly
2^e_m dyadic cylinders of depth m. Give the independent even
edge choices fair probability. Each of these cylinders then has
mass 2^(-e_m). This gives
$$
 \dim_H(\text{fibre of this word})=
 \liminf_m e_m/m=1-\limsup_m(k_m/m),
$$
where k_m is the odd count in the first m parities. For the
upper bound cover at a subsequence realizing the liminf; for
the lower bound the uniform cylinder mass is bounded above by
2^(-tm) at all sufficiently large m for any t below the liminf,
so the mass distribution principle applies. The lower and upper
dyadic box dimensions are also liminf and limsup of e_m/m,
directly from the count. This sharpens the prior dimension of
the **set of all words of a given frequency**, rather than
re-proving that spectrum.

For a simple separator between (C) and (W), the rational
2-adic orbit
$$
 -28/19\ \longmapsto\ -23/19\ \longmapsto\ -25/19\
 \longmapsto\ -28/19
$$
has residues 0,3,1 modulo 4 and periodic parity EOO. The
formulas are verified by (3x+c)/2, with odd denominator 19;
the three numerator equations and branch congruences are checked
in Lean. It satisfies (C): every long block count differs from
2L/3 by at most 1, so (1) bounds D_{L,K}/(L+1) by o(1)
uniformly. But its parity-word law has support at most three
and mean odd count (2/3)L+O(1) as K→∞, giving word entropy
defect rate (2/3)log2. Thus (W) fails.

For a separator between the density and (C), concatenate for
j=1,2,... the blocks O^(j+1)(EO)^j O, of lengths 3j+2.
This path is admissible. The accumulated proportion of odds at
whole-block boundaries tends to 2/3, and the next block is
o(total length), so the ordinary density is 2/3. For each
fixed L and K→∞, the fraction of prefix windows crossing
the displayed segments' boundaries goes to zero. The all-odd
segment contributes fraction 1/3, and the alternating segments
contribute total 2/3 with equal two phases. Thus after L→∞
the count law places masses 1/3 at relative count 1 and 2/3 at
1/2 in its two-step limit. By (1), the resulting entropy defect
rate is I(1)/3 + 2I(1/2)/3 = (2/3)log2, so (C) fails.
Any allowed lift of that path is a 2-adic seed; no assertion is
made that the seed is an ordinary integer.

## 5. All three separating strata have full Hausdorff dimension

The strictness is not confined to one exceptional itinerary. The
three sets below, all of which have Haar measure zero by the
prior almost-everywhere collision law, each have Hausdorff
dimension one. We use probabilities with parameters approaching
the fair parameters, and prove a positive mass lower bound at
each fixed parameter before taking this supremum.

**(W) holds, H2 fails.** Choose the stationary reference parity
chain (E,O masses 1/3,2/3). At each even vertex choose one of its
two parallel edges with fixed probability r not equal to 1/2,
0<r<1, independently. This finite irreducible aperiodic edge
process is stationary ergodic. Almost every point of this measure
has the stationary parity-word frequencies, so for fixed L the
word KL relative to the Haar word law is a constant independent
of L (it accounts only for the different initial parity law).
Thus (W) holds. For a residue prefix of depth m the reference
Haar edge paths each have probability 2^-m. The stationary biased
law has raw KL equal to the fixed initial-parity divergence plus
(m-1)(log 2-h(r))/3, since an expected one third of outgoing
choices are biased. Empirical raw frequencies converge at each
fixed m to this biased law. Jensen then gives limiting collision
energy at least exp((m-1)(log 2-h(r))/3), so H2 fails at m=L+1.
At a typical seed the negative log of its depth-m cylinder mass,
divided by m, tends to (2/3)log 2+h(r)/3, by the stationary
edge frequencies. Divide by log 2 for the lower Hausdorff dimension
of the full-measure typical subset (the mass distribution principle).
Taking r→1/2 gives dimension one for this stratum.

**(C) holds, (W) fails.** Use the order-two parity chain on
the pair states EO, OE, OO. OE goes to EO with certainty.
EO goes to OE with probability p and otherwise to OO; OO goes
to OE with probability 1-p and otherwise to OO. For 0<p<1
it is irreducible aperiodic, and the transition matrix is doubly
stochastic, so all three pair states have mass 1/3. Its typical
parity empirical limit is the single stationary ergodic law with
odd mean 2/3; the invariant-component criterion above proves (C).
For length-L parity words the entropy per position tends to
(2/3)h(p), by conditional entropy of the chain, and the cross
entropy per position against Haar tends to (2/3)log 2.
If p differs from 1/2, the word defect is positive, so (W) fails.
Give even edge choices independent fair labels. Negative log depth-m
cylinder probability per position at almost every seed is then
(2/3)h(p)+(1/3)log 2 by the ergodic transition and label counts.
The mass distribution principle gives dimension at least this
quantity divided by log 2. Let p→1/2 to reach dimension one.

**Density 2/3 holds, (C) fails.** Fix δ in (0,1/6), put
θ±=2/3±δ, and let ν± be the stationary parity chains of
odd mean θ± with transitions E→O certain and O→E of
probability q±=(1-θ±)/θ±. Both are irreducible aperiodic.
In cycle j take two independent sample words of length j,
one from each chain, and place deterministic O separators
between them and at the end. All samples across j are independent.
Make the free even choices fair and independent conditional on
each word; the separators require no free choices. This defines
a probability on seeds by the edge coding, with deterministic
boundaries, so the probability of a full block prefix can be
computed as a product of its constituent word and free-choice
probabilities (at a cutoff the terminal vertex's outgoing edge
may be omitted, a contribution of at most log 2).

For a fixed L cylinder statistic, count only windows wholly
inside a sampled word. Its expectation there is the stationary
expectation (after deleting O(L) starts per word); its random total
per cycle is bounded O(j). For the first J cycles the sum of the
squared ranges is O(J³) and total length is Θ(J²).
The elementary Hoeffding bound for sums of independent bounded
variables therefore gives an exp(-cJ) bound for each fixed positive
normalized deviation. Borel-Cantelli yields convergence almost
surely; countably many cylinder statistics and tolerances can
be imposed together. The at most O(LJ) discarded starts and any
unfinished last cycle of size O(J) do not change a limit.
Thus the empirical parity limit is exactly (ν_-+ν_+)/2 for
almost every sample. In particular the density is 2/3, but
the component means differ. By (1) and the stationary ergodic
law inside ν±, the count entropy defect rate is
(I(θ_-)+I(θ_+))/2 >0, with the limits K first and then L.

For the mass dimension, use the same independent bounded-sum
argument on the negative log probability of each full sampled
word including its free labels. Each summand in cycle j is
O(j), since for fixed δ all used initial probabilities and
nonzero transition probabilities are bounded below. Its expected
rate per letter tends to
h_±^* = θ± h(q±)+(1-θ±)log 2, by the stationary entropy
and the expected even-label cost. Finite cylinder probabilities
at full boundaries therefore have almost-sure negative log
rate (h_-^*+h_+^*)/2. Intermediate cylinder masses are monotone
between the adjacent boundary masses, and the adjacent boundary
lengths have ratio tending to one. This gives the same
dyadic local dimension for all large depths. The lower Hausdorff
dimension of the full-measure typical subset is at least
(h_-^*+h_+^*)/(2 log 2) by mass distribution. Let δ decrease to
zero. This obtains full dimension even though condition (C)
fails for every typical seed in each fixed-δ construction.

All of the dimension and entropy arguments use ordinary probability
on 2-adic seeds. In applying mass distribution to an almost-sure
lower local mass exponent d, restrict the measure to a positive-mass
set where the cylinder upper bound of exponent any t<d holds from
a common depth onward; this gives the exact lower-dimension argument
used in the three constructions. None says where the fixed natural
seed 2 lies.

## 6. Verification and official boundary

The standalone Lean file checks exact first-step/parity identities,
the full finite endpoint residual, the isolated-gap encoding bijection
and last-gap condition, binomial counting of gap strings and
finite weights, and the displayed rational 3-cycle branch equations.
The entropy inequalities, double-limit/stationary transfer, and
dimension results are paper proofs, not outputs of Lean's kernel.
The independent Python replay enumerates raw words and edge cylinders,
checks exact reduced rational atom probabilities, and tests fixed
triangular and endpoint integer identities as documented.

The stock parent and its posted H2 concern the orbit starting at
the integer 2. No proof or refutation of either is supplied; the
new sufficient condition and separating examples do not alter the
official problem. No upstream filing, receipt, or verdict.
