# Splitting both CRT residue coordinates for bases of the first squares

**Research-stage note.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31. This is a constructive **upper bound** for the extremal function underlying Green's Problem 61. The official problem asks for a lower bound; this note neither proves nor disproves that lower bound, and was not submitted as an official proof.

For $n\ge1$, let $m(n)$ be the smallest size of a set $A\subseteq\mathbb Z_{\ge0}$ with $1^2,\ldots,n^2\in A+A$. Set $m(0)=0$. For each positive modulus $P$, let $R(P)$ count its square residue classes (zero included) and $\rho(P)=R(P)/P$. For odd squarefree $P$,
$$
R(P)=\prod_{p\mid P}\frac{p+1}{2},\qquad
\rho(P)=\prod_{p\mid P}\frac{p+1}{2p}.
$$
For $P=1$ both values are $1$, as there is one residue modulo $1$.

**Result.** Let $P(n)$ be the largest initial odd primorial at most $n^2/(\log n)^4$ for all sufficiently large $n$. Then
$$
m(n)\le (2+o(1))\,n\sqrt{\rho(P(n))}
       = n\exp\!\left(-(\log 2+o(1))\frac{\log n}{\log\log n}\right).    \tag{1}
$$
Here “$2+o(1)$” is a constructive upper constant for the specified density factor, not a sharp lower or equality claim for $m(n)$. The coefficient $\log2$ in the exponent is twice the coefficient obtained by optimizing the specific Erdős–Newman one-ended expression even over **all positive moduli**, as detailed below. This comparison is not a claim about a global lower bound or priority across all possible constructions.

## 1. Exact finite split-CRT construction

Take arbitrary positive coprime $P_1,P_2$, with $P=P_1P_2\le n^2$. They are allowed to be $1$. Write $R_i=R(P_i)$, $U=\lfloor n^2/P\rfloor$, and $n_0=\lfloor\sqrt{P-1}\rfloor<n$. Let $Q_i\subseteq\mathbb Z_{P_i}$ be the set of all square residues, including zero. Its size is $R_i$ by definition. Residue counts are multiplicative on coprime factors by the Chinese remainder bijection. The squarefree formula follows because an odd prime gives one zero residue and $(p-1)/2$ nonzero residues. Section 3 below also gives the counts for prime powers.

For $q_1\in Q_1$, let $r_1(q_1)$ be the unique representative in $[0,P)$ with residue $q_1$ modulo $P_1$ and residue $0$ modulo $P_2$. Define $r_2(q_2)$ by reversing the roles. These two residue sets, each embedded in $[0,P)$, have sizes $R_1,R_2$. Only after this split do we encode the quotient.

For every integer $t\ge1$ define
$$
A_1=\{r_1(q_1)+P t i: q_1\in Q_1,\ 0\le i\le\lfloor U/t\rfloor\},\qquad
A_2=\{r_2(q_2)+P j: q_2\in Q_2,\ 0\le j<t\}.
$$
Both are nonnegative. Each displayed parametrization is injective: reducing modulo $P$ recovers the residue, then equality of multiples recovers the integer index. Consequently $|A_1|=R_1(\lfloor U/t\rfloor+1)$ and $|A_2|=R_2t$. Their only possible intersection is $0$ (and $0$ is present): the low residue would have to vanish in both CRT coordinates; a multiple $P t i$ can coincide with $P j$ for $0\le j<t$ only at $i=j=0$. The cruder sum of sizes will suffice.

For a target $s=k^2$ with $1\le k\le n$ and $s\ge P$, choose the two square residues of $s$ and form $r=r_1+r_2$. The integer $s-r$ is divisible by $P$. Since $r\le2P-2$ and $s\ge P$, it is strictly larger than $-P$. A multiple of $P$ strictly larger than $-P$ is nonnegative. Thus $w=(s-r)/P$ is an integer with $0\le w\le U$: the latter follows from $r\ge0$ and $s\le n^2$. In particular this works at the very first eligible square, including when $s=P$, and does not overflow the quotient budget for the largest $s=n^2$. Equivalently, if the raw CRT sum crosses $P$, subtract its one-unit carry from $\lfloor s/P\rfloor$; that digit is already at least $1$ on this range. No subtraction of a set element is used in the final representation.

Write $w=ti+j$, $0\le j<t$. Then $0\le i\le\lfloor U/t\rfloor$ and $s=(r_1+Pti)+(r_2+Pj)\in A_1+A_2$. All remaining squares are exactly the prefix $k\le n_0$, to be covered by any basis for that shorter prefix or, nonrecursively, by storing those squares and using $0$. Optional trimming of elements above $n^2$ cannot remove a nonnegative representation of any requested square. We have proved the finite inequality
$$
m(n)\le R_1(\lfloor U/t\rfloor+1)+R_2t+m(n_0).                         \tag{2}
$$
The proof applies whenever the targets in the upper range reduced modulo $P$ belong to a Cartesian product of designated residues (not necessarily square residues), with any separately controlled lower prefix. The key difference from the one-ended construction is that the **two low coordinates** as well as the quotient digits are spread across the two addends.

## 2. Uniform control of rounding and recursion

Choose 
$$t=\max\!\left(1,\left\lceil\sqrt{R_1U/R_2}\right\rceil\right).$$
Then $R_1U/t\le\sqrt{R_1R_2U}$ and $R_2t\le\sqrt{R_1R_2U}+R_2$. These bounds include rounding to the next integer; (2) also has $R_1$ from the high-digit index starting at zero. Because $U\le n^2/P$ and $R_1R_2=P\rho(P)$, we obtain
$$
m(n)\le 2n\sqrt{\rho(P)}+R_1+R_2+m(n_0).                            \tag{3}
$$
This bound alone would not help if one residue part were too large or the recursively handled prefix too long.

### Partition and primorial size

Apply the usual greedy multiplicative division to factors $w_p=(p+1)/2$: start both part sizes at $1$ and multiply the currently smaller by the next $w_p$. If the old ratio of larger to smaller is $a\ge1$, the new ratio is $\max(a/w_p,w_p/a)\le\max(a,w_p)$. Thus the final ratio is at most the largest factor, independently of the order in which the primes are processed, and
$$
R_1+R_2\le2\sqrt{P\rho(P)\max_{p\mid P}w_p}.                          \tag{4}
$$
(The empty set of factors is harmless.) The groups of primes themselves give the two coprime moduli.

Set $X(n)=n^2/(\log n)^4$ and take $P=P(n)$ as in (1). The prime number theorem in the form $\vartheta(y)=\sum_{p\le y}\log p\sim y$ shows that both the largest included and the next odd prime lie between constant multiples of $\log n$: the odd primorial cutoffs at $\log n$ and $3\log n$ bracket $X(n)$ for all sufficiently large $n$. Since the next prime would take the product above $X(n)$,
$$
P(n)=X(n)\exp(O(\log\log n)),\quad
P(n)\le X(n),\quad
P(n)\ge c\, n^2/(\log n)^5                                             \tag{5}
$$
for some constant $c>0$. The exponent form here allows a negative $O(\log\log n)$ in the lower direction. In fact the largest included prime $y(n)$ satisfies $y(n)\sim2\log n$, because $\log P(n)=\vartheta(y(n))-\log2\sim2\log n$. By (4) and the upper half of (5),
$$ R_1+R_2=O(n\sqrt{\rho(P(n))}/(\log n)^{3/2}). $$

### The prefix is uniformly negligible

Let $h(n)=n\sqrt{\rho(P(n))}$ and let $n_0=\lfloor\sqrt{P(n)-1}\rfloor$. This child tends to infinity with $n$, satisfies $n_0\sim\sqrt{P(n)}$, and
$$ n_0\le n/(\log n)^2,\qquad \log n_0=\log n-O(\log\log n). $$
For large $n$, $X(n)$ is increasing, so the earlier primorial $P(n_0)$ divides $P(n)$. The lower half of (5) applied to the child gives
$$
P(n)/P(n_0)=O((\log n)^5).
$$
Each prime dropped from $P(n)$ is larger than its child's largest included prime, which is $\sim2\log n_0\sim2\log n$. Thus only $O(1)$ primes are dropped: the logarithm of their product is $O(\log\log n)$ but each contributes at least a constant times $\log\log n$. Dropping one prime multiplies $\rho$ by $2p/(p+1)<2$. Hence
$$
\log \rho(P(n_0))-\log\rho(P(n))=O(1),\qquad
 h(n_0)/h(n)=O((\log n)^{-2}).                                        \tag{6}
$$

To avoid assuming the bound we are proving at the child, define an actual recursive basis: use the arbitrary prefix $\{0,1^2,\ldots,n^2\}$ at finitely many small $n$ (define $P(n)=1$ there), and otherwise (2) with the constructed basis for the shorter prefix. Let $B(n)$ denote its size. Equations (3)–(4) give $B(n)\le(2+\epsilon_n)h(n)+B(n_0)$ with $\epsilon_n\to0$. Choose a fixed cutoff so above it $\epsilon_n\le1$ and $h(n_0)/h(n)\le1/2$. Choose a fixed $C\ge6$ covering the finitely many smaller ratios $B(n)/h(n)$, and use strong induction:
$$ B(n)\le3h(n)+C h(n_0)\le (3+C/2) h(n)\le C h(n). $$
Returning to the exact one-step estimate and (6) then gives $B(n)\le(2+o(1))h(n)$, with **no assumption of an a priori asymptotic bound for the child**. This proves the first inequality in (1).

Finally, $\omega(P(n))=\pi(y(n))-1=(2+o(1))\log n/\log\log n$. Also $\sum_{p\mid P(n)}\log(1+1/p)\le\sum_{2\le j\le y(n)}1/j=O(\log y(n))=o(\log n/\log\log n)$. Hence
$$
\log\rho(P(n))=-(2\log2+o(1))\frac{\log n}{\log\log n},
$$
which proves the displayed asymptotic. Using a base-2 bit count instead of $\log n$ in the finite code cutoff only changes it by constant factors and has the same proof. The finite prime-number-theorem analysis is paper mathematics.

## 3. Exact comparison with the published one-ended expression

[Erdős–Newman 1977, “The set of the squares”, pp. 423–424](https://www.renyi.hu/~p_erdos/1977-05.pdf#page=4) supplies one addend from the **entire** set of square residues modulo an odd squarefree $P$ and the other from all multiples of $P$ up to $n^2$. The two sets have only $0$ in common, giving the explicit cardinal expression $F_n(P)=R(P)+\lfloor n^2/P\rfloor$. They deduced $m(n)\ll_C n/(\log n)^C$ for each fixed $C$. We use their congruence observation, not their bound as a black box; the improvement below concerns this published one-ended expression, not a purported lower bound on all bases.

Write $L(n)=\log n/\log\log n$. The same expression defines the analogous one-ended method for every positive modulus. Its optimal leading exponent even over **all positive moduli** is exactly $\log2/2$, in the following sense:
$$ \inf_P F_n(P)=n\exp\big(-((\log2)/2+o(1))L(n)\big).                 \tag{7} $$
For the upper estimate, choose the largest odd primorial $P\le n\exp(((\log2)/2)L(n))$. The next prime is $O(\log n)$, so $\log P=\log n+((\log2)/2)L(n)+o(L(n))$, and the prime number theorem gives $\log \rho(P)=-(\log2+o(1))L(n)$. Both terms of $F_n(P)$ have the desired size.

We first bound the density for arbitrary prime powers. For odd $p$, the kernel of squaring on the units modulo $p^a$ has size $2$: from $(x-1)(x+1)\equiv0$ and $p\nmid2$, only $x\equiv1$ or $-1$ modulo $p^a$ can occur. For $p=2$ the kernel has exactly four elements for $a\ge3$. Indeed one of $x-1,x+1$ is divisible by exactly one factor of $2$, so the other is divisible by $2^{a-1}$, giving the four residues $1,-1,1+2^{a-1},-1+2^{a-1}$; all four square to $1$ and are distinct. For $a=1,2$ there are at most four kernel elements and the unit square image has size $1$. Thus the fraction of all residues contributed just by unit squares is at least $(1-1/p)/2$ for odd $p$ and at least $(1-1/2)/4$ for $p=2$. Applying CRT and ordering the distinct prime factors $p_j\ge j+1$ gives
$$
\rho(P)\ \ge\ \tfrac12\,2^{-\omega(P)}\prod_{p\mid P}(1-1/p)
          \ \ge\ \frac{2^{-\omega(P)}}{2(\omega(P)+1)}.                \tag{8}
$$
The last step compares to $\prod_{j=1}^{\omega(P)}j/(j+1)$.

For the reverse bound on the **expression** in (7), any sequence with $F_n(P)>n$ is irrelevant to a better rate. Otherwise $R(P)\le n$ and $P> n^2/(n+1)$. The elementary bound $\omega(P)\le(1+o(1))\log P/\log\log P$ holds uniformly as $P\to\infty$, since $P$ with $j$ distinct prime factors is at least $j!$ and $\log(j!)\sim j\log j$. Thus (8) gives $R(P)=P^{1-o(1)}$ in the lower-bound sense, and $R(P)\le n$ implies $P=n^{1+o(1)}$. In particular $\rho(P)\ge\exp(-(\log2+o(1))L(n))$ and $\lfloor n^2/P\rfloor=(1-o(1))n^2/P$. The product of the two summands of $F_n(P)$ is therefore at least $(1-o(1))n^2\exp(-(\log2+o(1))L(n))$. Their sum is at least their geometric mean (even twice that by AM–GM). This proves (7) for arbitrary moduli. It does not rule out improvements by selecting only some of those residues, trimming unused representatives, changing the model, or using arbitrary bases.

## 4. Finite certificates and scope

Here are separately executed exact one-step constructions, using a literal small-square prefix with zero already present. Counts $|A|$ are for the merged finite sets, not only analytic upper estimates.

| $n$ | $(P_1,P_2)$ | $t$ | Sizes of the two parts | Prefix cutoff | Actual basis size | Minimum one-ended expression (odd squarefree $P$) |
|---:|---:|---:|---:|---:|---:|---:|
| 1000 | $(55,273)$ | 4 | 306, 224 | 122 | 649 | 669 |
| 10000 | $(273,935)$ | 12 | 1848, 1944 | 505 | 4295 | 4973 |
| 100000 | $(935,5187)$ | 24 | 13932, 13440 | 2202 | 29571 | 36880 |

The one-ended minima are checked exactly: start from the trivial incumbent $n+1$; enumerate increasing distinct odd primes and prune as soon as $R(P)$ alone is no smaller than the incumbent. A new prime only increases $R(P)$, and a first prime beyond $2(n+1)$ cannot improve the incumbent, so this finite enumeration cannot miss a smaller value. It is not a search claiming the true minimum $m(n)$.

For a finite comparison against **all positive moduli**, including even and repeated prime factors, the relevant number is
$$
R(p^a)=1+\sum_{0\le 2j<a} R^\times(p^{a-2j}),
$$
where the $1$ is the zero class. A nonzero square residue has valuation $2j<a$, and dividing by $p^{2j}$ gives a unit square residue modulo $p^{a-2j}$, a bijection within that valuation class. Here $R^\times(p^b)=(p-1)p^{b-1}/2$ for odd $p$, and $R^\times(2^b)=2^{\max(0,b-3)}$, by the kernel calculation above. Multiplying these local counts via CRT gives $R(P)$ exactly. The count $R(p^a)$ is nondecreasing in $a$ by surjective reduction of square residues.

For any prime power, $R(p^a)\ge\sqrt{p^a}$. For odd $p$ with $a=1$ this is AM–GM on $(p+1)/2$; for $a\ge2$ its unit count already suffices. For $p=2$, the formula directly gives counts $2,2,3,4,7$ for $a=1,\ldots,5$, and the unit term $2^{a-3}$ suffices for $a\ge6$. Hence a modulus whose cost could improve the $n+1$ incumbent must satisfy $P\le(n+1)^2$. The exact programs enumerate sorted distinct primes and all positive exponents, pruning a branch when its $R$ reaches the incumbent; a prime larger than $2(n+1)$ cannot occur by its mod-$p$ residue count, and the exponent loops terminate since the counts eventually grow. Thus the finite comparison is exact for the expression $F_n(P)$ over all positive moduli, not merely within a selected primorial search. The values $2870$ at $n=10000$ and $20978$ at $n=100000$, from moduli $65520$ and $942480$, are smaller than their odd-squarefree counterparts in the table. In particular the first table does **not** compare to the all-moduli optimum.

One explicit improvement against even that wider finite model: for $n=100000$ take $P_1=1001=7\cdot11\cdot13$, $P_2=12240=2^4\cdot3^2\cdot5\cdot17$, and $t=19$. Then $P=12252240$, $(R_1,R_2)=(168,432)$, $U=816$, and $n_0=3500$. The two parts have $7224$ and $8208$ elements before taking their union with the prefix, yielding a computed exact basis of **18925** versus the exact $20978$ minimum of the all-moduli one-ended expression. Both code paths verify all $100000$ squares of this actual basis; neither claims it is an optimal square basis.

Python constructs CRT representatives by enumerating suitable multiples, verifies all square witnesses and independently searches direct sumset membership for the two smaller sizes. JavaScript derives CRT coefficients with modular inverses, verifies each carry and both addends, independently checks the squarefree one-ended minimum at $n=10000$ and the all-moduli minima at $n=10000,100000$ by breadth levels, and evaluates finite integer bounds from the recursive size formula at larger inputs. Local Lean 4.33.1 checks five carry/division/balancing statements; it is not a formal verification of the prime estimates, exact combinatorial CRT construction, recursion, or open official lower bound.

[Green's Problem 61 source](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=30) refers to the 1977 upper bound and to [Alon–Bukh–Sudakov, *Discrete Kakeya-type problems and small bases*, §1 and Theorem 1.6](https://www.ias.edu/sites/default/files/math/csdm/07-08/nalon_discrete_kakeya_type_problems_and_small_bases.pdf), which restates the upper bound and discusses lower bounds for general powers. The known square lower bound of Erdős–Newman is $n^{2/3-o(1)}$, and is not improved here. We found no same split with distributed quotient in the cited sources or the targeted searches, but do not assert universal priority. In particular (1) is still $n^{1-o(1)}$ and is compatible with the conjectured $n^{1-o(1)}$ lower bound. [Official preflight](Preflight.md) records the original and exact split lower leaves checked separately.
