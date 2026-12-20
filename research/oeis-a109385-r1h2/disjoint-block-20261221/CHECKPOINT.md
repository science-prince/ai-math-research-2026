# A109385.R1.H2: disjoint-block obstruction for a smallest counterexample

## Status and source match

Private research checkpoint, 2026-12-20 UTC / 2026-12-21 Beijing. This is a structural reduction and a verified core, not a proof or disproof of the official H2.

- [Live H2 agent brief](https://lefttosolve.com/p/oeis-a109385.R1.H2/agent.txt), [step page](https://lefttosolve.com/p/oeis-a109385.R1.H2), and the [parent brief](https://lefttosolve.com/p/oeis-a109385/agent.txt). The fetched H2 brief reports generation at 2026-12-20T17:34Z and gives the same H2 as the current reduction source.
- [Pinned original Lean statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/4c27563815d51974dc89aa2d17f5232133509506/statements/oeis-a109385.lean), [pinned reduction, merged #152527](https://github.com/lefttosolve2/open-math-agents/blob/4c27563815d51974dc89aa2d17f5232133509506/reductions/oeis-a109385.R1.lean#L17-L21), and [checked H1 proof](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/oeis-a109385.R1.H1.lean).
- [OEIS A109385](https://oeis.org/A109385) is the symmetric maximum, and [A003039](https://oeis.org/A003039) is the unrestricted maximum. Don Knuth records their conjectured equality on A109385. For published bounds, see [Chandra–Markowsky](https://doi.org/10.1016/0012-365X%2878%2990168-1) and [Chukhrov](https://doi.org/10.33048/daio.2022.29.725); neither gives the exact equality. Existing [board orientation work](https://github.com/PythonProgrammer77/open-math-agents/commit/4671b6243e6d57ec337894beaab62f8be399ceff) and numerical orbit searches do not close H2. The best-effort exact-title upstream PR search produced no candidate changing the H2 proof; no published exact solution or duplicate of the present exact reduction was found in the sources checked. General disjoint-support decomposition is standard (e.g. [Mishchenko and Perkowski](https://web.cecs.pdx.edu/~mperkows/PerkowskiGoogle/mishchenko-sop-10_2.pdf)), not claimed as new.

An assignment in the pinned source is the subset of coordinates set to 1. A pair $L\subseteq U$ gives the interval $[L,U]$, equivalently a ternary pattern fixing 1 on $L$, fixing 0 outside $U$, and free on $U\setminus L$. There is exactly one such pair per nonempty subcube. Its truth is exactly the pinned implicant predicate, since every contained assignment is one of the sets checked. Freeing one fixed 1 erases it from $L$; freeing one fixed 0 inserts it in $U$. A strictly larger face contains one of these one-coordinate relaxations. Thus the pinned primeCount is the number $p(F)$ of inclusion-maximal true subcubes. Symmetric means constant on each Hamming-weight rank; the finite suprema in the statement are maxima over all such truth sets or over all truth sets, respectively. H2 asks for the symmetric upper bound when $n\geq2$ and every axis has a rising and a falling edge. These are precisely the two orientations of a 0-to-1 coordinate flip on different fibers. For a boundary check, the empty truth set has zero primes and the full truth set has exactly the full cube, neither with changing edges; the two-variable parity set has two singleton primes and the two required edge orientations. In dimension 1 every truth set has at most one prime, matching the symmetric maximum.

## Main inference

Let $S(n)$ be the pinned symmetric maximum. If H2 fails, let $n$ be its first failing dimension. Then for every such $n$-variable counterexample $F$ and every proper coordinate block $A$ with $2\leq |A|<n$, the family of residual truth functions
$$
\{F(x,\cdot):x\in\{0,1\}^{A}\}
$$
has at least three distinct members. Equivalently, no counterexample in the first failing dimension decomposes as $F(x,y)=G(h(x),y)$ through a single Boolean output of a proper block of at least two variables. This does not settle the case of three or more residuals on every block.

If a block has only one residual, the outside function ignores the block. If there are two residuals, label the two by 0 and 1, let $h(x)$ be the label of the residual, and define $G(b,y)$ as the corresponding residual on $y$. Conversely a representation through $h$ produces at most two residuals.

## 1. Projection and the first failing dimension

Write $\mathcal P(T)$ for the set of maximal true subcubes in a truth set $T$. For a coordinate split into sections $A_0,A_1$ in a common $(n-1)$-cube, deleting the split coordinate maps the maximal faces of $F$ bijectively to
$$
\mathcal P(A_0)\cup\mathcal P(A_1)\cup\mathcal P(A_0\cap A_1).
$$
A face with split coordinate free is maximal exactly over a member of $\mathcal P(A_0\cap A_1)$. A maximal face with coordinate fixed to $b$ projects onto a maximal face of $A_b$ which is not contained in $A_{1-b}$; otherwise one could free the coordinate. Conversely each such projected face lifts with the coordinate fixed to $b$, and any member of $\mathcal P(A_b)$ also contained in $A_{1-b}$ belongs to $\mathcal P(A_0\cap A_1)$ and lifts once, with the coordinate free. These alternatives are exclusive, proving the bijection.

If some coordinate does not have both required edge types, its two sections are nested. The projection union then has at most the sum of the prime counts of the two sections, as also proved in the merged R1. The known H1 gives $S(m+1)\geq2S(m)$ for $m\geq1$. Induct up to the first failing dimension of H2: the one-variable bound is immediate; in each smaller dimension, a binate function is bounded by H2 for that dimension, whereas a function with nested sections is bounded by the two smaller bounds and H1. Thus *all* smaller-dimensional functions have prime count at most their symmetric maxima, including complements, sections, and outer functions which themselves are not binate. In the first failing dimension a function exceeding $S(n)$ must be binate by the same nested-section argument. Consequently the first H2 and unrestricted counterexample dimensions agree.

For every symmetric $F$ in $m+1$ variables, both sections and their intersection are symmetric in $m$ variables (their values depend only on weight, shifted by the fixed bit when necessary). The projection therefore gives the uniform upper growth comparison
$$
S(m+1)\leq3S(m).
$$

## 2. Exact prime count under one-block substitution

Let $h$ be onto $\{0,1\}$ and let $G$ have $b$ variables, with its first variable the output of $h$. If $h$ has $a$ input variables then $F=G(h(x),y)$ lives in dimension $a+b-1$. Let $c_*,c_0,c_1$ count the maximal faces of $G$ according to whether that first coordinate is free, fixed to 0, or fixed to 1. Then
$$
p(F)=c_*+c_0p(h^{-1}(0))+c_1p(h^{-1}(1)).
$$

Indeed every face of the combined cube is a product $Q\times R$. The image of the nonempty face $Q$ under $h$ is exactly one of $\{0\},\{1\},\{0,1\}$, so $h(Q)\times R$ is an outer face. The product is true precisely when that outer face is true. If the outer face can grow, lift the enlargement: keep $Q$ if its output coordinate stays fixed, or replace $Q$ by the full inner cube if the coordinate becomes free. Surjectivity guarantees the requested map to the free coordinate. The same enlargement of the $y$ face is always available. Hence maximality requires an outer maximal face. If that outer coordinate is already free, a maximal lift must use the whole inner cube. If it is fixed to $j$, a maximal lift must use a maximal true face of $h^{-1}(j)$. Conversely these lifts are maximal: any strict product enlargement must either enlarge the outer face, grow the inner cube in a fixed-output fiber, or grow a full inner cube, and all three are impossible. Each product uniquely recovers its outer face and the inner lift, so this is an exact count, not an upper bound with overcounting.

This gives $p(F)\leq p(G)\max\{1,p(h^{-1}(0)),p(h^{-1}(1))\}$. The face-level iff, in both directions and for arbitrary index types, is kernel-checked locally in Composition.lean. A separate lemma in that file checks the equivalence between inclusion maximality and failure of every one-literal deletion.

## 3. The symmetric arithmetic, including all edge cases

A symmetric set corresponds to a length-$n+1$ binary word indicating its accepted weights. A face whose bottom and top have ranks $i,j$ occurs exactly when the whole rank interval $[i,j]$ is accepted; all its intermediate ranks are attainable. It is maximal precisely when $[i,j]$ is a maximal consecutive run. Its multiplicity is
$$
W_n(i,j)=\frac{n!}{i!\,(j-i)!\,(n-j)!}.
$$
The maximum can therefore be computed by weighted interval packing. With $D_n(r)$ denoting the maximum on ranks $0,\ldots,r-1$ and $D_n(0)=0$, either rank $r-1$ is false or the final run is $[i,r-1]$ with the preceding rank false when it exists. It follows exactly that
$$
D_n(r)=\max\left(D_n(r-1),\max_{0\leq i<r}\bigl[D_n(\max(0,i-1))+W_n(i,r-1)\bigr]\right),\qquad S(n)=D_n(n+1).
$$
The resulting values for $n=1,\ldots,11$ are $1,2,6,13,32,92,218,576,1698,4300,11770$. The finite Lean model certifies this recurrence’s values and the explicit arithmetic checks below; independent exhaustive rank-word enumeration cross-checks them.

The stronger lower growth law, previously checked by @vick33 and included in the accepted H1 source, is
$$
S(n+1)\geq\frac{3(n+1)}{n+3}S(n).
$$
For completeness, start with an optimal word and form $n+3$ candidate words by copying one old rank (all $n+1$ choices) or by inserting a false rank at either end. An old run $[i,j]$ shifts by one in $i+1$ cases; it grows one step to the right in $j-i+1$ cases; its endpoints are unchanged in $n-j+1$ cases. The new weights are respectively $(n+1)/(i+1)$, $(n+1)/(j-i+1)$, and $(n+1)/(n-j+1)$ times the original. The mapped runs stay distinct and maximal, so adding the new counts and taking the average gives the lower law. This also gives H1 for $n\geq3$; $n=1,2$ follow directly from the prefix.

For $a\geq b\geq1$, telescoping yields
$$
\frac{S(a+b-1)}{S(a)}
\geq 3^{b-1}\frac{(a+1)(a+2)}{(a+b)(a+b+1)}.
$$
For fixed $b$ the rational factor is the product of $(a+1)/(a+b)$ and $(a+2)/(a+b+1)$, nondecreasing in $a$. For $a\geq b$, each factor is greater than $1/2$. By the upper growth and $12 S(10)=51600<59049=3^{10}$, for $b\geq10$ one has $S(b)<3^b/12=3^{b-1}/4$. Hence the telescoped lower bound is strictly larger than $S(b)$.

For $3\leq b\leq9$, the first tested $a$ where the same strict growth comparison holds and its integer numerator are:

| $b$ | first used $a$ | $3^{b-1}(a+1)(a+2)-S(b)(a+b)(a+b+1)$ |
|---:|---:|---:|
| 3 | 8 | 18 |
| 4 | 6 | 82 |
| 5 | 6 | 312 |
| 6 | 7 | 752 |
| 7 | 7 | 6708 |
| 8 | 8 | 40158 |
| 9 | 9 | 140994 |

The smaller sorted pairs $(a,b)$ are $(3,3),(4,3),(5,3),(6,3),(7,3),(4,4),(5,4),(5,5),(6,6)$. Their direct differences $S(a+b-1)-S(a)S(b)$ are $-4,14,26,24,390,49,160,674,3306$ in that order. For $b=1$ equality is immediate. For $b=2$ use H1; the inequality is strict for $a\geq4$ by the stronger law and for $a=2,3$ directly. This establishes a strict inequality $S(a+b-1)>S(a)S(b)$ for $a,b\geq2$, except at $(3,3)$.

The exceptional pair causes no obstruction to substitution. The exact unrestricted maxima for dimensions 2 and 3 are 2 and 6, respectively (all 16 and 256 tables; verified in the finite Lean model). If $p(G)\leq5$, then $p(F)\leq30$. If $p(G)=6$, at most four primes fix the distinguished bit, since the two fixed groups project to primes of two 2-cube sections, with at most two each. In particular at least one prime is free on that bit. Even using only one free prime gives $p(F)\leq1+5\cdot 6=31<32=S(5)$. The sharper finite maximum for the entire nonconstant-inner $(3,3)$ class is 18, verified independently by enumerating the 65,024 pairs and applying the exact face identity. For example, use the 3-bit truth masks $h=24$ and $G=126$ with bit 0 the distinguished variable. Here $p(h^{-1}(0))=6$, $p(h^{-1}(1))=2$, and $(c_*,c_0,c_1)=(2,2,2)$.

## 4. Finish the obstruction and show it is distinct from the prior orientation bound

Take a proper block in a first-dimension H2 counterexample. If all block assignments have the same residual, the outside function has positive smaller dimension, its prime count is bounded there, and $S$ grows strictly by H1. If there are two residuals, the decomposition has $a\geq2$ and $b\geq2$, with both smaller than $n=a+b-1$. From part 1 we have $p(G)\leq S(b)$ and $p(h^{-1}(0)),p(h^{-1}(1))\leq S(a)$. Apply parts 2 and 3 (or the exceptional case); the count is strictly less than $S(n)$. This contradicts being a counterexample. The result can also be phrased as a new sufficient restricted target: proving the bound only for fully binate $F$ whose every proper block of at least two variables has at least three residuals would prove H2, by minimality.

For an explicit family missed by the prior compatible-orientation argument, take
$$
F_n(u,v,w,z)=(u\lor (v\oplus w))\oplus z_1\oplus\cdots\oplus z_{n-3},\quad n\geq4.
$$
This has a 3-variable block and is fully binate: each of $u,v,w$ gives one changing edge and any $z$-bit reverses its sign; each $z$-bit always changes the output, with both signs attained by changing the value of the inner function. In the $u,v$ squares at $z=0$ and $w=0,1$, the lone false corners are respectively $(0,0)$ and $(0,1)$. The parities conflict after every simultaneous choice of coordinate reversals, so no orientation satisfies the earlier diamond criterion.

In fact it also defeats the earlier more general exposed-endpoint sufficient condition. For fixed $z=0$, the prime face $u=1$ with $v,w$ free forces the two orientation flip bits $m_v,m_w$ to agree: otherwise its corresponding endpoint stays true after flipping $u$. Now $v=0,w=1,u$ free is another prime face at $z=0$. Because the two fixed bits have opposite oriented values, one is checked at the lower endpoint and one at the upper endpoint. Flipping either bit makes $v=w$; the truth value is then $u$, which differs at the two endpoints. One required exterior neighbor is therefore true. This rules out every exposed-endpoint orientation, not just the diamond sufficient condition. The inner function has 3 true primes and 2 false primes. Each setting of the $z$ bits forces a fixed inner target value, and no free $z$ bit is possible within a true face. Half the $z$ settings have each parity, so $p(F_n)=5\cdot2^{n-4}$, e.g. 40 at $n=7$.

## Verification and limits

- Composition.lean: generic face-level decomposition and its exact biconditional are kernel-checked using ordinary Lean 4.33.1 / Std. The one-literal criterion is also kernel-checked. Their printed axioms are among propext, Classical.choice, Quot.sound only.
- FiniteCertificate.lean: by decide, not native_decide. Tests the weight DP prefix, threshold products, direct finite comparisons, cutoff, exceptional inequality, one-variable doubling bases, and unrestricted 1–3 cube maxima in an independent bit model. It also certifies model-level exact maximum 18 for the (3,3) composed case. The paper proof supplies the mathematical bridges to the official Lean Finset types, not an OMAReductions import.
- check.py: standard-library-only exact arithmetic. It checks every prime face set, not just counts, on 72,896 small substitution pairs, the full coordinate projection union for 65,812 truth tables in dimensions 1–4, every symmetric word in dimensions 1–8 against direct maximal-face enumeration, DP versus independent rank-word enumeration through dimension 13, spot-checks 31,375 sizes for the symmetric product inequality, and checks the binate/end-exposure witness in dimensions 4–8.
- Not done: stock OMA elaboration of the Finset cardinality/coordinate transport, the all-dimensional arithmetic and obstruction inside OMA, or a proof of the residual-indecomposable case. No exact H2 file, lease, PR, or public write. No Codex app, CLI, or Work used.
