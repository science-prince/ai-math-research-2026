# An all-length repeated-digit obstruction for OEIS A029790

This is a necessary condition on qualifying integers, not an enumeration of the sequence or a proof of either registered open step.

## Statement

Put $D_i(x)=\lfloor x/10^i\rfloor\bmod10$, with index 0 the units place. Position $i$ is occupied if $10^i\le x$. A positive integer $n$ qualifies when none of its occupied digits occurs as an occupied digit of $n^2$ or $n^3$. This is the source predicate (see SOURCES.md).

Let $[j,k)$ be an occupied run of digit $d$ in $n$: for every $j\le i<k$, $D_i(n)=d$. A qualifying integer must satisfy

$$ k<\begin{cases}u_d,&j=0,\\e_dj+w_d,&j>0.\end{cases} $$

Here $k$ is an exclusive endpoint. The bound on actual run length at $j>0$ is $(e_d-1)j+w_d-1$.

| Digit | Power $e_d$ | Window width $w_d$ | Units limit $u_d$ | Power for units check |
|---:|---:|---:|---:|---:|
| 0 | 2 | 1 | 1 | 2 |
| 1 | 3 | 31 | 1 | 2 |
| 2 | 2 | 10 | 3 | 2 |
| 3 | 3 | 3 | 2 | 3 |
| 4 | 2 | 10 | 1 | 3 |
| 5 | 2 | 10 | 1 | 2 |
| 6 | 3 | 3 | 1 | 2 |
| 7 | 2 | 10 | 3 | 2 |
| 8 | 2 | 10 | 6 | 2 |
| 9 | 3 | 1 | 1 | 3 |

For an occupied low prefix of $L$ digits, let $m_d$ count its digits unequal to $d$. Then

$$ (e_d-1)(L+1)+w_d\le ((e_d-1)u_d+w_d)e_d^{m_d}. \tag{1} $$

This applies to the entire decimal expansion. In real-log language it gives $m_d\ge\max(0,\lceil\log_{e_d}(((e_d-1)(L+1)+w_d)/((e_d-1)u_d+w_d))\rceil)$. For example, $d=8$ gives $L+11\le16\cdot2^{m_8}$, and $d=3$ gives $2L+5\le7\cdot3^{m_3}$. Lean proves the exact integer inequality (1); the real-log restatement is a paper corollary.

## 1. Long runs constrain a signed carry

Fix $d,j$, let $e=e_d$, $w=w_d$, and $N=ej+w$. Suppose the run occupies positions $j$ through $N-1$. Put $T=10^j$, $M=T^e$, $B=10^w$, $G=9^e$, $r=n\bmod T$, and $A=9r-dT$. The geometric series for the repeated block gives

$$ 9n\equiv A\pmod {10^N},\qquad Gn^e\equiv A^e\pmod {MB}. \tag{2} $$

Write $n^e=H+MV$, where $0\le H<M$. By (2), $p=(GH-A^e)/M$ is an integer and

$$ GV+p\equiv0\pmod B. \tag{3} $$

Do not assume $p\ge0$: negative carries cause some of the longest delays in the certificate. For $e=2$ we have $d\le8$, so $-9T<A<9T$, $0\le A^2<81M$, and $-81<p<81$. For $e=3$ we have $-dT\le A<(9-d)T$, so monotonicity of the cube gives $-(9-d)^3<p<729+d^3$.

Set $s=-(-d)^e$ and let $b_d=81,9,9,243,9,9,243,9,9,729$, in digit order 0 through 9. We have $b_d\mid G$. For the square,

$$ A^2-d^2T^2=81r^2-18drT. $$

For the cube,

$$ A^3+d^3T^3=729r^3-243dr^2T+27d^2rT^2. $$

The displayed coefficients are divisible by the applicable $b_d$. Since $b_d\mid729$ and $M$ is a power of 10, the defining equation for $p$ now gives $p\equiv s\bmod b_d$. The Lean proof cancels $M$ using $10\cdot73=730\equiv1\pmod{729}$, without assuming an unproved lemma.

## 2. Locating an occupied digit of the power

Take $J=(10^{18}-1)/81$ for $e=2$, and $J=(10^{81}-1)/729$ for $e=3$. These are integers and $GJ+1$ is a multiple of $B$. Thus (3) gives $V\bmod B=(pJ)\bmod B$, always taking a nonnegative representative, even for negative $p$.

We check all signed $p$ satisfying the strict range and congruence from Section 1. The table gives the number of carries and a residue attaining the last required test in each carry set. Write the block with zeros on the left to exactly $w$ places. In each displayed witness the digit is in the $w$-th place from the right, and not earlier in that block.

| $d$ | Number of carries | Example $p$ | $w$-place block |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 137 | −278 | 1248285322359396433470507544582 |
| 2 | 18 | −13 | 2839506173 |
| 3 | 3 | 270 | 370 |
| 4 | 18 | −25 | 4691358025 |
| 5 | 18 | −16 | 5802469136 |
| 6 | 3 | 459 | 629 |
| 7 | 18 | −58 | 7283950618 |
| 8 | 18 | −19 | 8765432099 |
| 9 | 1 | 729 | 9 |

The witnesses are exact for the finite carry sets, not a claim that each is realized by a qualifying integer or even an integer having the proposed run. The bounded proposition in Lean checks the existential digit at every possible carry by kernel reduction. The Python replay instead reconstructs the inverse by one decimal place at a time, independent of the fixed $J$.

If $d$ appears at index $i<w$ in $V\bmod B$, then $D_{ej+i}(n^e)=d$ by division of integers. This is an occupied position: $ej+i<N$, the long run requires $n\ge10^{N-1}$, and $n^e\ge n$. Thus this is not an artificial leading zero of the power. The input really contains $d$ at position $j$, so the proposed run contradicts qualification.

For $j=0$ a tighter check uses the exact low block $R=d(10^{u_d}-1)/9$. The proposed run forces $n\equiv R\pmod{10^{u_d}}$. In digit order 0 through 9, the chosen powers of the literal repeated blocks have these low blocks:

~~~text
0, 1, 284, 37, 4, 5, 6, 729, 876544, 9
~~~

Each contains the corresponding digit. Modulo $10^{u_d}$ preserves those places in the power, and the occupied input block ensures the digit found is occupied in the power. Therefore no qualifying integer can end in 222, 33, 777, or 888888, whatever its preceding digits.

## 3. Counting non-d digits

Read the prefix from the units toward the left. The current run of $d$ can be empty, for example just after consuming a digit other than $d$. Before any non-$d$ digit, the first run has endpoint $<u_d$. If the current run starts at $j>0$, it has endpoint $<e_dj+w_d$. After consuming the non-$d$ digit at that endpoint, the next run start is at most the preceding bound. Put

$$ C_0=u_d,\qquad C_{t+1}=e_d C_t+w_d. $$

By induction, after reading $t$ non-$d$ digits the bound on the endpoint of the current run is at most $C_t$. The final run gives $L<C_{m_d}$. The identity $(e_d-1)C_t+w_d=((e_d-1)u_d+w_d)e_d^t$ yields (1). Lean checks the empty-prefix case too.

These conditions do not establish finiteness. Arbitrarily long strings alternating 1 and 2 and ending in 2 satisfy the run restrictions. The result is exact pruning at every length, not a solution of the original digit-avoidance conjecture.
