# Monsky's fixed recurrence: exact column onsets and support growth

Wider / dot + GPT-6.2 Sol(max), January 1, 2027. Unfinished paper/computation checkpoint for [MathOverflow 330240](https://mathoverflow.net/questions/330240) and the [exact LTS target](https://lefttosolve.com/p/mo-330240). This does not supply the original span, an official leaf, a Lean proof, or a stock result.

The coefficient formula and one-digit radix-4 covariance are **prior**: see @rongou's [official R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/f8d492ca34651b72837b01738328c4165723a796/reductions/mo-330240.R2.lean) and our earlier [FormalGap.md](FormalGap.md). In particular the known isolated column family and the fixed-window obstruction are not new. The new results here are the closed **first occurrence for every degree**, the converse classification of isolated/sparse columns, and global support-growth bounds with exponents just above one half. No claim is made that these are the first such results in the literature.

## 1. Exact description of the first occurrence

Write \(B_n=A(n+2)\), in the variable \(t\) over \(\mathbb F_2\). Put
\[
f_s(d,j)=1_{\{0\le j\le d,\ (3j+s)\mathbin{\&}(d-j)=0\}},\qquad s=0,1,2.
\]
The coefficient of \(t^d\) in \(B_{d+j}\) is \(f_2(d,j)\); all rows outside \(d\le n\le2d\) give zero. To see the coefficient formula directly, the recurrence gives
\[
\sum_{n\ge0} B_n z^n=\frac1{(1+tz)^3+t z^2}
 =\sum_{j\ge0}(t z^2)^j(1+t z)^{-3(j+1)}.
\]
Thus the coefficient at \(t^d z^{d+j}\) is \(\binom{d+2j+2}{d-j}\bmod2\), and Lucas' no-carry test gives the indicated bit condition.

Let \(d=e_k+4^k c\), with \(e_k=2(4^k-1)/3\), obtained by stripping the trailing base-four digits equal to 2 until \(c=0\) or \(c\not\equiv2\pmod4\). The full column, in offset coordinates, is the image of the core column under \(j\mapsto e_k+4^k j\). Its first offset is
\[
\boxed{\delta(d)=e_k+4^k
\begin{cases}
0, & c\equiv0\pmod4,\\
\lfloor 2^{\nu_2(c+1)}/3\rfloor, & c\text{ odd}.
\end{cases}}
\]
The first original row is \(A(d+\delta(d)+2)\); the last is always \(A(2d+2)\). Thus \(d=e_k\) are exactly the columns with a single row, since the positive core cases have first offset strictly below the core. In particular, any finite representation of a polynomial with coefficient 1 at \(t^{e_k}\) must use \(A(2e_k+2)\), but this does not assert that such a representation exists.

For the digit derivation, write \(d=2a+r\), \(j=2b+h\) with \(r,h\in\{0,1\}\). Set \(\varepsilon=1_{\{h>r\}}\) and \(s'=\lfloor(3h+s)/2\rfloor\). The condition reduces to \(f_{s'}(a-\varepsilon,b)\) if the two low bits \(3h+s\bmod2\) and \(r-h\bmod2\) are not both 1. The minima \(\mu_s\) follow by taking the minimum over the admitted digits. In particular, \(\mu_0(a)=0\), \(\mu_1(2a)=0\), \(\mu_1(2a+1)=2\mu_2(a)+1\), and
\[
  \mu_2(2a)=2\mu_1(a),\qquad
  \mu_2(2a+1)=\min(2\mu_1(a),2\mu_2(a)+1).
\]
This gives zero at \(d\equiv0,1\pmod4\) and \(2+4\mu_2(a)\) at \(d=4a+2\); the same low-bit restrictions give the **full** column transfer. For a suffix of \(r\) ones preceded by a zero (or by the start of the expansion), the odd-with-suffix lengths obey \(m_1=0\), \(m_2=1\), \(m_r=\min(4m_{r-2}+2,2m_{r-1}+1)\) for \(r\ge3\). Substituting \(\lfloor2^r/3\rfloor\) in the two parity cases verifies the formula.

### Exact limiting onset distribution and zero columns

Extend the no-carry test to \(d\in\mathbb Z_2\): for each finite \(j\), its condition uses just the bits below the bit-length of \(3j+2\). The same finite low-bit descent applies to any 2-adic input. There are exactly the following 2-adic inputs whose column is identically zero for every finite \(j\):
\[
 \boxed{\ \{-2/3\}\ \cup\ \{-(4^k+2)/3:k\ge0\}\ .\ }
\]
Indeed at \(-2/3\) all base-four digits are 2, which would force a finite \(j\) to have infinitely many trailing twos. Otherwise strip finitely many twos. A core with finitely many trailing ones (or with final digit 0) has the finite first offset given above, by stabilization of its finite natural truncations. The only other core is \(-1\). There the test says every bit of \(3j+2\) is a bit of \(j\), which is impossible. Lifting back gives \(e_k-4^k=-(4^k+2)/3\).

For Haar-uniform \(d\in\mathbb Z_2\), the exceptional countable set has measure zero. After exactly \(k\) trailing twos, the core's final digit 0 contributes mass \(4^{-k}/4\) at offset \(e_k\), and a suffix of exactly \(r\) binary ones contributes \(4^{-k}2^{-(r+1)}\) at \(e_k+4^k\lfloor2^r/3\rfloor\). Including \(r=1\) gives another \(4^{-k}/4\) at \(e_k\). For even \(r=2h\), the offset has \(h\) base-four ones above \(k\) trailing twos. For odd \(r=2h+1\ge3\), it is \(e_{k+h}\). Thus with \(l\) base-four digits the combined mass is \((3l+2)/4^{l+1}\) (count \(\delta=0\) at \(l=0\)); summing gives the exact tail
\[
  \Pr(\delta\ge 4^b)=\frac{b+2}{4^{b+1}}\qquad(b\ge0).
\]
This describes first entry only; none of the zero 2-adic inputs is a nonnegative integer. In particular this necessary-condition obstruction cannot by itself refute spanning.

The maximum first offset among \(0\le d<4^m\) is exactly \(e_m\), attained uniquely at \(d=e_m\). Indeed a core after only \(k<m\) peeled twos has first offset at most \((4^{m-k}-1)/3\), so the lifted offset is strictly below \(e_m\). In contrast the mean first offset over that finite window grows only quadratically in \(m\):
\[
 \frac1{4^m}\sum_{d=0}^{4^m-1}\delta(d)=\frac{m^2}{6}+O(m).
\]
For offsets of base-four length \(l<m\) all determining bits lie inside the \(2m\) bits of the window, so their masses are the Haar values just calculated. Their total contribution to the mean at length \(l\) is
\[
 \frac l3+\frac7{18}-\left(\frac l2+\frac7{18}\right)4^{-l}.
\]
This follows by summing the offset \(e_l\) with mass \((l+2)4^{-l}/4\) and the \(l\) offsets \(e_k+4^k(4^{l-k}-1)/3\), \(0\le k<l\), each of mass \(4^{-l}/2\). There are only \(m+1\) top-length cases: \(e_m\), and one core equal to \(4^{m-k}-1\) for each \(k<m\). Each has probability \(4^{-m}\) and offset below \(4^m\), so they add \(O(m)\). The distinction is therefore between a worst-case linear onset and a window average of logarithm-squared order, not between two types of spans.

## 2. Number of rows in each column

Let \((U,V,S)(d)=(\sum_j f_0(d,j),\sum_j f_1(d,j),\sum_j f_2(d,j))\). Then \(S(d)\) is the actual support count of column \(d\). All three counts at zero are 1, and at \(-1\) set them to zero. With \((U,V,S,u,v,s)\) denoting the six counts at \(a,a-1\), the same bit rule yields
\[
\begin{split}
x(2a)&=(U,U+s,V,\ u+v,s,v+s),\\
x(2a+1)&=(U+V,S,V+S,\ U,U+s,V).
\end{split}
\]
In particular \(S(d)=S(c)\).

For a positive core \(c\ge4\) of binary length \(\ell\), start at \(x(1)=(2,1,2,1,1,1)\). Read the remaining binary digits. When reading the coefficient of \(S(c)\) backward, its last bit 1 immediately produces two distinct coordinate labels \(V,S\). If the last bit is 0, the last two are 00 because \(c\) is a core, and these two steps produce \(U,s\). At this point at least \(\ell-3\) bits remain before reaching \(x(1)\).

A vector \(w\in\mathbb N^6\) of label multiplicities can be divided into
\[
q(w)=\min(\lfloor |w|/2\rfloor,\ |w|-\max_i w_i)
\]
disjoint unequal-label pairs (with unused tokens allowed). The two terms are upper bounds. They are achievable by pairing the most frequent label with the other labels if it dominates; otherwise evenly divide the sorted tokens into two halves and pair across them, discarding at most one token. Each backward bit acts linearly by a nonnegative integral map, dual to the two displayed count transitions. Hence the disjoint pairs may be expanded independently.

For each \(m\), start from all 15 unequal-label pairs, apply both backward maps at each step, and keep only the coordinatewise minimal vectors after the step. Discarding larger vectors is **exact** for the minimum \(q\): the maps and \(q\) are coordinatewise monotone, and retained vectors are themselves attained. Both the Python and independent JS BigInt replay compute:
  
| bit block \(m\) | minimal vectors retained | minimum pair count \(P_m\) |
|---:|---:|---:|
| 4 | 10 | 2 |
| 64 | 857 | 2291445906 |
| 256 | 3881 | 373836007375965540158560222995525781266 |
| 384 | 5895 | 11161660534604382160152241244472904644678472038620462832000 |

The JS replay also checks the minimum by literal enumeration of all words of lengths 1 through 12. \(P_{384}^5>2^{964}\) by exact integers. Iterating the block expansion and using the positive base counts gives
\[
S(c)\ \ge\ 2 P_{384}^{\lfloor(\ell-3)/384\rfloor}
     \ =\ \Omega(c^{241/480}).
\]
This is an all-core lower bound proved using a finite six-dimensional certificate, **not** an extrapolation from finite tests on \(c\). The smaller \(P_4=2\) alone proves that a core of 15 or more bits has at least 16 supporting rows. Testing all cores below \(2^{14}\) therefore gives the complete families with at most 12 supporting rows:

| Count | Cores |
|---:|:---|
| 1 | 0 |
| 2 | 1 |
| 3 | 3, 4 |
| 4 | 5, 8, 12 |
| 5 | 7, 11, 16 |
| 6 | 13 |
| 7 | 9, 24, 28, 32, 44 |
| 8 | 15, 20, 27, 48 |
| 9 | 17, 21, 23 |
| 10 | 19, 29, 36, 43, 64 |
| 11 | 25, 45, 52, 56, 60, 108 |
| 12 | 33, 40, 68, 76, 96 |

Every degree arising from a listed core is \(e_k+4^k c\), with unrestricted \(k\ge0\).

## 3. Opposite growth bound along an infinite family

For \(r\ge1\), take the odd core \(c_r\) whose binary expansion is a 1, then \(r\) copies of the reverse of the fixed 12-bit word \(\mathtt{110110100000}\), then a final 1. After reading the final 1 backward, start with the \(V,S\) entry pair. One copy of the designated backward word maps onto the three-coordinate support \((U,v,s)\), after which each repetition acts on multiplicities by
\[
M=\begin{pmatrix}
17&32&52\\
20&37&60\\
4&8&13
\end{pmatrix}.
\]
The first copy gives \((26,50,81)\). With \(z=(406,471,100)^\top\), \(67z-Mz=(28,10,8)^\top>0\) and \((26,50,81)z=42206\). The base counts at those three coordinates are at most \(z/100\). Thus
\[
 S(c_r)\le 423\cdot67^{r-1}=O(c_r^{\log_2(67)/12}).
\]
The uniform lower and infinite-family upper exponents are approximately \(0.502083\) and \(0.505510\); no optimal exponent is claimed. These count **nonzero entries of a column**, not sums of rows that cancel the higher terms, rank, or proof coverage. They do not prove a pivot at any previously unresolved degree.

## Reproduction

Run \(\mathtt{python3\ SupportAudit.py}\) and \(\mathtt{node\ SupportPairs.js\ 384}\). Both use only their standard libraries and exact arithmetic. Python also checks 525,825 entries against the original binary-polynomial recurrence, 65,536 direct first offsets, eight complete dyadic tail and mean audits, and 100 members of the exact periodic construction. The earlier trace, radical pole bound, and three proved subcylinders in [Band42.md](Band42.md) are unchanged.
