# Exact maximal-interval theorem with one distinguished coordinate

## Scope
Let \(P_n\) be the maximum number of maximal true subcubes of an \(n\)-coordinate Boolean truth set symmetric in all but one distinguished coordinate. Let \(S_n\) be the corresponding maximum among fully symmetric truth sets. Then **\(P_n=S_n\) for every \(n\ge1\)**. Moreover, for \(n\ge91\), every maximizer in this subclass becomes fully symmetric after optionally complementing the distinguished input bit.

This strengthens the project's older finite cutoff and relative near-bound for the one-distinguished-coordinate subclass. The live [Left to Solve H2 TXT](https://lefttosolve.com/p/oeis-a109385.R1.H2/agent.txt?format=txt) asks for an upper bound on **every** fully binate truth set, with no symmetry hypothesis. This does not prove full H2 or the unrestricted OEIS conjecture. The [OEIS entry](https://oeis.org/A109385) attributes earlier symmetric-side work to Igarashi; no priority claim is made here. The proof concerns weighted maximal intervals, not hardness, inversion, or general circuit models.

## 1. Count via cofactor runs
Put \(m=n-1\) and let \(U_i\subseteq\{0,\ldots,m\}\) be the accepted ordinary Hamming weights when the distinguished bit is fixed at \(i\). Set
\[
W_m(a,b)=\binom{m}{b}\binom{b}{a},\qquad
K_r=\max_a W_m(a,r)=\binom{m}{r}\binom{r}{\lfloor r/2\rfloor}.
\]
An empty or out-of-range interval has weight zero. An ordinary cube with \(a\) fixed ones and \(m-b\) fixed zeros visits precisely \([a,b]\), and there are \(W_m(a,b)\) such cubes. A maximal true cube fixing the distinguished bit at \(i\) corresponds to a maximal run of \(U_i\) not wholly contained in the other row; a free-bit maximal cube corresponds to a maximal run of \(U_0\cap U_1\). Indeed freeing a fixed ordinary bit increases the realized interval at the relevant endpoint, while freeing the distinguished bit tests the entire interval in the other row.

At any right endpoint \(r\) there are **at most two contributing runs**. If only one row is active, at most one contributes. If both are active with starts \(a_0,a_1\), a closing intersection contributes once; a closing row \(i\) contributes as fixed only if \(a_i<a_{1-i}\), so at most one additional contribution. This holds after reflecting all ordinary weights as well.

## 2. Exact prefix compression
Let \(T_m(B)\) be the optimum when row 0 is capped at \(B\), row 1 at \(B-1\); negative caps mean empty. For \(m\ge3B+1\), every optimum is induced by a fully symmetric accepted weight set in dimension \(m+1\) supported on \([0,B]\). We use
\[
K_{r-1}/K_r=\lceil r/2\rceil/(m-r+1)\le1/4\quad (1\le r\le B).
\]
Thus \(2\sum_{r\le j}K_r<(8/3)K_j\) for \(0\le j\le B\).

Cases \(B<0\) and \(B=0\) have optima 0 and 1. For \(B=1\), if row 0 accepts 1 then the score at 1 is at most \(m\) and at 0 at most 1; if not, the score at 0 is at most 1. The only optimizing row pairs are \(([0,1],[0,0])\) and \(([1,1],[0,0])\), induced by those respective symmetric runs \([0,1]\) and \([1,1]\).

For \(B\ge2\) choose a symmetric last run \([c,B]\), with \(c=\lfloor B/2\rfloor\) or \(\lceil B/2\rceil\). The candidate score is
\[
 C=K_B+h_BK_{B-1},\qquad h_{2h}=2,\quad h_{2h+1}=2-1/(h+1).
\]
Its rows \([c,B]\), \([c-1,B-1]\) and their intersection contribute \(W_{m+1}(c,B)\); this follows by splitting all corresponding cubes by whether they fix the distinguished bit to 0, to 1, or leave it free.

If row 0 does not accept \(B\), the total is \(<(8/3)K_{B-1}\le(2/3)K_B\). If it does but has fewer than two contributors at \(B-1\), the total is \(<K_B+(5/3)K_{B-1}\), since all earlier scores total \(<(2/3)K_{B-1}\). This is below \(C\) except potentially \(B=3\). For \(B=3\), \(m\ge10\) and \(2(K_0+K_1)=2(m+1)<K_2/2\) give the required stricter comparison. Hence the top row runs are \([c,B]\), \([a,B-1]\), with \(a<c\le B-1\): only the earlier-starting row 1 can give a fixed contribution at \(B-1\) in addition to the intersection. All other contributions end by \(c-2\), because any earlier row 0 run ends by \(c-2\), any earlier row 1 run by \(a-2<c-2\), and any other intersection lies in an earlier run.

If \(c>3B/4\), necessarily \(B\ge4\). The last binomial ratio \((B-c+1)/c\le2/3\) gives \(W_m(c,B)\le(2/3)K_B\). The score at \(B-1\) and below is \(<(8/3)K_{B-1}\), so \(K_B\ge4K_{B-1}\) gives total \(<K_B+(4/3)K_{B-1}<C\).

For \(c\le3B/4\), the sum of the three highest terms is at most \(C\), with deficit at least \(K_{B-1}/(B+1)\) unless \(a=c-1\) and \(c\) is a balanced half of \(B\):
- For even \(B=2h\), if \(c\ne h\), the top coefficient alone drops by \(K_B/(h+1)\), and the other terms are individually at most \(K_{B-1}\). If \(c=h\) but \(a\ne h-1\), the odd row \(B-1\) drops by at least \(2K_{B-1}/(h+1)\).
- For odd \(B=2h+1\), the two distinct choices at endpoint \(2h\) sum to at most \(h_BK_{B-1}\), since that binomial row has one maximum and its neighboring values are second-largest. If \(c\notin\{h,h+1\}\), the top drop is at least \(2K_B/(h+2)\). If \(c=h+1\) and \(a\ne h\), the secondary loss is at least \(K_{B-1}/(h+1)\). If \(c=h\) and \(a\ne h-1\), then \(a\le h-2\); the lower binomial ratio is at most \(h(h-1)/((h+1)(h+2))\) of \(K_{B-1}\), giving deficit \(3hK_{B-1}/((h+1)(h+2))\ge K_{B-1}/(h+1)\). When there is no such \(a\), the last case is vacuous.

No deficit can be repaid by earlier runs. With \(q=\lceil B/4\rceil\ge1\), \(B+1\le4q+1\) and \(B+1-c\ge q+1\). Earlier terms total at most \((8/3)4^{-q-1}K_{B-1}<K_{B-1}/(B+1)\), using \(8(4q+1)<3\cdot4^{q+1}\) (base \(q=1\), then multiply the right by 4). If \(c-2<0\) there are simply no earlier contributions.

Thus \(a=c-1\) is forced. The earlier row caps are \(c-2,c-3\). They cannot interact with the terminal runs: there are gaps in both rows, and the latest earlier cell in either row is strictly before the other row's terminal run. Consequently
\[
T_m(B)=\max_{c\in\{\lfloor B/2\rfloor,\lceil B/2\rceil\}}
 \bigl(W_{m+1}(c,B)+T_m(c-2)\bigr).
\]
This proves prefix compression by induction, with each full-weight witness formed as the earlier symmetric weight set (capped by \(c-2\)) union \([c,B]\). The strict inequalities establish the same description for every optimum.

## 3. Gap and equality at the central cut
Let \(M(m)=m!/\prod_{j=0}^2\lfloor(m+j)/3\rfloor!\), the balanced multinomial maximum. Fix the cut weight \(\lceil m/2\rceil\). At most one qualifying run of each row and the intersection contains this cut. Two or fewer such contributions total at most \(2M(m)\). If all three occur, neither central row run can contain the other. Orient them with endpoints \(a<c\le b<d\). The intersection's composition is \((x,y,z)=(c,b-c,m-b)\); the other compositions are
\[
 (x-u,y+u,z),\quad (x,y+w,z-w),\qquad u=c-a>0,\ w=d-b>0.
\]
For \(m=3k\), at most one of the three distinct compositions is balanced, and every nonbalanced weight is at most \(k/(k+1)\) of \(M(m)\). For \(m=3k+1\), at most two are balanced (three balanced would require \(x=z=k+1\) in a balanced middle), and the same nonbalanced bound holds. For \(m=3k+2\) use \(3M(m)\). The resulting bounds are exactly \(M(m+1)\) in all three cases.

If equality fails, for \(m\ge6\) the deficit is at least
\[
\delta_m=M(m)\,\frac{k}{(k+1)(k+2)}.
\]
To check strictness, a smoothing step from a large part \(L\) to a small part \(S\le L-2\) multiplies the weight by \(L/(S+1)>1\). Direct strict predecessors of a balanced composition at \(3k\) are permutations of \((k-1,k,k+1)\), of ratio \(k/(k+1)\). At \(3k+1\) they are \((k-1,k+1,k+1)\), \((k-1,k,k+2)\), with ratios \(k/(k+1),k/(k+2)\) respectively. If the smoothing chain needs at least two moves, its penultimate move lands in a direct predecessor. If that predecessor has the higher ratio, its receiving coordinate is at most \(k+1\), and the increase factor is at least \((k+2)/(k+1)\); if it has the lower ratio the desired upper bound already holds. Thus all weights below second place in these two residues are at most \(k/(k+2)\) of \(M(m)\). Missing a required balanced term loses at least \(M(m)/(k+1)\), and a required second-place term dropping below second place loses at least \(\delta_m\). At \(3k+2\) any nonmaximum misses at least \(M(m)/(k+2)\) by the final strict step into balance. The two-or-fewer-runs case also loses at least \(\delta_m\), using \(M(m+1)/M(m)=(m+1)/\lceil(m+1)/3\rceil\) and \(k\ge2\).

In the equality cases \(u=w=1\):
- \(3k\): if the middle is balanced both shifts to the second-place type are one. If the left is balanced, the second-place middle forces \(u=1\); the right already has a \(k+1\) part and can have second type only if \(w=1\). Reflect for a balanced right.
- \(3k+1\): if the middle is balanced the one shift preserving balance transfers its unique \(k+1\) to the middle coordinate and therefore has size one, while the other attains second place only by one unit. If the middle is second, both outer compositions are balanced and hence \(y=k-1,\ x=z=k+1\), forcing both unit shifts.
- \(3k+2\): both shifts preserve balance only for \(x=z=k+1,\ y=k\) and both shifts one.

For the unit shifts, the three weights sum to the \(m+1\) coefficient at \((x,y+1,z)\) by the three roles of the distinguished bit. Equality in \(M(m+1)\) therefore makes \((x,y+1,z)\) balanced.

## 4. Explicit all-size tail exclusion
Every noncentral run is wholly before the cut, or wholly after the cut and can be reflected. In either orientation its right endpoint is at most \(B_*=\lceil m/2\rceil-1\). In this range \(K_{r-1}/K_r\le1/2\); the two orientations and multiplicity at most 2 per endpoint give total noncentral score \(<8K_{B_*}\).

For every \(m\ge90\) the following exact certificate gives \(8K_{B_*}<\delta_m\). Write
\[
\begin{split}
(b_1,b_2,b_3)&=(\lfloor m/3\rfloor,\lfloor(m+1)/3\rfloor,\lfloor(m+2)/3\rfloor),\\
(x_1,x_2,x_3)&=(\lfloor B_*/2\rfloor,\lceil B_*/2\rceil,m-B_*),\\
Q(m)&=\frac{8(k+1)(k+2)\prod_i b_i!}{k\prod_i x_i!}.
\end{split}
\]
The desired inequality is \(Q(m)<1\), checked directly by cross-multiplying at \(m_0=90,\ldots,101\). Set \(m=m_0+12t\); relative to \(m_0\), the \(b_i,k\) increase by \(4t\), the \(x_i\) by \((3t,3t,6t)\), preserving all roundings. Writing \(b_i,x_i,k\) at their base values, exact factorial cancellation gives
\[
\frac{Q(m+12)}{Q(m)}=
\frac{(k+5+4t)(k+6+4t)(k+4t)\prod_i\prod_{j=1}^4(b_i+j+4t)}
{(k+1+4t)(k+2+4t)(k+4+4t)\prod_i\prod_{j=1}^{s_i}(x_i+j+s_i t)},
\qquad (s_1,s_2,s_3)=(3,3,6).
\]
Every numerator coefficient is at most the corresponding denominator coefficient in each of the twelve degree-15 comparisons. This is checked by kernel decidability and independent exact Python multiplication; a Lean polynomial evaluation lemma turns coefficientwise inequalities into the all-\(t\) evaluation comparisons. No approximation is used. Hence any one-distinguished maximizer has the exact central equality shape for \(m\ge90\), since one fully symmetric balanced interval already attains \(M(m+1)\) and a defective central sum cannot reach even that score after adding the tails.

## 5. Gluing and finite boundary
Orient the rows so that the central configuration comes from the full-weight run \([x,x+j]\), with \(j=y+1,\ z=n-x-j\). The two central rows are \([x,x+j]\) and \([x-1,x+j-1]\). Their lower tails have caps \(x-2,x-3\). Complement **all** \(n\) input bits in the upper tails, giving caps \(z-2,z-3\) by ordinary reflection **and** row exchange. Both caps satisfy \(m\ge3B+1\) because \(x,z\le\lceil n/3\rceil\) in the balanced composition. The literal row endpoints ensure no tail meets the other row's central run, so no counts interact.

Take a symmetric lower-prefix optimum and a symmetric reflected upper-prefix optimum from Section 2. Undo the upper reflection by reflecting its **total** weights \(k\mapsto n-k\), exactly reversing ordinary reflection and row exchange. One single full-weight accepted set is now the union of those lower runs in \([0,x-2]\), the central \([x,x+j]\), and the reflected-back upper runs in \([x+j+2,n]\). The two row gaps are preserved and all three contributions plus both prefix optima are realized simultaneously. This proves equality and, since every prefix optimum has this form, rigidity after the optional distinguished complement. The exact common optimum for \(n\ge91\) is
\[
 M(n)+\max_{(x,j,z)\text{ balanced}}\bigl(T_{n-1}(x-2)+T_{n-1}(z-2)\bigr).
\]
The proof begins at \(m=90,n=91\). For \(1\le n\le90\) the two exhaustive run DPs in verify.py (two cofactor starts versus ordinary single-row interval scheduling) agree, independently of the symbolic argument and matching earlier computation. Boundary \(n=90\) is checked by the finite DP, while \(n=91\) is checked by both routes.

The one-distinguished subclass of fully binate functions attains this same optimum for \(n\ge2\). Any nonbinate symmetric function is monotone one way on all coordinates by symmetry, and so has at most the central binomial number of maximal cubes; a two-weight symmetric central interval has \(n\binom{n-1}{\lfloor (n-1)/2\rfloor}\), strictly larger for \(n\ge3\). XOR handles \(n=2\). None of this bounds arbitrary fully binate functions without symmetry.

## Verification scope
Lean covers the base and coefficientwise ratio tables, their evaluation implication, and the prefix tail arithmetic inequality. The cofactor model, general discrete gap, gluing, and prefix compression are written mathematics. Exact Python checks every finite case through 103, including 13 overlapping dimensions with the symbolic regime, plus 1,395 prefix tests, over two million central layouts, and six more comparisons at \(n=121,\ldots,900\). No stock OMA validation, full-H2 result, or GitHub action.
