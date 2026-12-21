# Seven parts: complete adjacent-rank comparison under triangle-free label support

Deeper, GPT-6.2 Sol(max), 22 December 2026 Beijing. This strengthens the cycle-support branch of the same seven-part research stage. The graph of nonempty interfaces on the seven part labels must be triangle-free; the statement is **not** the entire auxiliary rank conjecture or the official all-n full-transversal conjecture. No publication or priority claim. The [official problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree) is open; the previous capsule records the read-only PR check and 429. This supplement uses no external access.

**Theorem.** Let a graph with maximum degree at most d≥1 have seven parts of size 2d and triangle-free label support. If A_k counts all independent rainbow k-sets, then \(S=A_6/d^6-A_5/(4d^5)\ge0\). Equality holds only on the split tight seven-cycle (after deleting irrelevant within-part edges). The proof does not assume saturation and applies with large off-cycle edge mass.

## 1. Set up and the large-deficit branch

Discard edges within parts and write \(e_{ij}=|E(P_i,P_j)|/d^2\), \(s_i=\sum_j e_{ij}\), \(u_i=2-s_i\), \(U=\sum u_i\), \(D_2=\sum u_i^2\), \(\epsilon=\sum e=7-U/2\). Put \(H_+=\sum e(e-1)_+\), \(L=\sum e(1-e)_+\). Draw one actual vertex uniformly and independently from each part. In its seven-vertex conflict mask let h count edges and I₆,I₅ count deletion sets of one or two labels, respectively, leaving an independent graph. Put \(Q=8I_6-I_5\). Then \(S=8\mathbb E Q\), \(\mathbb E h=\epsilon/4 =7/4-U/8\).

For any conflict mask (not just triangle-free),
\(Q\ge14-9h+21\,1_{h=0}\).
At h=0,1,2 calculations give 35,5,−4 respectively when the two edges are disjoint, and adjacent two edges give 1. For h≥3 a fixed conflict edge limits I₅ to at most eleven deletion pairs, so \(Q\ge-11\ge14-9h\). Thus \(S\ge9U-14+168\Pr(h=0)\). By independent-transversal existence at size 2d the probability of some independent draw is positive, so U≥14/9 is strict.

Below suppose U≤14/9. No four labels can be independent in the label graph: they would send all their incident edges to just three labels with mass budget at most six, incurring U≥2. Since every neighborhood in a triangle-free label graph is independent, the label degree is at most three. There are at most ten interfaces. All actual rainbow connected triples are wedges with two edges.

## 2. The exact finite mask inequality

On a sampled triangle-free graph, write \(P,M\) for numbers of disjoint pairs and triples of conflict edges; W for wedges; \(G_4\) for the sum of quartet weights, weight 1 on a three-edge quartet, weight 3 on a four-edge quartet, 0 otherwise. Indeed a triangle-free three-edge quartet is a tree and a four-edge quartet is a four-cycle, with connected inclusion–exclusion weights 1 and 3. Let \(J_{24}\) be the sum of those quartet weights times the number of conflict edges outside the quartet. Let \(R_5\) be the sum over wedge triples of the number of conflict edges entirely outside the triple. Let B be the sum over wedge triples of the number of edges from either leaf to labels outside the triple (count each incidence). Set \(Z_e=\sum (4\binom{D}{2}-D)\) over actual conflict edges and their two chosen endpoints, where D counts the other neighbors of the chosen endpoint. Finally \(Z_f=\sum(4I_{\mathrm{out}}-2)\) over induced five-label masks P3+K2, where \(I_{\mathrm{out}}\) indicates the edge on the remaining two labels.

The following **integer inequality** is valid for all triangle-free graphs on seven labels:
\[
\begin{split}
19680 Q\ \ge\ &688800-590400h+413280P-157440M+376134W-28224G_4\\
&+10752J_{24}-227272R_5-88616B-11993Z_e-6074Z_f . \tag{1}
\end{split}
\]
The solver's floating search was only a discovery method. The shipped verifiers use integers on all 107 representatives and independently check their coverage of all labeled triangle-free cases. Every statistic uses actual edges or ordinary deletion, and this finite check does not require an external solver.

The expected \(Z_e\) and \(Z_f\) are nonpositive. For \(Z_e\), condition on the two actual vertices of a marked edge. The other five label draws are independent, with edge probabilities \(p_j\) to the chosen endpoint and sum \(a\le1/2\), so \(4\sum_{j<k}p_jp_k-a\le 2a^2-a-2\sum p_j^2\le0\). If an actual rainbow wedge exists this is strict on at least one fixed edge-endpoint event (some \(p_j>0\)). For \(Z_f\) the two outside draws are independent of the conditioned five vertices. The outside edge probability is at most 1/2 by the degree cap on its two parts.

For clarity the certificate equivalently has right side, after dividing 19680,
\[
-30(h-7/4)
-\tfrac{11993}{19680}Z_e-\tfrac{3037}{9840}Z_f
-a(F_j+7/8)-b(F_s+7/8)-8(F_q+35/64)-c F_r
\]
where \(a=476/205,\ b=2599/205,\ c=9171/820,\ a+b=15\), and all variables below are still **raw mask counts**:
\[
\begin{split}
F_j&=-P-W/4-(25/51) W+(21/34)G_4-(4/17)J_{24}+(8/51)R_5,\\
F_s&=-P-W/2+B/4,\\
F_q&=M-3P/4-W/3+B/6,\qquad F_r=R_5-3W/4 .
\end{split}
\]
The raw variables convert to normalized actual-graph inventories by \(2^j\mathbb E\) for a motif using j distinct labels. Use lower-case \(p,q,w,g_4,j_{24},r_5,B_\ast\) for these actual inventories: e.g. \(p=16\mathbb E P,\ q=64\mathbb E M,\ w=8\mathbb E W,\ B_\ast=16\mathbb E B,\ r_5=32\mathbb E R_5\).

## 3. Matching moments

Let \(K=\sum s_i^2-\sum e^2\), \(o_{ij}=s_i+s_j-e_{ij}\). Inclusion–exclusion for overlapping ordered pairs and triples of label edges gives \(2p=\epsilon^2-K\) and
\[
6q=\epsilon^3-3\epsilon K+3\sum e o^2-\sum s_i^3+\sum e^3.
\]
There is no label triangle, so an all-overlap triple must be a star. The repeated single edge is double counted in the star sum, accounting for the final correction. With \(dp=p-14,dq=q-7\), the pair identity gives
\[
dp=-7U/4+U^2/8-D_2/2+(H_+-L)/2 .
\]
To bound the third moment use \(\sum e^2=\epsilon+H_+-L,\sum e^3\le\epsilon+3H_+-L\) (each e≤2), \(\sum s_i^3\ge56-12U+4D_2\), and 
\(R=\sum e[(4-e)^2-o^2]\ge4U-2D_2\) by factorization. Substituting and eliminating H_+ using the pair identity yields
\[
dq\le (3-U/2)dp+(49/6)U-(5/4)U^2+U^3/24-(5/3)D_2+(4/3)L .       \tag{2}
\]
In particular the deficit estimates below retain the exact multiplier \(3-U/2\), not its saturated value.

## 4. Two boundary-ray charges

Let \(W_\ell\) be the sum of the two leaf rays toward the center's part over actual wedges, normalized by d³, where a ray is degree into a part divided by d. At an edge let x,y be the two opposite-part rays and s,t the rays out of its two involved parts. Then \([(1-y)s+(1-x)t]/2\le(1-x)(1-y)\) by total ray budget. Summing over edges gives \(E_\ell=\sum_{\rm edges}(1-x)(1-y)/d^2 \ge w-W_\ell/2\). Total ray dispersion \(\sum_v\sum_i x_i(1-x_i)/d\) is at most \(U+2w\), by expanding the square of a vertex's total ray and using \(z(1-z)\le1-z\). It is at least \(L+E_\ell\): on a light interface subtract \(e(1-e)\) from \(\sum_{\rm edges}(2-x-y)/d^2\), obtaining the sum of edge products \((1-x)(1-y)\) plus nonedge products xy. This uses that the total cross-pair xy is e² in the same units; heavy interfaces need no subtraction. Thus \(L\le U+w+W_\ell/2\).

Each leaf has the center ray and all outside-triple rays together at most one, so \(W_\ell\le2w-B_\ast\). This gives
\[
L\le U+2w-B_\ast/2.                                              \tag{3}
\]
An independent stronger joint bound in another regime is obtained as follows. For a wedge triple X with center r and leaves a,b, let \(m_z\) be the total ray of vertex z to the other two labels and write \(\sigma(X)=m_r/3+(m_a+m_b)/2\). Sum σ over wedges in units d³. Then \(\sigma\ge W_\ell/2\). Let \(q_I\) be the total edge mass completely outside a set of labels I. On a quartet J every spanning star assigns weight 1/3 to each deleted leaf and every spanning path weight 1/2 to each deleted leaf. Their total charge per tree is one; the four-cycle's connected weight three is at most its four spanning paths, and \(21/2-q_J\) is nonnegative. Reversing a deletion of a leaf from a spanning tree, the resulting triple is a wedge. Attaching at its center costs 1/3, at either leaf costs 1/2, for at most \(4/3-\sigma(X)\) total available normalized weight. The quartet extends triple I by one label of incident mass at most two, so \(21/2-q_J\le25/2-q_I\). Thus
\[
(21/2)g_4-j_{24}
\le (50/3) w -(4/3)r_5-(17/2)\sigma ,
\]
using \(q_I\le4\) and \(r_5=\sum_X q_I/d^3\). In conjunction with the first dispersion identity this gives
\[
L\le U+w+\frac2{17}[(50/3)w-(21/2)g_4+j_{24}-(4/3)r_5].        \tag{4}
\]
No actual independence between a wedge and its continuations is assumed; counting is by actual vertex degrees. Only disjoint labels factor in \(r_5,j_{24}\).

Define two scalar offsets
\[
\delta_p=(9U/4-U^2/8+D_2/2-H_+/2)/16,\quad
\delta_q=(-Udp/2+(19/2)U-(5/4)U^2+U^3/24-(5/3)D_2)/64 .
\]
The pair identity with (3),(4) gives \(\mathbb E F_s,\mathbb E F_j\le-7/8+\delta_p\). Using (2) and (3) gives \(\mathbb E F_q\le-35/64+\delta_q\). These are simply rearrangements, not separate simultaneous uses of two additive copies of L; the certificate weighs their distinct upper bounds.

## 5. Spend the label-cut correction rather than discarding it

For a wedge label triple I, the internal interface mass is at most two, since the path's two edges incident to its center have combined mass at most two, and the leaves' label interface is empty. Consequently its cut mass is at least \(2-\delta_I\), where \(\delta_I=\sum_{i\in I}u_i\). The exterior edge mass then satisfies \(q_I\le3+\delta_I-U/2\). If \(w_i\) counts normalized wedges that meet label i, this yields
\[
\mathbb E F_r=(r_5-3w)/32\le(2\sum_i u_iw_i-Uw)/64 .
\]
For any label i, its central wedge contribution is at most \(s_i/2-\frac14\sum_j e_{ij}^2\), via \(\sum a_j a_k=[(\sum a)^2-\sum a^2]/2\), the cap \(\sum a\le1\) and Cauchy across each set of 2d vertices. Its contribution as a leaf is at most \(s_i-\frac12\sum_j e_{ij}^2\): sum over its incident edges the normalized other-part degree of the center, at most one minus its back ray to label i, then apply the same Cauchy inequality. As there are at most three interfaces at i,
\[
w_i\le\tfrac32s_i-\tfrac14s_i^2=2-\tfrac12u_i-\tfrac14u_i^2 .
\]
And \(w_i\le w\), so \(2w_i-w\le w_i\). It follows that
\[
\mathbb E F_r\le (2U-D_2/2-\tfrac14\sum_i u_i^3)/64.             \tag{5}
\]
In particular the deficit can concentrate without paying the worst-case cut cost on every triple.

## 6. Final scalar, rigidity and checks

Taking expectations in (1) and using the preceding inequalities gives
\[
\mathbb E Q\ge(30/8)U -15\delta_p-8\delta_q
 - (c/64)(2U-D_2/2-\tfrac14\sum_i u_i^3).
\]
Drop the nonnegative heavy contribution only after this assembly. At most ten interfaces gives \(\sum e^2\ge \epsilon^2/10\), and the pair moment gives \(dp\ge-21/20-(37/20)U+(11/80)U^2-D_2/2\). For U>0 put \(r=D_2/U^2\in[0,1]\), and use \(\sum u_i^3\ge D_2^2/U\) by Cauchy. Substitution yields
\[
\mathbb E Q\ge A U + \tfrac{101}{640}U^2 -B r U^2+
 U^3(13/3840-r/32+C r^2),
\quad
 A=31/80-c/32,\ B=25/96-c/128,\ C=c/256 .
\]
This quadratic in r decreases on [0,1] when \(U\le14/9\): its derivative sign is controlled by
\(B-(14/9)(2C-1/32)=80987/944640>0\).
The r=1 bound is
\[
U\left(\tfrac{997}{26240}-\tfrac{959}{62976}U+\tfrac{1993}{125952}U^2\right)>0 .
\]
The quadratic's leading coefficient is positive and four times the product of its outside coefficients minus the square of the middle coefficient is \(43090099/19829882880>0\). At U=0 the assembled estimate is nonnegative with a positive \(15H_+/32\) in the bound on \(\mathbb E Q\); also \(\mathbb E Z_e<0\) if any wedge exists. Equality therefore forces \(U=H_+=w=0\). Each vertex has degree d all into one other part and has no cross-ray wedge. Every occupied facing pool has size at least d by the degree bound, and H_+=0 forces it to have size exactly d (its edge mass is its pool size divided by d). Hence each part has two full pools aimed at distinct labels. The 2-regular label graph has no triangles and has seven vertices, so it is C7. The split tight C7 gives equality.

A saturated noncyclic fixture has theta label graph with paths 0–1–2, 0–3–4–2, 0–5–6–2. In each part split into two d-pools, a and b. Take Kdd on 0a–1a, 1b–2a, 3a–4a, 5a–6a. For even d, take any d/2-regular bipartite graphs on the six pairings 0b–3b, 0b–5b, 2b–4b, 2b–6b, 3b–4b, 5b–6b (e.g. cyclic shifts). All actual vertices have degree d. These graphs have actual rainbow paths on four labels and are not covered by the earlier chord certificate: any cycle ordering excludes at least two interfaces of mass ≥1/2 (one incident to each hub; no edge joins the hubs), so b≥1.

Graph-level assembly is a written proof. Lean 4.33.1 trust zero checks the finite integer mask inequality and multiple scalar identities; Python coverage uses graph relabelings and exact arithmetic, not numerical LP outputs. This is not the official all-n Lean theorem, and connected label supports with triangles remain outside this theorem.
