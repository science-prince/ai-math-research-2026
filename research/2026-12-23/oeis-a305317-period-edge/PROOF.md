# Markoff period records, height statistics, and exact one-sided tangent ripple

**Scope.** Original queue #85, OEIS A305317. This is about the periods attached to **sorted Markoff triples counted separately**, not Markoff–Frobenius uniqueness of their largest values. The Cohn–Christoffel correspondence, the stable norm, and single Farey fan derivatives are classical or already in the cited literature. The new calculations here are the phase-sensitive *uniform* tangent gap, a period-by-height law, and its thin upper-edge count. They are paper proofs. Core.lean checks only the auxiliary discrete and matrix algebra. No official theorem, priority claim, or distinct-largest-value count is asserted.

## 1. Period convention and indexing without uniqueness

For coprime integers 0<p<q, take the lower mechanical word W(p,q) with q letters, whose i-th indicator is floor(ip/q)−floor((i−1)p/q). An A letter has indicator 0, B has 1. Substitute

    A = [[2,1],[1,1]],   B = [[5,2],[2,1]],   M = W(A,B).

The Markoff number at label (p,q) is m=tr(M)/3. More precisely, if the two Farey parents have numbers x,y, the sorted triple has largest member m and smaller members x,y, in either order. The endpoint labels 0/1 and 1/1 represent the two exceptional sorted triples (1,1,1) and (1,1,2); their ordinary CF periods have length 1. Use the Cohn–Christoffel form correspondence (Reutenauer, *Christoffel words and weak Markoff theory*, §§7,10–11) to associate the marked form class to the word. Its ordinary continued fraction has a periodic tail equivalent to the doubled word A→11, B→22. Reversal or cyclic shift does not change its minimal period. The correspondence assigns the class of the triple, not solely the value of m.

Here are the combinatorial and trace details fixing the normalization. If p0/q0<p1/q1 are Farey neighbors with p1 q0−p0 q1=1, their mediant is P/Q=(p0+p1)/(q0+q1). For i≤q0, the difference iP/Q−ip0/q0 is i/(q0Q)≤1/Q<1/q0. Fractions with denominator q0 have fractional part at most 1−1/q0, so their floors agree. For j≤q1, (q0+j)P/Q−p0−jp1/q1=(q1−j)/(q1Q) lies in [0,1/Q], again too small to change the floor. This gives W(P,Q)=W(p0,q0)W(p1,q1). Starting from the two letters, this is the entire Stern–Brocot recursion. Also, integer polynomial Cayley–Hamilton gives tr(D²E)=tr(D)tr(DE)−tr(E) for det(D)=1, and the analogous right identity. The initial traces are (3,6,15), hence divided by 3 they start at (1,2,5) and traverse the Markoff tree by Vieta involutions.

To see why sorted triples can be counted separately with no uniqueness hypothesis, write 1≤x≤y≤z. The other root in z is (x²+y²)/z>0; the quadratic evaluated at y is x²+(2−3x)y²≤0, strictly unless x=y=1. Thus except for the two starting triples, the unique decreasing mutation replaces z by a root strictly below y, with y<z. Replacing x or y instead strictly raises the largest entry, since each such new entry is at least 3z−y>z. The exceptional pair is connected to (1,2,5); equal small entries cannot occur after (1,1,2) because the two forward mutations preserve two distinct preceding values. Descent gives one parent for every triple after the start, and its two forward children differ in the surviving small entry. This identifies the abstract labeled binary tree with sorted triples, even if two vertices had the same largest m.

The doubled word has a genuine digit transition, and all cyclic transitions lie at pair boundaries. Thus any period shift is even (it preserves the parity of a transition); half that shift would be a period shift in W. Minimal period of W divides q and its repetition count divides p, so coprimality forces its minimal period to be q. Consequently the actual ordinary CF period length is 2q. Lemma repeatedCountsPrimitive and the parity step are in the Lean core. This period fact is a consequence of the classical doubled-word coding, not a claim that the coding is new. The inverse map from finite CF coefficients to M is checked on the supplied small/medium triples by exact quadratic CF iteration.

## 2. Period records and a bulk law

Put a=log α with α=(3+√5)/2, and b=log β with β=3+2√2. Write

    H(p,q)=log λmax(M)=arcosh(3m/2),   f(p/q)=H(p,q)/q.

Use the continuous convex Fock function ψ in Sorrentino–Veselov, arXiv:1707.03901, Theorem 1. Their branch starts at 0/1 with m=1 and 1/2 with m=2. The map p/q→p/(q+p) preserves Farey mediants and sends our endpoints to theirs, so f(t)=(1+t) ψ(t/(1+t)). This is a continuous convex perspective on [0,1], with f(0)=a and f(1)=b. Equivalently it is half the stable norm along our affine slice.

Entrywise B≥A. Fix q≥2. Replacing all but one B in any length-q word by A yields trace at least tr(A^(q−1) B) before replacement, because left/right multiplication by nonnegative matrices preserves entrywise order. The one-B word is cyclically equivalent to the word of p=1. The strict inequality for additional replacements follows by the nonzero positive diagonal contribution (every remaining factor has all entries positive). Similarly the unique maximum is at p=q−1. Trace recurrences give

    min m at q = F_(2q+1),   max m at q = Pell_(2q−1).

Here F0=Pell0=0, F1=Pell1=1, Fibonacci recurrence x[n+2]=x[n+1]+x[n], Pell recurrence x[n+2]=2x[n+1]+x[n]. For the minimum the trace recurrence in q is x[q+2]=3x[q+1]−x[q], with x[1]=2,x[2]=5. For the maximum it is x[q+2]=6x[q+1]−x[q], x[1]=1,x[2]=5. Thus the maximum ordinary period among triples with m≤X≥5 is exactly 2 max{q≥2:F_(2q+1)≤X}, attained by the Fibonacci ray at that q. For 1≤X<5 the maximum is 1. The Fibonacci and Pell rays themselves are well known.

For the distribution, sample uniformly the sorted triples with m≤X, setting L=arcosh(3X/2), and let U be ordinary period divided by L. Set I=∫₀¹ f(t)^(-2) dt. Uniformly in real u≥0, the cumulative distribution satisfies

    Pr(U ≤ u) = ∫₀¹ min((u/2)², f(t)^(-2)) dt / I + O(log L/L).

The same argument allows simultaneous slope restriction to any interval [c,d], with numerator integrated from c to d. Indeed the primitive lattice points in (q,p) are precisely the integer labels, and in (q/L,t=p/q) the area element is z dz dt, z=q/L. The scaled domain is the intersection of a convex norm sublevel with a cone and q≤uL/2. Its perimeter and diameter are O(L) uniformly in cuts: for convex bounded planar domains, perimeter is bounded by π times diameter. Counting unit lattice squares that straddle the boundary gives area+O(L+1) for all lattice points (the fixed thickness boundary strip has area O(L+1)). Möbius inversion for gcd gives density 1/ζ(2) with O(L log(2+L)) uniform error: the sum of errors over 1≤d≪L is O(Σ(L/d+1)), and the truncated tail of Σμ(d)/d² contributes O(L). Remove q=0, p=0, p=q and add the two single-period exceptions at cost O(L) or less. For the uncut denominator the leading area is L² I/2. This is a period-marked refinement of the classical norm-ball count, not a new claim for the unmarked count.

## 3. A uniform Farey-sector correction

Fix a rational endpoint t0=p0/q0 of a Farey interval, and its neighbor t1=p1/q1, allowing either side. Let D and E be their Cohn matrices. Every rational strictly inside has unique coprime coefficients k,r>0 with (q,p)=k(q0,p0)+r(q1,p1), because the basis is unimodular. The word for that point is the local Christoffel word in the two letters D,E, by the adjacent-interval recursion of Section 1. This holds on the left as well: order the two endpoints first and then label the dominant letter D. Between successive E letters there are g_i D letters, where g_i is either j=floor(k/r) or j+1, with rθ=k−rj occurrences of the latter and θ={k/r}. For E the upper letter, its positions are ceil(i(k+r)/r), i=1,…,r, so consecutive differences are the two adjacent integers and the gap counts follow. For E the lower letter, complement and reverse the lower mechanical word; the identity floor(i(n−r)/n)=i−ceil(ir/n) gives the same gap rule. There is no endpoint/floor ambiguity at θ=0.

Let λ>1 be the large eigenvalue of D and set A0=log λ. Choose its PF eigenbasis with D=diag(λ,λ^(-1)) and represent E=[[u,v],[w,z]]. This eigenbasis need not preserve positivity automatically. The coefficient u is positive, since it is the PF left eigenvector applied to E times the PF right eigenvector, divided by their positive pairing. For every Farey pair, tr([D,E])=−2: it holds for the two initial matrices, the pair operations (D,E)→(D,DE) and (DE,E) preserve commutator trace, and reversal inverts the commutator up to conjugacy. In the diagonal basis the formula is

    tr([D,E]) = 2 − (λ−λ^(-1))² v w.

Hence v w=4/(λ−λ^(-1))²>0. Change the sign of the second eigenvector if necessary so v,w>0; then z=(1+vw)/u>0 by det(E)=1. Define η=vw/u²>0. The invariant projection formula is u=(tr(DE)−λ^(-1)tr(E))/(λ−λ^(-1)). The first-order support values are the prior single-fan calculations; the following uniform remainder also works when r is unbounded.

Cyclically cut the matrix product into D^g_i E and divide each block by λ^g_i. The resulting blocks are [[u,v],[ρ_i w,ρ_i z]] with ρ_i=λ^(−2 g_i)>0. Use column action, indexing in the order of application (reverse the list of blocks if needed). Propagating the positive PF eigenvector of the product gives cyclic ratios s_i of the second to first coordinates. They satisfy

    s_i = ρ_i (w+z s_(i−1))/(u+v s_(i−1)).
    (w+z s)/(u+v s) = w/u + s/(u(u+v s)).

For any s≥0, this fraction lies in [w/u,z/v], by the determinant identity. Thus s_i=(w/u)ρ_i+O(ρ_i ρ_(i−1)), with a constant depending only on the fixed pair D,E. The PF multiplier of the product is the product of u+v s_(i−1). In particular H>k A0+r log u, strictly for every k,r>0; and using log(1+y)=y+O(y²) uniformly as max ρ_i→0 gives

    H − k A0 − r log u
      = η Σ_i ρ_i [ 1 + O(max_i ρ_i) ].                    (1)

Indeed the sum of the per-block errors is O(Σ_i(ρ_i²+ρ_iρ_(i−1)))=O((max ρ_i)Σ_iρ_i), not an error quadratic in r. This works for one block too, using its own cyclic ratio, so no trace-versus-eigenvalue convention enters the correction. This also proves the exact non-asymptotic product brackets checked in replay.py: for multiplier λPF of the normalized product,

    u^r Π_i(1+ηρ_i) ≤ λPF
      ≤ u^r Π_i(1+ηρ_i+(z/u³)ρ_iρ_(i−1)).

### Precise oscillatory coefficient, all real slopes too

Write x=|t−t0| towards t1, x>0. Unimodularity gives x=r/(q q0) and k/r=1/(q0² x)−q1/q0. Let

    T(x) = A0/q0 + q0 x (log u − (q1/q0) A0),
    K = 2 A0/q0²,  C = η q0 λ^(2q1/q0),
    Φ(θ) = λ^(2θ) (1−θ+θ λ^(−2)) for 0≤θ≤1, extended 1-periodically.

Since Φ(0)=Φ(1)=1, the extension is continuous (though not differentiable at the joins); Φ(1/2)=(λ+λ^(-1))/2>1. Sum the balanced gaps in (1), divide by q, and obtain the sharp formula

    f(t) − T(x)
      = C x e^(−K/x) Φ({1/(q0² x)−q1/q0}) (1+O(e^(−K/x))).       (2)

The constant is uniform as x→0 along that side. Continuity of f and the periodic factor extends the same relative-error inequality to all real t, by rational approximation for each fixed positive x. Thus T is the one-sided tangent, despite the strictly positive deviation, and the deviation has a genuine bounded periodic modulation in *reciprocal slope distance*, not in the logarithm of that distance. To verify neighbor independence, replacing the same-side Farey neighbor by one differing by n(q0,p0) shifts q1/q0 by integer n. In the closer direction n≥0 (or reverse the comparison), the new word comes from the fan D^n E or E D^n, and u becomes λ^n u, while η becomes λ^(−2n)η since the off-diagonal product is unchanged. Both C and T then agree, and the fractional phase is unaltered. The argument requires a fixed rational base and side; there is no uniformity over all rational bases.

## 4. Longest-period edge, macroscopic and thin

At t0=0, q0=q1=1, D=A,E=B. Here u=3+6/√5 and d=log(u/α), with 0<d<a (equivalently α<u<α², by direct comparison). Section 3 implies f(t)=a+dt+O(t e^(−2a/t)) at 0, and f(t)>a+dt for rational 0<t<1 by the strict multiplier; convexity and the positive right derivative imply f is strictly increasing. Therefore the limiting law of Section 2 has density

    g(u') = (u'/(2I)) · length{t∈[0,1]: (u'/2) f(t)<1}

for 0<u'<2/a (boundary conventions make no difference). In particular for the limiting distribution,

    Pr(U ≥ 2/a−ε) ~ a ε²/(4 d I)       as ε↓0.

Indeed t* satisfying f(t*)=2/(2/a−ε) has t*~a²ε/(2d), so the density at u'=2/a−ε is asymptotic to aε/(2dI); integrate in ε. This is an edge property of the limiting law, not a claim that the macroscopic error suffices for shrinking ε.

There is also a discrete thin-window result. For any real J=J(L) such that J→∞ and J/L→0, count triples with H≤L and q≥L/a−J. Then their number is

    3a/(π² d) · J² + O(J log(2+J) + J² exp(−c L/J))              (3)

for some fixed c>0, independently of the position of L/a relative to the integers. All sufficiently large L in this regime are included. The necessary inequalities in this band are q<L/a and dp<L−a q, by the supporting line. Thus p=O(J), q~L/a. Formula (1) bounds the nonnegative gap H−a q−dp by C J exp(−cL/J) uniformly in the triangle. Write Δ=C J exp(−cL/J). The triangle cut at a q+d p≤L−Δ is certainly included, and the one cut at a q+d p≤L is an upper bound. Their areas differ by O(JΔ); the larger area is (a/(2d))J². In each translated triangle the unit-square lattice error is O(J+1) independently of translation, because its diameter is O(J). Since p≥1 and p=O(J), Möbius inversion needs only d'≪J; the same area/perimeter argument for the dilated-down translated domains gives primitive discrepancy O(J log(2+J)), robust to an arbitrary large horizontal offset. Inserting density 6/π² proves (3). This independent shrinking-window estimate reflects the high-period corner.

For fixed-width bands the staircase is arithmetic rather than a continuous law. Write Q=floor(L/a), R=L−aQ. At q=Q−j with fixed j≥0, only p with dp<R+aj and gcd(p,Q−j)=1 can enter. If R+aj−dp is uniformly positively separated from 0 for one such p, that p enters eventually. In the exponentially narrow transition layer use the actual positive correction (1), with g_i the two adjacent gap sizes of q−p divided by p. This resolves the threshold location with a uniform relative error on the correction, but not any unproved uniqueness conclusion. At q=Q, 0≤R<a<2d (the latter follows from u²>α³), so only p=1 is possible; the exact Fibonacci height gives the transition there for every Q≥2.

## 5. Verification boundary

The finite code uses only exact integers and quadratic fields. It compares canonical floor words and Vieta labels, extracts the actual CF period by exact integer quadratic recurrence, checks unimodular substitution and gap counts, brackets real PF multipliers by polynomial signs without floating point, confirms phase shifts algebraically, and cross-checks Möbius sums in translated thin triangles. The general convergence, convex continuous bridge, and count are paper proofs. Existing register proposals ask Markoff–Frobenius uniqueness instead; it is not resolved or assumed by this packet.
