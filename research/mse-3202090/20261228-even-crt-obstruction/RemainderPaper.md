# Small explicit large-base cutoff for the cubic branch

Consider integers p>q≥3 with p³−p=q^m−q, m≥14, 3∤m, such that q divides e p−1 for e∈{−1,1}. This last hypothesis holds for distinct prime p,q: modulo q the equation says q|p(p−1)(p+1), and q∤p. The argument works for either parity of m. For the registered leaf only the remaining even m is of interest, as the previously audited odd-m branch is separately known. Claim: **q<(2m)^3**. This is polynomial in m, not a constant bound in q and not a proof of the whole leaf.

## 1. An explicit polynomial remainder

In Z[X,Y] divide (Y−1)^m by the monic Y-polynomial Y³−Y+X, and write the remainder R_m(X,Y)=sum_{j=0}² sum_i c_{ij} X^iY^j. Equivalently start (B,A,C)=(1,0,0) and iterate
    (B,A,C) ↦ (−B−XC, B−A+C, A−C).
Indeed Y³=Y−X in this ring. With x=e q, y=e p, one has y³−y+x=e q^m and q|y−1. Hence q^m divides R_m(x,y), since it divides both (y−1)^m and the evaluated modulus polynomial.

## 2. Coefficients and the dominant term

Reduce a binomial monomial Y^k by rewriting Y^n as Y^(n−2)−XY^(n−3) for n≥3. To reach X^iY^j there must be exactly i steps that subtract 3 and some a≥0 steps that subtract 2, with k=3i+2a+j. The sign is (−1)^i; multiplying the initial coefficient of (Y−1)^m gives (−1)^(m−k+i)=(−1)^(m−j). Thus no cancellation occurs in a fixed Y-row and X-degree. If r=m−3i−j≥0, the number of contributing paths for a is at most binom(i+a,a) and the original magnitude is binom(m,r−2a). Since i+a≤m, their product is ≤m^(r−a). Summing the geometric bound over a gives
    |c_ij| ≤ (m/(m−1)) m^r ≤ (14/13)m^r.
No term can have r<0.

Let i₀=floor((m−2)/3), r₀=m−3i₀−2. Under 3∤m, r₀=0 or 2. The monomial of largest weight w=3i+mj is at (i₀,2), with w*=3m−2−r₀, because for j≤1 all weights are at most 2m−1. Write c=|c_{i₀,2}|. If r₀=0 there is one contributing path (k=m, a=0), so c=1. If r₀=2, the cases a=0,1 give c=binom(m,2)+(i₀+1); in the latter case the order of the single 2-step among i₀ 3-steps is unrestricted because the terminal degree is 2, and all earlier degrees permit a final decrement of 2 or 3. Therefore m^r₀/c ≤ 28/13 in either case.

## 3. Archimedean dominance and size

Set t=q^(1/3), T=2m, and suppose t≥T. The equation and p>q give p³>q^m, so p>t^m. Also p≤p³−p=q^m−q<q^m since p≥3; hence p³<2q^m. If (i,j) is not the leader, the ratio of its magnitude at (x,y) to the leading magnitude c q^i₀ p² is at most (|c_ij|/c)t^(w−w*). This follows from p^(j−2)≤t^(m(j−2)) for j≤2. All exponents w−w* are negative, so it suffices to bound the tail at t=T.

For the j=2 row, each lower r is r₀+3d for d≥1; the tail ratio is bounded by (14/13)(m^r₀/c) sum_{d≥1}2^(−3d) ≤ (14/13)(28/13)/7. For the lower rows j=0,1, the exponent w−w* equals r₀−r−(2−j)(m−1). Bound the sum in r independently by sum_{r≥0}2^(−r)=2, and use (2m)^r₀/c≤4*(28/13). Their combined ratio is at most (14/13)*2*4*(28/13)*(T^(−(m−1))+T^(−2(m−1))). For m≥14 this is already at most (14/13)*4*4*(28/13)/28² by bounding both powers by 1/28². The sum of these two displayed rational upper bounds is less than 1/2 (indeed approximately 0.378). Thus R_m(x,y)≠0, with magnitude less than twice its leading magnitude.

Finally c≤(14/13)m^r₀ implies 4c≤T^(2+r₀) for both r₀=0 and 2. Cubing twice the leading magnitude and using p³<2q^m gives (2c q^i₀ p²)³ < 32 c³ q^w* ≤ (4c)³ q^w* ≤ q^(3m). The last step uses t≥T and 3m−w*=2+r₀. Therefore 0<|R_m(x,y)|<q^m, contradicting the divisibility in §1.

## 4. Unconditional finite-range consequence and validation boundary

The prior unrestricted-exponent modular coverage of all odd prime bases q≤10^9 (2026-12-13 exact independent runs, not the separate order-52 fixed exponent evidence) excludes the cubic branch on that q range except (p,q,m)=(13,3,7). It checks every positive m representative in the retained classes 2,4,5 mod6 by nested period lifting, with no exponent bound; see its accompanying Cover README and original root replay log. Since (2m)^3≤10^9 for m≤500, the new polynomial certificate and the prior finite base cover together exclude every admissible m≥14 up to 500. This is a new union-of-ranges argument, not a rerun of the old 50,847,533-base census and not a new independently certified Lean proof of that exhaustive call. An optional separate exact per-m verification checks stronger cutoffs by evaluating the integer coefficient rows directly at T=1000. Positive candidates beyond the proven m range are not excluded by this paper.

This new argument is distinct from the previous Q≤2^24000 constant-in-m paper and from 52-term Padé coefficients. No new global or official verifier claim. The source and finite exact Python checks support this restricted paper result. Known original question and official exact reduction: https://math.stackexchange.com/questions/3202090 and https://lefttosolve.com/p/mse-3202090.R1.H2.R3.H1 .
