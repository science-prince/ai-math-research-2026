# Exact square-group spectra at selected intermediate primes

Research-stage supplement to the same Rainbow AP(4) archive, 2026-12-31. The index-two hypothesis remains: after translating the distinguished center, the two merged color pairs on nonzero points are the square/nonsquare cosets. The result below certifies **three individual intermediate primes**, not an interval, and is independent of reflection.

## 1. One real spectrum governs both cosets

Let H be the square subgroup, h=|H|=(p−1)/2, χ the quadratic character, and n=p−1. For t∈H, t≠1, define K(t) as the integer from 0 to 6 counting pairs of positions 0≤i<j≤3 for which

    χ(L_u(t))=χ(L_v(t))=−1,     L_k(t)=(j−k+(k−i)t)/(j−i),

where u,v are the other two positions. Set K(1)=0. A zero value of a linear form contributes nothing. For x,y=xt in the same coset, a third point xL_k(t) is in the **other** coset precisely when χ(L_k(t))=−1, regardless of χ(x). Consequently the exact sum E of the two quadratic products over all ordered split APs is

    E = Σ_{C=A,B} Σ_{x∈C,t∈H} g_C(x) K(t) g_C(xt).

Choosing one representative of either coset identifies it with H and gives the **same** convolution K, regardless of whether −1 is square. An order-reversing map relabels the slot pair (i,j) as (3−j,3−i) and exchanges the two chosen elements x,y. Its ratio becomes t^(-1), and the other two normalized entries are multiplied by t^(-1), which is square. Summing across the six slot pairs proves K(t^(-1))=K(t). Hence the spectrum on H is real, and pairing reciprocal modes is legitimate. No odd-sign or fixed-reflection condition is used.

Let λ be max(0, largest eigenvalue at a **nonprincipal** character of H). The principal eigenvalue is λ₀=Σ_tK(t)≤6h. The total squared imbalances of the two signed pair indicators are at most four, as in the preceding paper. Their total squared ℓ² norms are n, so E≤nλ+24 (the principal contribution is λ₀/h times the sum of the squared imbalances). If τ is the exact number of t∈F_p for which the Legendre signs of t,…,t+6 have one of the four good patterns, with no zero term, the ordered nonzero 7-AP count for those patterns is T=nτ. This is because multiplying by the step either preserves all types or swaps both types, and the four patterns are closed under this swap. The established inequality T≤10R+(5/2)E yields

    20R ≥ (p−1)(2τ−5λ)−120.                                      (1)

This is an exact spectral certificate for any individual prime.

## 2. Rigorous integer dot products

Enumerate powers of a checked generator of H. For each character k compute an upper bound to

    Σ_{j=0}^{h−1} K(g^j) cos(2π k j/h).

No transcendental floating point library value is used. The code verifies a rational bracket of π with denominator 10^18 via the alternating series in Machin's formula π=16 arctan(1/5)−4 arctan(1/239). The tangent double-angle identity gives tan(4 arctan(1/5))=120/119 and tan(4 arctan(1/5)−arctan(1/239))=1 in the relevant first-quadrant range, so the displayed identity applies. Fourteen- and sixteen-degree partial cosine sums bound cos on a folded acute angle, with the sign reversed after folding by reflection. The two angle bounds from π and monotonicity are applied in the safe directions, and each Taylor term is rounded outward using exact BigInt rational operations on scale S=2^24. The sum therefore gives certified integer values U_j≥S cos(2π j/h). Because K≥0, the corresponding weighted dot product is an upper bound. All weighted dot products and mod-index calculations fit the exact integer range below 2^53; the final test of (1) uses BigInt. The large-prime implementation exploits K(g^j)=K(g^(-j)) and the matching equality of modes k and −k; it visits every nontrivial mode up to that exact symmetry, including the even-order half mode.

The raw replay reports τ, the generator, the number of modes, λ_ub numerator on scale 2^24, the maximizing upper-bound mode, the integer gap in (1), and elapsed time per prime. For successful runs an ordered count lower bound is obtained rounding that gap divided by 20·2^24 upward.

| Prime p | τ | upper numerator for λ, denominator 2^24 | Certified ordered, nonzero rainbow AP(4) count |
| --: | --: | --: | --: |
| 65537 | 2044 | 12583143104 | ≥ 1,107,327 |
| 80021 | 2424 | 13666067776 | ≥ 3,101,547 |
| 100003 | 2910 | 14999441172 | ≥ 6,749,220 |

These hold for every almost-equinumerous splitting of the two quadratic cosets (with any allowable center color). At p=50021 this sufficient inequality does not give a positive result. The direct all-mode baseline likewise does not give a positive result on its seventeen selected smaller primes between 421 and 20011. Such failures of the sufficient inequality are **not counterexamples**. The established ranges remain every prime through 419, these three isolated intermediate primes, and every prime ≥316969, all in the index-two subfamily. Unrestricted R3.H2 remains open. No official submission or Lean claim.
