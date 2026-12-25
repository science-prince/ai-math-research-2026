# Signed chord lower bound through the low-to-middle contact kink (V724)

This additional analytic tool is for exact A023393 low/medium angular certificates, not yet a proof of any residual box. It fixes the prior need to discard a low-to-middle angle whenever the radius gap can cross 2. It is distinct from finding a new graph walk or taking more box subdivisions.

Let positive radii a≤r lie in their box (units disk radius 1), d=r−a, d₀=max(0,L_r−U_a), M=U_a U_r, and suppose 0≤d₀<2. On d∈[d₀,2], write the cosine cap
`Q(a,r)=1−(4−d²)/(2ar) ≤ q⁺(d)=1−(4−d²)/(2M)`.
The inequality follows from ar≤M and 4−d²≥0. If q⁺(d₀)≥0, then q⁺ is convex on this interval with all values in [0,1]; hence acos(q⁺(d)) is concave because acos is concave nonincreasing there. Its endpoint at d=2 is zero. For any fixed certified nonnegative lower endpoint β≤acos(q⁺(d₀)), the chord gives
`η(a,r) ≥ β (2−d)/(2−d₀)` for d≤2,
where η=acos(min(1,Q)) on the feasible nonnegative range. For d≥2 the same right side is nonpositive and η≥0, so **one signed lower formula holds on the whole box, including across the kink**. The β selected from the exact rational degree-14 cosine bound is a certified lower, so rounding it down does not hurt the proof on d≤2, and either sign is still fine on d≥2.

Set P=a², u=log r. The function `β/(2−d₀) · (2+sqrt(P)−exp(u))` is jointly concave in (P,u) on positive square/log coordinates, because sqrt is concave and -exp concave. It is not a pointwise maximum with zero. Thus it can replace a frozen low–medium edge in a **fixed** cycle or a nonnegative weighted combination and keep exactly the V718 ordered-medium block and low-acute polygon arguments intact. At rational square vertices approximate sqrt(P) from below using an integer square root enclosure, then multiply and floor the resulting (possibly negative) score. Always floor negative values down, never truncate toward zero. In thousandths, replace 2 by 2000 and 4 by 4,000,000 in these formulas.

For proof search the alternative plain flat edge remains available. A certificate must make one common immutable choice of bound per edge across all vertices (or use a fixed nonnegative mixture of such whole recipes), so different best choices at different vertices are only a discovery guide. Where d₀≥2 or q⁺(d₀)<0, use the established constant lower instead. No phase conclusions from this lemma alone; applicable only with genuine original angle/phase constraints and the stated radii. No run has used this formula as of this note.
