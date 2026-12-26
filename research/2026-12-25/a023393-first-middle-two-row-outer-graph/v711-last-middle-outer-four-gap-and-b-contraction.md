# V711: contract the last middle box via the missing outer four-gap inequality

Only residual middle box RRLRRLR is considered. Here the first and fourth medium landmarks C,D occupy ordinary outer gaps (O₀,O₁) and (O₅,O₆), and both medium radii lie in [3162,3183] thousandths. With ordered phases, the route C→O₁→O₂→O₃→O₄→O₅→D gives
`θ_D−θ_C ≥ γ_C+4δ+γ_D.`
Indeed the four intermediate adjacent outer steps have length at least δ, and the first and last edges have their own outer buffers.

Low b lies before C or after D. If before, θ_C−θ_b≥η(b,C) and θ_D−θ_b≤P−η(D,b). If after, θ_b−θ_D≥η(D,b) and θ_b−θ_C≤P−η(b,C). In either case subtraction gives P+θ_C−θ_D≥η(b,C)+η(D,b). Summing the two bounds proves the new exact inequality
`[γ_C+η(b,C)]+[γ_D+η(b,D)]+4δ ≤ P.`
It applies to both seam offsets and both shapes, independent of a,r₂,r₃,H. The eight-edge word is `C,O₁,O₂,O₃,O₄,O₅,D,b`, with exactly one backwards edge in each seam; this is the local full-graph alternative found by V710.

For every permitted b∈[1627,1663] and r∈[3162,3183] the derivative ∂Q(b,r)/∂b=(b²−r²+4,000,000)/(2b²r) is strictly negative (the interval endpoints certify the sign). Hence η(b,r) is nondecreasing in b. Fix an integer threshold b₀ in that range. The score G(r)=γ_r+η(b₀,r) is concave in log r throughout the interval because each angle is stable: R−3162<2000 and 3183−b₀<2000; cosine arguments lie in [0,1]. At both endpoints exact lower angle ticks check whether
`2 min(G(3162),G(3183))+4δ > P.`
If true, log concavity gives the same strict lower bound for every C,D ordered pair in their full ranges (both independent terms bounded by the same endpoint minimum), and monotonicity proves every b≥b₀ impossible in the true chart. This is a necessary upper contraction, across the full high and low domain, not merely the two points of V710.

We may replace the old upper b by b₀ in a closed relaxation. The exact antipodal acute constraint p+q≥4,000,000, p=a²,q=b², then raises the actual lower range for a. Rebuild the exact low Pareto endpoints with this new b cap. The new score can also be included as a thirteenth fixed route, using the same stable-angle/ordered/low-boundary arguments: it is nondecreasing and concave in low square b² on these rails, and no internal r₂/r₃ or r₄/r₅ angle enters the score. Verify any claimed remainder certificate on the entire contracted domain, with the former b≥b₀ exclusion explicitly included. The b contraction alone does not close an original mode.
