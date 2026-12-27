# Second 24-of-25 sibling and full 4×6 core at t=305/127

This extends the first Near305 witness, not the solution of the original 5×5 problem. Use the same A as Near305 and all six columns of B below. Both are sorted strictly increasing and nonnegative.

A: 0, 70221547596375, 218508790732375, 2492797287180375, 2822376761601111
B: 12753790850025, 50520749762025, 81502707573225, 327520049175225, 3346085095076025, 4230529017695289

Exact square roots where present (an asterisk marks a true non-square):
3571245 7107795 9027885 18097515 57845355 65042517
9109080 10988280 12317640 19943460 58449180 65580108
15207320 16402120 17320840 23367260 59704220 66701108
50055480 50431320 50737560 53106660 76412580 81995892
53245944 * 53887656 * 78539556 83981580

The first four rows give a complete 4×6. The fifth row hits four shared columns, missing at zero-based indices one and three; their values 2872897511363136 and 3149896810776336 are both 5 modulo 7. Delete either missing column to get one of two different 24-of-25 arrays. Each has primitive square-root gcd 1. The two affine/transpose invariants differ from one another and from both 2019 posted Oleg567 examples. This comparison is exact but not a worldwide priority claim. The added column is B polynomial label 3 at the same parameter and same normalization; the second sibling thus also lies in the 55 catalogue but its generic deficit is four, not three.

Fixed 4×4 core repair: delete fifth A and the one bad B from the first near witness, then enumerate exact rational extensions whose square roots have reduced denominator d≤8192. The roots of two sums with integral label difference Δ have a common reduced denominator d and satisfy (n1-n0)(n1+n0)=d² Δ. Positive factor pairs of identical parity give all candidates (with gcd(n0,d)=1); every other square condition is checked by integer isqrt. This produced exactly one distinct potential extra row and two distinct potential extra columns (the two 24/25 siblings), after 69,461,280 + 33,427,936 positive-divisor checks, not 25/25. Independently, each fixed-five-side search returned only its four already compatible coordinates.

Original Near305 fixed-polynomial perturbation: the three exact missing polynomials have square multipliers (4/35)^2, (2/7)^2, (2/35)^2 and integer coefficients [[99856,2063024,15005436,45237524,48567481],[43681,510746,2250141,4348676,3085156],[611601,8794554,45678681,102355104,85109376]] (high degree first). The third is 14 modulo 19 at t=305/127≡3, so p-adic perturbation remaining in t≡3 cannot repair it. On each quartic curve separately, a signed rational secant with one matched tangent contact, or a triple tangent, maps known rational points to other rational points; every new t is checked against all three quartics. Starting from finite seeds of height ≤256 and known exact points, two rounds checked 5,630 distinct rational parameters (including some far beyond height 4096): 16 hit exactly two quartics, and only -257/67 and -86/31 hit all three, both label-colliding. This experiment is not an exhaustive rational point classification.

Lean 4.33.1 -M2300 --stdin EXIT0 wall 5.181s. Eleven audited declarations, only propext/Quot.sound where any axioms. Exact source 3897 bytes SHA256 1e5bab72db05a081325cae85198f9bb6734b024d1885bf79aa432ed8f61a4e14.

### Wider final repair check across all six columns

A row matching any five of the six columns must hit both members of at least one of two disjoint anchor pairs. Choose column indices (2,3) and (0,1), and enumerate exactly the same positive difference-of-square factorization for d=1..8192 for both pairs. There were 112,571,760 divisor-pair occurrences and 13,791,936 primitive pair occurrences (duplicates possible across anchor pairs); only the four already-known A values matched at least five columns. This proves no new replacement in this rational denominator range for any choice of five of these six columns. It does not exclude unbounded denominators, a different common core, or a different family.

Root independent strict Lean replay EXIT 0, 11/11, 6.6306 s; see strict-result.json and strict.log. Root also independently checked 30 integers. Bounded repair counts are agent-computed, not full Lean coverage.
