# H2 verified rank and AP library — 2026-12-25

An exact, isolated auxiliary file passed **Lean 4.33.1 with trust=0, threads=1, warnings-as-errors**, 7.569 s, EXIT0, guard clear, peak sampled 3,038,972 KiB. The raw audit lists **15** declarations, each with only `propext`, `Classical.choice`, `Quot.sound`, or none. No oracle or skipped obligations.

* `fib_prime_neighbors`: for each prime p>5, p divides F_(p−1) or F_(p+1), using characteristic-p Frobenius in ZMod[p][w]/(w²−w−1).
* `fib_prime_divisor_index`: if p>5 is prime and p|F_m for m>0, the relevant gcd of m and p±1 gives an explicit divisor r|m with p|F_r and r|p±1. This avoids computing a least rank.
* `fib_new_p_AP`: if q≥7 is prime, a prime p newly occurring in F_(kq) compared with F_k is congruent to ±1 modulo 2q. This part of the earlier paper proof is now a verified theorem; the entire analytic paper is not formalized.
* 178-bound divisor enumeration, divisibility-minimal cover, AP interval cardinality, balanced AP wheel/gcd exclusion, a representative n=29204 four-AP count, and rational-front-to-integer-φ inequality all passed together.

These are reusable, scoped ingredients, not the full registered H2 proof, an official acceptance, or a novelty claim. Correct numeric layers are 15,958 + 10,592 + 454 (see H2-RANK-COUNT-CORRECTION.md); the former 407 cutoff digest is withdrawn. Next integrate normalized plus/minus AP, cofactor stripping, rank support, dyadic counts and the actual finite certificate.
