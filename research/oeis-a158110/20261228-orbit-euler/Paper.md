# A158110: orbit proof of the Euler exponents and a quadratic certificate

Scope: Wider original queue #105, `OeisA158110.a_2`, in the form of an independent mathematical stage. The exact shortening target is the fixed coefficient 130. The full integrality theorem is already known. No shortening candidate clears the official 277 → at most 257 character threshold with actual verification, and neither this note nor its core-only Lean files is an official submission.

Source verification. The [OEIS entry](https://oeis.org/A158110) has offset 0 and
`exp(∑_{n≥1} 2^(n^3) x^n/n) = 1 + 2x + 130x² + 44739500x³ + …`.
The pinned Formal Conjectures declaration defines the same rational series by composition with the formal exponential, uses zero constant term for the inner series, and asks for `a 2 = 130`. Both directions are literal coefficient extraction; n = 0 gives 1 and is not the quadratic target. Sela Fried's [Theorem 43](https://arxiv.org/html/2607.24832v1#S3.SS3) proves the already-known integrality result for all q,m via arithmetic divisibility. Below is a separate orbit argument and a finer analysis of the contribution in degree two. No claim of novelty in the literature, nor of a new solution to Hanna's conjecture.

## 1. A rectangular-period orbit proof

Take q,m ≥ 0 and n ≥ 1. Let the translation group be G_n = (Z/nZ)^m and let a coloring be a function G_n → {0,…,q−1}. There are A_n = q^(n^m) colorings. Equivalently they are colorings of Z^m fixed by every translation in n Z^m. This includes m = 0 (the domain has one element). For q = 0 there are no colorings.

For any such coloring c, its full group of integral translation periods L_c contains n Z^m. The **least common rectangular period** d of c is the least positive integer with d Z^m ⊆ L_c. In other words, d is the exponent of the finite abelian group Z^m/L_c. Since n annihilates that quotient, d divides n. Thus c of exact period d descends uniquely to a coloring G_d → {0,…,q−1}; pullback along reduction modulo d preserves exact period. If P_d denotes the number of colorings with exact period d, then:
`A_n = ∑_{d|n} P_d`.

Let c now have exact period d in G_d. Its translation stabilizer is L_c/d Z^m. It has orbit size |G_d/(L_c/d Z^m)| = |Z^m/L_c|. Each element order of the quotient divides its finite group order (Lagrange), and the least common multiple of its element orders is d. Therefore every orbit of exact period d has size divisible by d. Translation preserves the exact period, so P_d is a sum of these orbit sizes and B_d = P_d/d is a nonnegative integer. This is not a diagonal one-generator rotation; using the full translation group and its quotient exponent is essential.

Now in the formal rational power-series ring,
`∏_{d≥1}(1−x^d)^(−B_d) = exp(∑_{n≥1} A_n x^n/n)`.
The product is coefficientwise well-defined, and equality follows by formal log: its x^n coefficient is `(∑_{d|n} d B_d)/n = A_n/n`. Each factor has nonnegative integer coefficients (and the B_d=0 factor is 1). This proves nonnegative integral coefficients and the stronger interpretation of the Euler exponents B_d as a weighted translation-orbit count: each orbit contributes its size divided by d. The argument generalizes to any Z^m action with finite n Z^m-fixed-point sets for all positive n, by the same partition into exact annihilator exponents. It gives no new assertion of conjecture status.

## 2. The quadratic and cubic coefficients

For n = 1 or n prime, P_1=A_1=q and P_n=A_n−q. For q=2,m=3:
`B_1 = 2, B_2 = (2^8−2)/2 = 127, B_3 = (2^27−2)/3 = 44,739,242`.
The factors for d>2 cannot affect x². Hence
`[x²] (1−x)^−2(1−x²)^−127 = 3 + 127 = 130`.
The two terms have a distinct combinatorial meaning: the degree-2 choice from the two colors in degree 1, and the total, orbit-weighted contribution from colorings with period 2. The same reasoning gives `[x³] = 4 + 2·127 + 44,739,242 = 44,739,500`.
The original substitution also gives the independent direct quadratic check `2^8/2 + 2²/2 = 128+2`.

## 3. Exactly how the cube orbits contribute

In G_2 ≅ F₂³, translation stabilizers are linear subspaces. There are seven lines and seven planes. Exactly q colorings are invariant under every translation. For each plane, the number of colorings with exactly that stabilizer is `q²−q`. For each line, the quotient is F₂²: exclude its constant colorings and its three nonzero plane-stabilizer classes to get `q⁴−q−3(q²−q) = q⁴−3q²+2q`. The rest have trivial stabilizer. The number of points belonging to orbit size 1, 2, 4, 8 is therefore:
- q;
- `7(q²−q)`;
- `7(q⁴−3q²+2q)`;
- `q⁸−7q⁴+14q²−8q`.

For q=2 these are 2,14,56,184 masks, giving 2,7,14,23 orbits. The weighted period-two exponent is `7 + 2·14 + 4·23 = 127`, not the unweighted number 44 of nonconstant orbits. For G_2 ≅ F₂^m, the same subspace recursion is `q^(2^d) = ∑_{j=0}^d [d choose j]_2 P_j^*(q)`, where P_j^* counts colorings of F₂^j with trivial stabilizer (not the earlier rectangular-period P_j). Therefore quotient dimension d contributes `[m choose d]_2 P_d^*(q)/2^d` orbits. This disaggregates the Euler exponent beyond the bare divisibility of q^(2^m)−q.

## 4. What is formally verified and what is not

Lean 4.33.1 core-only files independently check a general finite equivalence-class divisibility lemma on lists, the action composition for xor translations, direct and packed evaluation of all eight output bits of all 256 masks under all eight 3-cube translations, the orbit size counts, the weighted exponent and the exact low-degree arithmetic. The separate symbolic file checks divisibility of the three orbit-count polynomials by 2, 4 and 8 for every integer q. The Python replay enumerates coordinate tuple translations independently and cross-checks the first 13 coefficients for all 25 pairs (q,m) in [0,4]² by an integer Euler product against the rational differential recurrence.

The passage from rectangular periods to Euler products is a complete paper argument, not a kernel proof on the official Mathlib types. The original goal and baseline are unchanged. The general Hanna result is not separately offered at the checked exact site ID, so this is not an unrequested replacement target and no official acceptance is implied.
