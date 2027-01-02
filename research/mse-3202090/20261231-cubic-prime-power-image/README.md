# Local cubic image lifting: precise scope

This is a theorem about the residue image of the one-variable polynomial F(x)=x³−x. It says nothing about finding a fixed global prime p with F(p)=qᵐ−q, and does not establish absence of an integer solution, coverage of any new q, or equivalence for sieve rules requiring extra constraints or a prescribed local root class. The task-specific consequence applies solely to the bare existential image screen.

## Odd primes ℓ ≥ 5

Let U(ℓ,k) be the units in ℤ/ℓᵏℤ, and let π denote reduction to 𝔽ℓ. For every k ≥ 1,

**F(U(ℓ,k)) = π⁻¹(F(U(ℓ,1))).**

Thus this is equality with the full inverse image, not merely projection onto the smaller image. Every value in the unrestricted image also has a unit preimage: zero occurs at 1, and nonzero values cannot occur at 0.

For a target t already in the mod-ℓ image, choose x=1 if t=0. Otherwise start with a nonzero root x. If F′(x)=0, replace x by the equally good unit y=−2x, since

    F(−2x)−F(x) = −3x·(3x²−1)
    F′(−2x) = 4F′(x)+3.

This supplies a root whose derivative is nonzero in 𝔽ℓ, so the derivative has an inverse d. It does not claim that every mod-ℓ root can be retained. The integer induction takes integer witnesses F(x)−T=ℓu and F′(x)d=1+ℓb for the chosen unit class and inverse. At a lift with modulus c=ℓr it sets y=x−cud and uses exact cubic/derivative expansions to prove F(y)−T is a multiple of ℓc, y≡x mod ℓ, and the same inverse d works for F′(y) mod ℓ. This continues to all powers. Ordinary reduction proves the converse.

## Prime 3

F′(x)=−1 over 𝔽₃, and F(x)≡0 for all x modulo 3, including the unit x=1. Therefore the (unit or unrestricted) image modulo 3ᵏ is exactly the multiples of 3.

## Prime 2, for odd x

The base condition is **mod 8**, not mod 2. F(x) is a multiple of 8 for every odd x. Conversely put x=3+4z and set H(z)=F(3+4z)/8. The exact identities are

    H(z) = 3+13z+18z²+8z³
    H(z) ≡ 1+z mod 2
    H′(z) = 13+36z+24z² ≡ 1 mod 2.

For T divisible by 8 choose the parity of z to hit T/8 mod 2. If H(z)−T/8=2ⁿu, subtract 2ⁿu from z; Taylor expansion and H′(z) odd give a lift mod 2ⁿ⁺¹. Thus for k≥3 exactly the multiples of 8 are reachable from odd x mod 2ᵏ; for smaller k the image is their projection. This last quotient-polynomial lifting argument is a paper step.

For this task q>3, m even, T=qᵐ−q ≡ 1−q mod 24, so the 2/3 base tests recover the existing condition q≡1 mod 24. CRT combines compatible roots for this *bare* image test at different primes without requiring a globally prime p or an exact integer solution. If a sieve also restricts which local root class x may occupy, or couples additional constraints on q and m, this theorem alone need not say the strengthened higher-power test is redundant.

## Evidence and formal scope

- Field core, stock Lean 4.33.1 single-thread stdin: EXIT0 in 4.034945486 s; 3 standard named audits. Exact 1,356 bytes, SHA256 fb907e2fd8946cc7720d08d03ac7280ded7b14c5939e78d208edd5d378c59766. It proves existence of a nonzero simple preimage from an attained value in a field with 2 and 3 nonzero.
- Integer lift core: same stock Lean, EXIT0 in 1.823451329 s; 6 standard named audits, including the 2-adic identities. Exact 2,643 bytes, SHA256 6a0130cf44e0066f1b993fc653c149c9691352594876e2395646abe328628904. It proves the explicit step and full integer tower given the two residue witnesses. The earlier power-one normalization failure and repair are retained.
- The specialization to prime residue fields and the displayed local image/CRT equalities are proved mathematically above; they have not been wired to a new Mathlib ZMod theorem. No remote proof job, new cutoff, finite slot coverage, or official action is involved.
