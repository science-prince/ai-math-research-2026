# MO-141744.R2 · An adaptive complementary-divisor test

**Status:** local, checked necessary conditions for the R2.H2 triangle problem. NOT a proof of H2, a solution or disproof of perfect cuboids, an official checker run, a submission, or a priority claim. No online services or changes to the earlier R2 candidate are needed for this certificate.

Let G be the gcd of d,e,f, Z the gcd of their complementary divisors of X², and g = gcd(X,GZ). Put s = X/g, L = lcm(d/G,e/G,f/G) and Δ = (d²+e²)(d²−f²)(e²−f²). A putative triangle subject to the exact assumptions in Scope.lean forces

    s ≥ 17,  80g²+d²<X²,   s² | L,   X² < L³,
    Δ = J²,   J/(d e f) = (X²+f²−d²−e²)/X²,   reduced denominator = s².

In particular the denominator of the square-root ratio must be a perfect square at least 289. The odd scales from 1 through 15 are excluded for all X. More generally, write X²+f²−d²−e²=16g²k. Then either 5 divides k or k has a prime divisor 13 or 17 mod 20. In particular k≥5; if 5 divides s then k≥26. A further mod-3 test forces a prime 5 mod 12 under the precise hypotheses in Argument.md. In contrast to a fixed residue screen, this exact divisor-dependent criterion discards both previously constructed families that evade finite precision; these are two distinct separation statements, not a single witness with both properties. See Argument.md.

A further global test (§11) restricts the normalized product DE to 4u²v² times a fourth power, with u|k² and v²|s⁸(s²−16k)(s²+16k). The explicit parameters (s,k,F,H)=(17,15,1,1) pass the separate two-form square test but fail this more restrictive product condition. They are not claimed to be a triangle.

## Verification

Lean **4.33.1** and its matching leanchecker are sufficient (Lean core, no Mathlib or external package downloads). Extract, change into the directory with verify.sh, and run:

    sha256sum -c SHA256SUMS
    bash verify.sh

The script runs 54 standalone module compilations with autoImplicit and relaxedAutoImplicit off, warnings as errors, and then leanchecker -v on each module. The checked full-replay.log combines the successive batches of 31, 4, 4, 12 and 3 modules in dependency order. In the final two batches some entries use saved strict compiler output followed by a fresh independent replay of the matching compiled module. Strict compilation and independent kernel replay each passed for all 54. This archive deliberately contains no machine-dependent object files; verify.sh checks all sources from scratch. Axiom reports from #print axioms list no dependencies beyond propext, Classical.choice, Quot.sound. The finite residue arguments use kernel decision procedures, not a native evaluation oracle.

## Reading guide

* Scope.lean: exact copied R2 H2 proposition and definitional equality to Shape32.H2. Candidate SHA-256 163b25d1a0d9ed143e231e16bf31f695caf583221ce23b67ab6eb0d1e1ebb8fa. The first 22 modules (Aspect through Joint) are unchanged dependencies from the prior finite-modulus certificate.
* Defect, Blocks, Adaptive, Margin, Period: defect, coprime common blocks, square divisibility, necessary profile and normalized lcm.
* Primal, Reduced, Discriminant: primitive paired triples force no extra cancellation; exact square root and its denominator.
* Separation: Scale32.squareSeparation and modularSeparation. No reliance on empirical examples.
* Ternary, Five: complementary mod-3 test and the intermediate scale-five profile.
* SquareFive, Seven: rational-square obstruction at scale five.
* Split32, Content32: general two-form test, the further square for the difference d²−e², and the common content bound.
* LocalMod, Nine: eliminate scale seven; Scale32.strongDenominator gives the intermediate lower bound 81.
* Plus32, UnitFive, OtherPrimes, Eleven: third square from d+e, general mod-3 and mod-5 restrictions on content, elimination of scale nine; Scale32.refinedDenominator gives the intermediate lower bound 121.
* Class32, PrimeDescent, PrimeContent: self-contained descent excluding inert prime factors and two prime-class restrictions.
* SingularFive, ForcedFive, Universal32: remove the 5∤s limitation; Scale32.filtered and Scale32.filteredAudit give an unrestricted prime-factor filter and residual equivalence.
* Box32, Seventeen: after the prime-factor filter, certify the three remaining residue tables for s=11,13 and use k≥26 at s=15. Scale32.finalDenominator and Scale32.finalAudit give the final lower bound 289 and the residual equivalence; they do not prove impossibility for all residual candidates.
* Quartic32, Canonical4, QuarticExample: factorization, support of the square coefficient, transfer to the canonical normalized variables, and the explicit arithmetic separation. The terminal residual equivalence is Scale32.quarticAudit.

