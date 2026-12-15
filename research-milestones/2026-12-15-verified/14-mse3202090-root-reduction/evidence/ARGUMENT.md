# MSE 3202090: independent root reduction

Problem: for odd primes p>q and n,m>1, characterize p^n−p=q^m−q. The registered root asks for the implication to (13,3,3,7), in that order. Reference: https://math.stackexchange.com/questions/3202090, https://lefttosolve.com/p/mse-3202090. The previous R1 by marcusbuffett uses non-Wieferich and exponent restrictions. The proposed R2 is independent and does not import R1. The cubic identity is adapted from our earlier odd14/OddCubic.lean; this version links it to the root hypotheses and supplies a kernel proof for the quartic and quintic exclusions.

Write p^n=q^m+(p−q); strict growth gives n<m. If m=2d+1 then t=q^d satisfies p | (t−1)(t+1), hence t=ph+e, e=±1. The case n=2 fails from p≤t+1 and p²>qt². For n=3 the identity pj=1+2eqh with j=p−qh² gives (pj−1)²=4q(p−j), so j=±1 and p=4q±1. Since q²|t, q divides 9; the only surviving tuple is the expected one.

For n=4 or 5 put r=p^(n−4), k=p²r−qh², x=p−2q, D=k²−4qr. Expanding gives Dp²=2kx−1. D is odd and congruent to 5 modulo 8, whence d'=|D|≥3. Put P=p², U=x², V=qr. One has U≤P and 2UV≤P². For n=4 this uses 2q≤p². For n=5, q^7<p^5 implies 3q≤2p; if q≤p/2 then 2qr≤p², and in the complementary interval 2x²≤p². Squaring the displayed identity gives (DP+1)²=4U(D+4V), or

0 = (d'−3)P((d'+3)P−2) + P(P−6) + 8(P²−2UV)
    + 2(d'+D)(P−U) + 2(d'−D)U + 1,

an impossibility by nonnegativity. These exclusions hold for all odd m, without a numerical cutoff.

For odd m and n≥6, t is recovered as floor(sqrt(floor(p^n/q))). H1 requires a prime factor of t other than q whenever the narrowed constraints and exact equation hold. Since t=q^d would contradict this, no search over m remains. Conversely any such t with all prime factors equal to q and q³|t would itself give a solution.

If m=2d then n must be odd by the square gap. Reducing modulo 8 gives q=1 mod 8; t=q^d is floor(sqrt(p^n)), and q=p−(p^n−t²). H2 requires a prime divisor of t distinct from this recovered q, tested only on p and s where n=2s+1. Both H1 and H2 are residual open assertions. The reduction proves neither and is not a solution of the original problem.

Local model: evidence/Core.lean substitutes Init for unavailable Mathlib imports, the standard divisor characterization of natural primes for Nat.Prime, Odd's standard definition and an explicit spelling of the root proposition. Euclid's lemma and divisibility of powers are proved internally. The namespace through main is identical modulo one blank line and that target spelling. Strict Lean 4.33.1, -j1 -DwarningAsError=true, no implicit variables, standard three axioms only (see Core.log). The formal candidate separately passes the official static --code test; original checker and guard remain mandatory.
