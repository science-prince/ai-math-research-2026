# A033188 first-successor exact dichotomy

Let p>2 be an odd prime and q its immediate successor. Write g=q-p and D=(p-1)#, so q is odd, g is even, q does not divide D, and Bertrand's postulate gives q<2p, equivalently 2g<q. The following argument in fact applies to any odd prime q between p and 2p, not only the first one, and only uses that D is a unit modulo q. For one tested q, call j in [1,p-1] a failure if some s in [1,g] satisfies sDj=p mod q. Then:

**All j succeed at this single q if and only if g=2 and D=1 mod q.** In particular every non-twin successor leaves at least one j that cannot use it as its registered witness, however large p may be. This is an obstruction for a uniform first-prime choice, not a failure of H2 (later q are allowed).

Proof. Let c be the least positive residue of -p D^(-1) mod q. For s in [1,g], let x(s) be the least positive representative of c/s mod q. It is the complement q-j(s) of the unique j(s) in [1,q-1] solving sDj(s)=p mod q. Thus j(s) is outside [1,p-1] exactly when x(s)<=g. The map x is injective because it is induced by inversion and multiplication by a unit. If all j succeed at q, x([1,g]) is contained in [1,g], and thus is a permutation of that interval.

For any 2s<=g, cancellation of s in the congruences gives x(s)=2x(2s) mod q. Under interval containment, 0<x(s)<=g and 0<2x(2s)<=2g<q, so congruence is equality; no wrap is possible. Set N=floor(log_2 g). Iteration yields c=x(1)=2^N x(2^N). Since c<=g<2^(N+1), this gives c=2^N and x(2^N)=1.

If g>=6, use s=3: x(3)=2x(6), so x(6)<=g/2. The s=6 congruence implies 3x(6)=c/2 mod q after dividing by the unit 2. Both sides are positive and less than q, because 3x(6)<=3g/2<q and c/2<=g/2<q. Equality is impossible: its left side is divisible by 3 and the right side is a power of 2. If g=4, the doubling law gives x(1),x(2),x(4)=4,2,1 respectively. Injectivity forces x(3)=3. Its congruence would then give 9=4 mod q, impossible for q>8. For the last even case g=2, the power-of-two proof forces c=2, and vice versa when c=2 the two values x(1)=2 and x(2)=1 lie in the interval. As -p=2 mod q in this case, c=2 is equivalent to D=1 mod q.

## Exact failure count
The same identities, with no containment assumption, give the exact number of failing j:
  |B_q|=g - #{(s,x) in [1,g]^2 : sx=c mod q}.
For each s the complement x is unique, and the injectivity makes the count of failures exactly g minus the number of s with x<=g. If g^2<q, products cannot wrap, so the subtraction is precisely the number of divisors s of c with s<=g and c/s<=g. Without that inequality, let tau be the divisor function; the quantity subtracted is at most (1+floor(g^2/q)) max_{n<=g^2} tau(n). In particular along unbounded gaps g=O(q^theta), for any fixed 0<theta<1, this is o(g) as g->infinity, using tau(n)<<_epsilon n^epsilon with 2epsilon<min(1,1/theta-1). That last bound is a textual asymptotic, not used for the exact dichotomy and not needed to apply it to the true first successor.

On the exact finite census 199<p<=10^7, the first successor discards only 160 out-of-range complements summed over 664533 rows, and all these rows have g^2<q. No row succeeds everywhere at the first successor; this includes the finite twin cases. Absence of future exceptional twins D=1 mod q is not asserted.

## Verification boundary
The standalone Init replay uses the existing elementary A033188 field cancellation/Fermat lemmas unchanged, and proves the full fixed-q statement in one_prime_all_good_iff, plus the double, power chain, complement-congruence and explicit failing-multiplier steps. Lean 4.33.1 with -j1 --trust=0 -DwarningAsError=true, stdin, EXIT0 in 3 s, 10 standard-only audits. The question-specific link that q is within 2p follows Bertrand on paper, not a new Lean proof of Bertrand. No official Mathlib/check.sh stock verification, no new official PR, no complete H2.
