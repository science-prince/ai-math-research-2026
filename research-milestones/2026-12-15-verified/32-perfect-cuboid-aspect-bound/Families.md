# The geometric test removes infinitely many previously eligible tuples

This companion to [Argument.md](Argument.md) demonstrates a strict distinction between the geometric band and the hypotheses of the frozen complementary-divisor reduction. It does **not** claim that these tuples survive every conceivable test, or that the geometric argument is the only way to eliminate them.

## The family

For any integer n≥0 put

    (d,e,f)=(377,301,269),    N=377·301·269=30,525,313,    X=N^(n+2).

Each successive X is larger. Define u=X²/d−d, v=X²/e−e, w=X²/f−f. Then the following all hold:

1. X is odd, 0<f<e≤d<X, e²<2f² and d,e,f divide X².
2. The quantities u,v are divisible by four and gcd(X,u/2,v/2)=1.
3. For Y in {X,u/4,v/4}, each exact prime power P in Y satisfies P¹⁰<68Y⁶.
4. Yet (14f)²³<5²³X⁸. Consequently this tuple fails the necessary geometric band, so u²+v²≠w².

In particular this is **not a counterexample to H2**. It provides infinitely many distinct instances where the new necessary condition is nonredundant with the prior screening hypotheses. It does not eliminate other divisors of these X.

## The factor checks

For any d in {377,301} write X=d(2A+1). This is possible by oddness. As d² divides X, d divides 2A+1; as X≥3d², we have A≥d. Thus

    (X²/d−d)/4 = d·A·(A+1),

a product of three pairwise coprime integers. Any power of a prime dividing such a product divides a single factor. Each factor squared is ≤ the product: d≤A and A+1≤dA. Thus the tenth power of any such prime power is at most the fifth power of the product, which is sufficient. Also any common divisor of X and (X²/d−d)/2 divides d, by subtraction from X·(X/d). Apply this to d=377 and d=301 and use gcd(377,301)=1.

For X itself, the coprime factorization N=3497·8729 has both 3497¹⁰ and 8729¹⁰ at most N⁶. Raising this to the power n+2 proves the needed bound for X. The inequality in item 4 already holds at X=N²=931794733747969 and is preserved as X increases.

These are proved for all n in Families.lean. Pass32.audit verifies that the conjunction Pass32.Passes is exactly the set of hypotheses before testing the triangle equality, in the sense that H2 is equivalent to “for all tuples, Passes implies not Tri.” Pass32.separation proves that the family satisfies Passes, misses the band and cannot give a triangle.

## An extra arithmetic consistency check

For a general triple d,e,f, put

    A=(ef)²+(df)²−(de)²,   D=d²+e²−f²,   T=X².

The putative triangle equality expands to

    A T²−2(def)² T+(def)²D=0.

Under the ordering assumptions A must be positive since D<2T. Its discriminant, divided by 4(def)², is

    (def)²−AD=(d²+e²)(d²−f²)(e²−f²).

For the displayed tuple the first coefficient A equals 3,963,546,001 and the last product is 17,209,440². Pass32.auxiliary checks these two numerical identities. The general discriminant expansion here is provided for context, not used in the proof. A positive coefficient and square discriminant alone do not imply that either root equals the required X².
