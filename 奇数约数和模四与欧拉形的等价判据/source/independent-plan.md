# Fixed goal and independent argument

Fixed before any existing proof body was read: for every odd n, sigma(n)=2 mod 4 iff
n=p^a*m^2, p prime, p=a=1 mod 4, p not dividing m.
This is one independent structural criterion relevant to the odd-perfect-number problem.

The parent currently belongs to `find a proof`: PerfectNumbers.odd_perfect_number_conjecture.
The originally mentioned Euler-form corollary is already formally proved by AlphaProof and
therefore absent from the pinned lefttosolve catalogue. This corrects the source-pool label,
without changing the fixed mathematical target. The live parent-agent.txt is retained.

Independent argument (2026-12-01):

1. For odd prime p, the divisor sum of p^a is the geometric sum.
   If p=1 mod4, it is a+1 mod4; if p=3 mod4, it is 0 for odd a and 1 for even a.
   Consequently it is odd iff a is even, and is 2 mod4 iff p=a=1 mod4.
2. A product is 2 mod4 exactly when one factor is 2 mod4 and the other odd.
3. Induct on adjoining a coprime prime power. Simultaneously construct a square root
   when sigma is odd, and an Euler representation when sigma is 2 mod4.
   The coprimality in the representation is preserved using prime divisibility.
4. A second prime-power induction shows that an odd square has odd divisor sum.
   Multiplicativity then proves the reverse implication with the same coprimality guard.
5. For a perfect odd n, sigma(n)=2n=2 mod4, so the original Euler-form statement follows.

This is classical mathematics, independently formalized; no new mathematical result,
shortest-proof claim, first-formalization claim, or solution of the parent conjecture.
The first complete proof draft preceded reads of any current-main proof body.
The linked AlphaProof source was inspected after this strategy was fixed, for attribution;
no proof text was copied into the implementation.
