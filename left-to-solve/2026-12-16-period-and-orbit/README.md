# Periodicity and one certified orbit excursion

Two standalone research stages for the original Left to Solve list. Neither is an official solution.

- **Entry 9 (A006018).** A conditional bilateral three-row model after saturated-band entry has least common period 2m(m+1), and an explicit configuration attains it. The general proof is written. Two Lean modules check the height obstruction and verify a separate small counterexample to the literal shift-first formulation under its own conventions. No disproof of the original OEIS claim is asserted: uniform band entry remains unproved.
- **Entry 10 (MSE 2689843).** Starting from x(0)=2 and iterating x ↦ x−1/x, the term at index 1,127,103 has absolute value between 2083.357860234229877345200652 and 2083.357860234229877345200653. Exactly 2,170,194 consecutive qualifying indices start there with |x|>1, and neither immediate neighbor qualifies. Five Lean modules independently replayed; separate signed and squared integer enclosures also check the bounded-prefix first crossing and signs. This is not a global maximum, an arbitrary-length result, or a proof of unboundedness.

[Verification archive](period-and-orbit-stage-certificates.zip) contains both unchanged source archives, independent replay logs and hashes.
