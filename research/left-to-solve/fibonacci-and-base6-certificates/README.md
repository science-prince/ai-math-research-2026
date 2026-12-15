# Verified finite arithmetic certificates

These are separate, restricted results from the Left to Solve work. They share deterministic primality-certificate machinery but do not settle either original conjecture. No priority claim is made for the underlying prime values.

- **Fibonacci adjacent-power quotient (task 12).** For odd `p>1` and `n>1`, under the stated nonprimality premise, the nine prime quotients with at most 166 decimal digits occur at `(p,n)=(29,24),(47,17),(71,8),(83,3),(89,8),(109,4),(149,3),(173,5),(223,3)`. The archive verifies the least witness for each listed exponent and derives the finite search range from the output-size bound; it does not assume bounds on `p` or `n` in the theorem. SHA-256 `a9ed468d3b0cdb9566871fea44ea0fe52c5a21528f7ceaef418a5423fbbb59e5`.
- **OEIS A004062 (task 20).** The base-six repunit `(6^k−1)/5` is prime for exactly `k=2,3,7,29,71,127,271,509,1049` in `0≤k≤1049`. The known 816-digit term at 1049 has a deterministic Lean certificate. No asymptotic claim. SHA-256 `0353657659df71e51a4bb8794abc7c4d48cdc8eed24a47412e9e0c3bf17dc308`.

Each archive contains Lean 4.33.1 sources, a clean replay script, exact checksums and a replay log. Both passed Lean and independent `leanchecker`; these Init results have not been submitted to the official checker as solutions.