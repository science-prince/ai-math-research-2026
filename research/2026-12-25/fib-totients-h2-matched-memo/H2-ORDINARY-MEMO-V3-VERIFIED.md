# Verified equivalent ordinary-route adapter

Generic arithmetic equivalent to the original ordinary Fibonacci-totient route: a one-accumulator Euler numerator/denominator pair, literal exact base cutoff exponent constant 996, and cached arithmetic for the two sums in an AP prefix and the dyadic budget. An externally provided rank list is not assumed: equality to the original deterministic ranks is an explicit input, checked per row in the prospective benchmark. The new comparison procedures imply the original ones. Both illustrative indices n=4,501 and n=4,531 were already covered by prior exact Lean theorems.

Strict Lean 4.33.1 --trust=0 --threads=1, one CPU, nice 19: EXIT 0 in 6.675 s, peak 2,201,724 KiB, ten audits only standard axioms, no diagnostics or guard. Exported olean 301,480 B, SHA-256 38345e88a4d5f345a499c0b8de6bb46241dc5ddb75633aca82c63204f2523101. V2 did not pass and is retained separately only as a diagnostic. V3 changes only four tactic lines and the versioned namespace; no numerical definitions or statements were changed.

No new H2 comparison or speed measurement. A matched benchmark has separately been set up but all timing claims require an exact accepted pair of old/new runs on the same 126 already covered ordinary input cases.
