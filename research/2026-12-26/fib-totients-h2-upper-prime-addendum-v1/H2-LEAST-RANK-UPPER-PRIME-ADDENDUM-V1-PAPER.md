# Supplement the upper-side Euler bound on the six numerical residuals

Exact arithmetic follow-on only. No new Lean credit or official result. This complements the grouped signed least-rank test, which at 32 exact probes per rank covers 308 of 314 difficult frozen rows.

For the Fibonacci number on the upper side of a comparison, replacing a subset of its known prime factors U by a verified larger subset only decreases the Euler upper bound. Missing prime factors (each has multiplier in (0,1)) can still be omitted safely. Here the new supplemental subset is taken only from previously known row data, and each candidate is independently checked by integer trial primality and exact divisibility into the upper Fibonacci number before use. The lower side still uses the least-rank product method unchanged. The companion scripts use this augmentation only in the original certified direction of the old upper subset.

The six-row follow-on proves the same exact numerical inequalities at five of six:
* n=4549, with zero additional probes per rank and eight supplemental upper primes.
* n=19550, at K=8 and 13 supplemental upper primes.
* n=17204, at K=16 and 12 supplemental upper primes.
* n=5935 and n=29204, at K=64 and one and 17 supplemental upper primes respectively. The former also crossed earlier without the supplementary upper factors.

Thus the union of the K=32 grouped test and this targeted supplement gives an alternative exact arithmetic route at 313 of 314 difficult inputs. The single remaining n=11570 did not cross under the tested grouped method even after a separately run upper-side sieve through 2,000,001 and K≤256 per rank; it is not a counterexample, and the pre-existing specialized original local Lean route already covers it. This work only explores a more uniform alternative to the existing numerical proof, and none of these numerical successes changes the strict unique-case count.
