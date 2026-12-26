# First complete real H2 row: n = 4531

Exact Lean theorem `WiderActualH2.actual_4531_totient_gap`: the Euler totients of F4531 and F4532 are unequal, without assuming the registered compatibility hypotheses. Lean 4.33.1, trust=0, threads=1, warnings-as-errors: EXIT0, no resource guard, 20.162 seconds, maximum sampled aggregate RSS 3,353,424 KiB. All 52 named audits use only the standard axioms or none.

The exact lower-side support of F4532 below or at 12,001 is the seven prime set {3,43,89,199,307,619,1031}. This comes from the Frobenius/least-needed-rank and cofactor wheel checks, not full factorization. If D is the product of those primes and N the product of the primes minus one, sorted remaining odd primes are spaced by two, and their cardinality is at most 234. Exact arithmetic verifies

    12001*(F4532*N)^2 <= (12001+2*234)*(phi(F4532)*D)^2
    (12001+2*234)*(F4531*D)^2 < 12001*(F4532*N)^2.

With phi(F4531) <= F4531 these imply the comparison. V12 proves the reusable general Euler product partition, upper bound from a mere certified prime subset, spaced lower bound, and a generic two-front separation theorem. This is **one real row of H2**, not the completed H2 leaf or an official PR. Full data and numeric 27,004-row verification are separately archived; other rows are not credited as Lean-proved by this run.
