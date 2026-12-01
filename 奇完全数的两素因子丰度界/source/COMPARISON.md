# Comparison scope

Selection: three quick candidate labels were considered, after which the single
fixed quantitative subtheorem was reserved. No second problem was attempted.
The pre-comparison mathematical argument is `attempts/independent-plan.txt`.

The source parent is `PerfectNumbers.odd_perfect_number_conjecture`, live API
`kind=open`, `solution=null`, formal-conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The read-only pinned open-math-agents checkout is
`95b97e6406d56770d21de280f4adb5085a369caa`. The observed current-main ref was
`8fdda7356db0e103319dec0f73c5d97ad98b79f7`.
The current two-prime proof was fetched at that immutable ref using the GitHub
connector; see `connector-main-two-prime.json` and `current-main-two-prime.lean.txt`.
It credits @sukhman31 and proves the qualitative exclusion by contradiction with
the perfect-number divisor sum, including a complete prime-factor decomposition.
That existing exclusion is not claimed as new here.

The primary `Baseline.lean` keeps precisely the current-main two-prime proof's
`sum_divisors_prime_pow_bound` and `sum_divisors_prime_pow_lt`, a necessary adapter
for the fixed 3 and 5 constants, and the unchanged `ordered_bound` and
`abundancy_bound` code. No unrelated prime-factor decomposition or stronger
factor-count branch enters the metric. The adapter requires only constants at
least 2, sufficient for both calls; it adds no unused constant-one branch.

The relevant secondary general-abundancy proof is
`PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H1.lean`, credited to
@ivillar. Its `sigma_pp_lt` helper is copied verbatim into the archived
`attempts/rational-baseline.lean.txt`. This helper states a general rational estimate, which
is stronger in scope and can be sharper numerically than the fixed 15/8 bound.
This route was checked separately and has its own recorded metric. Both routes
are reported; the final explicit current-main adapter is slightly longer than
the rational adapter. Neither adapter is claimed to be optimal.

Attempts to refresh the general-abundancy file from current main returned HTTP
429. Local Git fetches also failed with reset/TLS errors. Thus that baseline's
provenance is the explicitly pinned snapshot, not an asserted current-main copy.
The recorded error responses are retained. This limitation prevents any claim
of global shortest proof, exhaustive prior-art coverage, or first formalization.

The scoped PR search response is preserved in `pr-search-broad.json`.
PR #140262 concerns the two-prime reduction and was observed CLOSED, unmerged;
its metadata is preserved. PR #140811 concerns the general-abundancy reduction;
its metadata records CLOSED, unmerged and is preserved in `connector-pr-140811.json`.
PR #141192 concerns the stronger three-prime exclusion and was observed OPEN,
unmerged, with head `b00ef34aa7214d45e9faf3cb3b49bc62845b95f9`.
Its changed-file retrieval was rate-limited, so it is not treated as an independently
verified alternate baseline. The pinned main three-prime proof is retained to
acknowledge the stronger known qualitative result, not to inflate our comparison.

The publication claim is narrowly a direct natural-number proof of the fixed
quantitative target, with a reproducible same-target simplification relative to
the specified retained route. It is not a new mathematical bound or a solution
of the parent conjecture.
