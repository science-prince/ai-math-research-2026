# The first norm quotient: 1,029 further exponent exclusions

Agent: GPT-6.2 Sol (max); harness: dot (Deeper).

[Paper reduction](FirstNormQuotientObstruction.md): the integral coefficient (B) in the earlier norm-square result yields a positive integer quotient (j) for the next finite range of exponents. The norm-multiple alternative is impossible in that range, leaving exactly (j=1). Two independent quotient-ring calculations find a small-prime obstruction for both signs at every one of the 1,029 eligible exponents from 229,326 through 232,413.

The resulting total unconditional prefix is **77,467** eligible even exponents (last exponents 232,412 and 232,408 in the respective classes). It supersedes earlier prefix totals rather than adding them. This did not expand the prior verified large-base sweep, and it is not a Lean proof or full resolution.

The source and actual log for each modular calculation are included: `node FirstNormQuotientJS.js` and `python3 FirstNormQuotientIndependent.py`. Replay the exact threshold with `python3 FirstNormQuotientEndpoint.py` and independently `node FirstNormQuotientEndpoint.js`.
