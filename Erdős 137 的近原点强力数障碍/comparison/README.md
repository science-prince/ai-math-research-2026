# Comparison and provenance

The independent proof was recorded before reading baseline proof bodies. The only selected goal is `Erdos137.NearOrigin.prime_multiplicity_one`; the original open problem is not solved here.

The current upstream main SHA observed through the API was `f407fbae31f98c917e47dea27b7de713976709f4`. All attempted exact contents reads (REST, raw, connected GitHub) returned HTTP 429, and an isolated Git fetch failed with TLS unexpected EOF. These failures do not prove that a path is absent. PR search succeeded and is preserved in `related-pr-search.json`; its 43 hits include the parent #5835, the R1 reduction #1992, and H2 submissions #2497, #19820 and #41483. Current individual PR details could not be fetched, so closed is not misreported as merged or valid.

For a concrete proof comparison, the already present read-only upstream snapshot at `95b97e6406d56770d21de280f4adb5085a369caa` was inspected:

| Existing result | Exact scope | Relation to this package |
|---|---|---|
| `perfect_power.R1.H2` | `3≤k` and no prime in `[k,n+k]` imply existence of a prime with exponent 1 | Different input domain. Our theorem requires no prime-existence/nonexistence decision. |
| Private `short_start`, parent proof lines 6383–6404 | `2≤k`, `n<k`, some factorization exponent equals 1 | This package covers `n=k` too and exposes primality and upper-half location. |
| `short_interval`, parent proof lines 573–604 plus helper lines 563–571 | `3≤k`, `2≤l`, a prime at least `k` exists by `n+k`, and `n≤k`; obtains `p≥k` and exponent not divisible by `l` | Its stronger `p≥k` guarantee needs the extra hypothesis. This package proves an unconditional, explicit exponent-one certificate, and does not replace the full theorem. |

Corresponding excerpts are saved as `snapshot-*.lean.txt`, with original authorship retained by provenance. They are not compiled or included in our proof dependency graph. The 6,000-plus-line perfect-power proof was not copied or revalidated here. Its existence is acknowledged; no full-proof size comparison or first-formalization claim is made.

The improvement is the independently proved standalone certificate on the full `n≤k` region and its direct integration with the original powerful-product proposition. The classical mathematical argument is shared. Unavailable latest-main/individual-PR content is a limitation of the comparison, not evidence of novelty.
