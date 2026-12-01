# Exact-target comparison

Independent draft and derivation were recorded before reading H1–H3. Subsequent
comparison changed the attribution/novelty claim; the chosen target did not
change.

The live platform snapshot records the parent conjecture as open, H1–H3 as
solved, and H4 as unsolved. Main was first inspected at
`8dc8796bcecd0dda07ededd71a89099fb5a10eb2` through the contents API; H1 and H2
were retrieved. A later isolated Git fetch obtained main
`f70148c36acdff7c98869ad65a7601efb1686dac` and the three open related PR heads.
Failures of intermediary HTTP/GraphQL requests are retained separately.

| Source | Content and relevance |
|---|---|
| main H1 | Counterexamples must be divisible by 36. |
| main H2 / PR #18450 | Under 36 divisibility, missing 49 produces a mate; this does not prove arbitrary-prime forcing. |
| cached main H3 | Under 36 and 49 divisibility, missing 1849 produces a mate; cached source is explicitly marked. |
| main R1.H4.R1, blob `993df18be10b044d17fd7a5e74ba6bd68e405fa7` | Contains the stronger general exchange theorem by @steveDOTdigital, including our target as a specialization. |
| open PR #135867, head `3bf79c7d647438653477dc5435794e761c96ead8` | Reuses that general lemma and forces additional prime squares. No claim to supersede its stronger result. |
| open PR #138431, head `1d06953c9b6b09a52374e7a246fb90c2aeeecd96` | Further reduction of the remaining branch; source retained. |

`source/git-comparison-receipts.json` records exact heads, blobs and paths.
`source/Baseline.lean` preserves the two relevant main helpers verbatim, adapting
only the imports/namespace and adding a same-target wrapper. No open PR proof
is treated as kernel-valid merely because its description says so; instead the
relevant existing helper closure is checked locally.

The new core has 1583 effective characters. The baseline has 2136, for a
553-character (25.9%) reduction. Both include their original import and all
non-library helper proofs, and exclude audits and the new numeric corollary.
The new proof trades the existing support induction for a single use of the
gcd–totient multiplication formula. This is a limited standalone proof
improvement; the general upstream helper has additional mathematical scope.

The baseline is comparison evidence only. It is not claimed as our work, and
its independent axiom receipt is stored separately from the candidate's.
