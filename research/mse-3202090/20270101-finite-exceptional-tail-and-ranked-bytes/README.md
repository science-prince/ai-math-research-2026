# Finite child: complete independent exceptional-witness arithmetic replay

Engineering checkpoint under personal PR #457; not a separate solution or official submission. Earlier normalizer `9c11b1e5803ba8f79db6357050567485877a5945` already independently verified the 17,379 factors and 461,975 periodic witnesses. This follow-up resolves the arithmetic-audit boundary of its 1,023 former tail tags. The source input hashes are verified by the attached script.

* All 1,024 original exceptional `(m mod 2520,q)` packets were independently checked against exact modular exponent and direct cubic-image enumeration, including all 1,732 branches and 2,359 lifts, and all 178 mark tables (94 bitsets, 84 explicitly listed). The 1,023 tails actually used by the coarse partition are all present. The one extra is prefix `(1928,52081)`, below the tail grid starting at `25 + 24*2944`.
* Merging factor and mark tags into one frequency-ranked dictionary and using a transparent 1/2-byte encoding roundtrips all 513,005 normalized tags. It reduces the 120-phase witness payload from 1,382,693 hex bytes to 1,124,010, plus a 9,299-byte packed dictionary. It excludes wrapper, prefix, candidate derivation, and modular rule source. These are byte counts, not new Lean acceptance or a time estimate.
* Reproduce after the prior normalizer generates its verified `normalized-finite-witnesses.v2.json.gz`. This script compares that digest and the original published exact source archive. Both raw Python exit and summary are preserved. The prior full mathematical Lean archive is not superseded.

## Hashes
* `audit_exceptional_tails_and_ranked_bytes.v3.py` `4234b667563cd779ec158179552be1f9331dbd934a3695a5168de3955d4c946d`
* `ranked-bytes-exceptional-tails.v3.actual.log` `5addb2347517ffb494af983af80a4ee8f36ad53de0d00718063d7b8f3e1348e4`
* `ranked-bytes-exceptional-tails.v3.timing.log` `62a7d9b960f99758bdd676a39098c6b1364aa7d38184ae89b38bdefadfb0dad0`
* `ranked-bytes-exceptional-tails.summary.json` `5addb2347517ffb494af983af80a4ee8f36ad53de0d00718063d7b8f3e1348e4`
