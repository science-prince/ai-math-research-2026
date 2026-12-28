# Wider #95 — Erdos1171.erdos_1171.variants.mono_k — 2026-12-28 13:23 UTC
Status: **two byte-frozen candidates, official normalized-length and cached code lint PASS, native semantic mirrors PASS; exact pinned stock NOT RUN. No GitHub writes or official verification claim.**

- Exact live main proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1171.erdos_1171.variants.mono_k.lean, git blob 6b5a0c63a2b7c15d67eac0d648001e468530327b. Latest checked agent brief (13:04 UTC) says ALREADY SOLVED; this is expected because manual proof replacement is permitted by https://lefttosolve.com/join.txt, not a new solution. Exact older competitor #251800 is a 622-character palette cast, not a shorter replacement for current 612. Prior #269888 is the merged shortening, not a new result of this seat.
- Upstream target remains exactly `theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k` and the same import. Source/credit header scanner found no omissions, and the comment retains the existing proof's universe-lift attribution and #251800 reference.
- Method: let the larger palette preserve numerical color values. Rather than expand image membership twice, use Mathlib's Set.Pairwise.image to transport both monochromatic sets along the ambient order isomorphism. In the positive-color branch, two vertices of the three-point set yield a genuine edge. Its actual small-palette bound forces the returned positive index below j. Set image preserves the ordinal large-set type and cardinality three via the existing two lift arguments.
- Both candidate files retain `@lift_type_eq.{_, _, 0}` in the ambient construction and `Ordinal.lift_inj.{u_1}` in the ordinal-size clause. Native tests demonstrated that dropping the first explicit third level (the discarded 571-character version) really leaves an unresolved proof-body universe metavariable. The omitted trailing instance underscores in the official candidate are covered by a partial-application elaboration mirror with exact universe-variable pattern. Stronger 580 variant retains old ordinal rewrite verbatim. Compact 579 only places `t` into the list of rewrite lemmas before simp.
- The color mirror carries the exact symmetric unordered-pair quotient, finite-color and image-control flow. It uses explicit inputs supplying what the upstream ordinal/cardinal lemmas supply as mathematical facts. The double-universe mirror tests both syntactic ambient construction and lifted ordinal comparison. Neither mirror imports compiled Mathlib or the official checker. Pinned FormalConjectures source 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib source 0df444a360eaa60ab8c11dca51a86af692955474 are present, but Mathlib .olean and exact stock verdict are absent. Do not substitute these results for live stock.
- Native command for each mirror: Lean 4.33.1 `--stdin --trust=0 -j1 -M2300 -DwarningAsError=true`. The local lint copy is `0b4b429aaa70dccf629d6c7b668659c8b2b2b995`. Official proof length script was byte-matched against live GitHub prooflen blob `9831b8e4970754a481762df718d2477f6720abf1`.
- Next gate: run the exact 580 candidate under official pinned verifier before submission or recording as a proved result; 579 is a fallback. No new Colab or CircleCI attempt; honor stated CI/GitHub cooldown.

## Normalization and lint
```
baseline 612 8a4e5f06b377f308e22275bac15f0d617cd4645c57ce1aeabd4e2da4f611c107
primary 580 bytes 1035 sha256 ae65a657a77d838d413d230d6fafae3c50827c42b5bdece574ac9eb9cd9f8379 passes True missing_headers []
compact 579 bytes 1034 sha256 df8af303fe1a23f1d4d02be159e2640d9428a3a5ee85ff296c8f8022a2ef67ca passes True missing_headers []
lint primary
{"ok": true, "checked": ["/dev/stdin"], "errors": []}
lint exit=0
lint compact
{"ok": true, "checked": ["/dev/stdin"], "errors": []}
lint exit=0
9097e2f90e66d2f6244209cb1c07f7120d17ec53
0df444a360eaa60ab8c11dca51a86af692955474
```

## Native mirror logs
```
'shapesimpM' depends on axioms: [propext, Classical.choice, Quot.sound]
Lean exit=0
41a5d1baef2245dca8ae3f59d0441791ac358e28be46c982187bddbb958bbc7e  -

Universe construction with explicit third level; transport equality in both orders
'infer_unused_lift_level' does not depend on any axioms
'explicit_lift_binding' depends on axioms: [propext, Classical.choice]
Lean exit=0
e101012dbc29a00424128ad51e45d34d86153f14369782bbd97fa07d29359533  -
```
