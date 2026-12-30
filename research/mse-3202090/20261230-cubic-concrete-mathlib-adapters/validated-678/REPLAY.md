# Exact CircleCI concrete cubic adapters replay

Validated run #678/job49, status success, wall 2m24s, at
https://app.circleci.com/workflow/4c09fda5-61c1-4475-a029-10539080676f/job/e9af46c6-7bbf-47ea-954b-3abc71ce9dce .
Verified commit 3644e2e7805a0674a79c671bf085ed435f473ae1,
tree 7dbe6a54abab3001c3dfc62d2653df9ae617ec76.
Original #674 failure preserved separately.
Exact pinned dependency CubicVerifiedRoots.lean is in the run commit,
with SHA-256 142914e92ba5489f8b13722c1d5c26579b8ed862adc16c2fbcf5ac9f5b2150d6.
Command on repository checkout:
`timeout --signal=TERM --kill-after=10s 11m bash ci/deeper-mathlib-20261230/run.sh`.
Driver starts pinned Mathlib cache, compiles the dependency to a fresh .olean with
plain unmodified Lean, then invokes each adapter under `lake env` independently.
The three captured raw logs include 17 standard axiom audits:
6 concrete Cardano/root/conjugate/norm, 7 analytic scalar/Taylor, 4 exact
real endpoint tests. Four harmless Prop/def linter warnings remain in Roots.
No file here is part of an official complete proof or official stock test.
