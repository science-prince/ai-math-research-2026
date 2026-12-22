# Independent Deeper checkpoint: MO-130638 / original item 39

Scope: independently proved adjacent theorem on real MAGM, with strict finite Lean certificate and exact interval replay. Not a new formalization of the registered telescoping target; no official or personal PR created here. Cached canonical statement ID: 7bc22218a987f3a8eaa8b36361654301995355d5. Live official issue and PR status not rechecked during GitHub cooldown.

Result: sharp gap contraction, signed-domain classification, and the sharp ninth-degree normalized stopping error. For strict positive seeds the two sharp constants are approached by the family with shifted inputs (1+r)^2 and (1-r)^2 as r tends to 0 or 1. The exact worst-case normalized gap after n steps is 2^(-n), despite double-exponential decrease for each fixed nondegenerate positive seed. For a balanced current state return the shared endpoint; for a nonzero ordered axis the lower bound is the common limit.

Files:
* PROOF.md: hypotheses, complete real-variable argument, constants, rational enclosure procedure, literature context and prior contribution distinction.
* MAGMTail.lean: actual Lean 4.33.1 rational kernel certificate, not the full real theorem. Twenty-four printed axiom sets: propext, Classical.choice, and Quot.sound only. No external Mathlib or verifier assumptions.
* replay.py: standard-library exact interval replay; direct shifted orbits and a separate Catalan-convolution derivation. Rounded square roots are certified rational enclosures, not ordinary floating approximations; only display of example widths uses floating point.
* LEAN.log and REPLAY.log: actual stdout/exit status from strict local verification. The 1,305 positive-seed interval fixtures each use 14 direct triple steps. Support checks include 16,384 strictly double-negative input pairs, 257 axes, 64 boundary/equality fixtures, and exact coefficients through degree 45.

Reproduce with Lean 4.33.1: lean --stdin --threads=1 --trust=0 -DwarningAsError=true < MAGMTail.lean. Reproduce independent replay with Python 3.12: python3 replay.py. No Codex, GitHub, external mutation, or official status claim.
