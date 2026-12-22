# Verification

Run from the packet directory with Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Python 3:

    sha256sum -c SHA256SUMS
    lean --threads=1 --trust=0 -DwarningAsError=true Core.lean > /tmp/mo102017-audit.log
    diff -u LEAN.log /tmp/mo102017-audit.log
    python -I -B replay.py

Lean uses only core Lean, not Mathlib. All 26 audited propositions use only propext, Classical.choice and Quot.sound. No sorry, added axiom, native_decide or official checker claim. Exact arithmetic replays compare full direct inverses with scaled bordered solves, independent compressed-profile computation, and explicit matrix-norm error/derivative/extrapolation inequalities. The sole decimal display is a rounded presentation of an exact norm ratio. Individual timings and numerical conditioning are not benchmarks. The spectral, norm and asymptotic statements are proved in PROOF.md, not in Lean, and were not inferred from numerical regression.
