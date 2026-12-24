# Reproducible verification

Run from the packet directory with a pinned Lean 4.33.1 (x86_64 Linux release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Python 3.12.16 or compatible Python 3:

    lean --threads=1 --trust=0 -DwarningAsError=true Core.lean
    python3 -I -B replay.py
    sha256sum -c SHA256SUMS

Actual Deeper run: Lean via stdin (byte-identical core, plus final newline) returned exit 0 with 33 audited declarations, only propext, Classical.choice, Quot.sound or no axioms. Independent exact replay returned exit 0, matching REPLAY.log. No Mathlib dependency is needed for this core. No sorry, added axiom, native_decide, or stock verifier claim.

The replay tests 13,924 rational affine evaluations; 488,281 finite Laurent-word fixtures; explicit two-pole exceptional candidates with exact rational poles and residues; 7,280 Laurent-exponential group configurations and 3,088 same-exponent collisions; 2,400 formal Puiseux first-difference fixtures; and 1,080 integer polynomial difference instances. The analytical reasoning is in PROOF.md, not inferred from finite tests. The exact OMA statement is not the theorem studied here.
