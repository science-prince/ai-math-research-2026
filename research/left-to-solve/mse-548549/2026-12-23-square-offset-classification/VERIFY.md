# Reproduction and proof boundary

Pinned Lean 4.33.1 release, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

    sha256sum -c SHA256SUMS
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > fresh-lean.log
    python3 -I -B replay.py > fresh-replay.log
    cmp LEAN.log fresh-lean.log
    cmp REPLAY.log fresh-replay.log

Both commands exited zero. Thirteen reported Lean axioms audits use only
propext, Classical.choice, and Quot.sound (one is axiom-free). No Mathlib,
extra axioms, placeholders, or native computation are required. The kernel
checks general square/factor-pair conversion in both directions,
the valuation/growth lemmas and the all-length normalized collision
classification, not the paper bridge through prime-exponent coordinates.

The replay separately checks 460,940 parameterized offset-length pairs
through length 96 (all 279 repeated offsets exactly match the families),
21,488 direct isqrt queries up to offset 100,000 and length 35, and
133,120 direct growth-model comparisons. Finite numbers are diagnostics,
not evidence of an official theorem verdict.
