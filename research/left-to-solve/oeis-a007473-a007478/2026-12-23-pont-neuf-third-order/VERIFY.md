# Reproduce

Use Lean 4.33.1 release, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
    python3 -I -B replay.py
    sha256sum -c SHA256SUMS

The 15 printed audits use only propext, Quot.sound, and some Classical.choice.
No sorry, extra axiom, native_decide, or tactic-only simulation of a theorem.
Core.lean covers both maps, their validity, invertibility, preserved total,
parity/degree correspondence, tied-largest deletion, and the reserved
degree-two/three filler. It does not claim to check the analytic theorem
or the imported chord-diagram independence theorem.

Two integer tabulations check both parity classes through total 2048,
one by final largest part and one by conjugate length parity. Explicit
Ferrers transposition and inverse matching independently check small
partitions. Direct factor convolution and a separately implemented
logarithmic-derivative recurrence agree through degree 220. Exact
counts are counts of selected generators/monomials, not inferred full
diagram dimensions.
