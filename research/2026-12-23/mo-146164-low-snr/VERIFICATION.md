# Verification

Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, x86_64, Release.
Used the stock Lean core only. Command:
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean

LEAN.log records #print axioms for all 22 audited theorems. The declared axiom sets are subsets of {propext, Classical.choice, Quot.sound}. No nonstandard axiom or bypass was used. Exact ordinary Python fractions were checked with:
    python3 -I -B replay.py

The finite rational checks are independently implemented: path counting versus a signed tensor interpolation of the gamma moment functional, alternate stick-breaking beta products, exact symmetric-matrix characteristic brackets and shifted-vector solves, Stieltjes finite-remainder rational identities, separate alternating binary run counts, and gamma polynomial integration by parts. The decimal lines are deterministic truncated displays of exact rational diagnostic values, not an empirical proof or assumption about the limit.

Replay from this directory:
    bash replay.sh /path/to/Lean-4.33.1/bin/lean

PROOF.md is a separate rigorous mathematical argument; Lean does not mechanize the matrix spectral-measure integral, the gamma distribution, the large-parameter estimates, or the official registered fixed-noise theorem.
