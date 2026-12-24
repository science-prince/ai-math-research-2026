# Reproduce the exact stage

Use Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
and Python 3 standard library.

    sha256sum -c SHA256SUMS
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > fresh-lean.log
    python3 -I -B replay.py > fresh-replay.log
    cmp LEAN.log fresh-lean.log
    cmp REPLAY.log fresh-replay.log

Actual strict Lean and independent replay runs both exit zero. The 32
printed audits depend only on Lean's standard propext, Classical.choice,
and Quot.sound. The abstract shell checks the logic of turning a single
eventual base case into the family given the finite-window transfer.
The typed alternating-turn walk, parity, tight bound, wall/diagonal
facts and contact arithmetic are also checked. The complete geometric
growth and exact deficit theorems, wall reflection and binomial support
counts are paper proof, not formalized here. The replay is exact finite
evidence and not an eventual proof. No stock project check was attempted.
