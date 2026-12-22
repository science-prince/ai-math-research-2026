# Independent reproduction

Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
From this directory, run:

    sha256sum -c SHA256SUMS
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > new-lean.log
    python3 -I -B replay.py > new-replay.log
    cmp LEAN.log new-lean.log
    cmp REPLAY.log new-replay.log

All 22 explicitly printed theorems use only propext, Classical.choice,
Quot.sound. No sorry, native_decide, extra axioms, or paid compute.
The auxiliary formal scope is arithmetic and all-dyadic Pascal;
it is not a formalization of the full geometric dynamics.

The standard-library replay compares indexed-fresh endpoint
growth against a separately assembled all-degree midpoint rule.
The latter is also run with the target clip from #227427 as a
finite interoperability test, not a proof of their equivalence.
The replay verifies literal roof edge sets, independent isolated
corner parity and exact exterior births through their first mismatch.
All eight sampled dyadic windows have no extra lower births; this
is a finite observation only.
