# Reproduce

Pinned Lean 4.33.1 release (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). From the packet directory:

    sha256sum -c SHA256SUMS
    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > fresh-lean.log
    python3 -I -B replay.py > fresh-replay.log
    cmp LEAN.log fresh-lean.log
    cmp REPLAY.log fresh-replay.log

Both run commands exited zero. Sixteen kernel reports use only the standard propext, Classical.choice and Quot.sound axioms; no extra axioms, sorry or native_decide. Lean proves the integer quotient identity for finite terminated algebraic lists, the first-hit distinctness argument, sixth-power integer product inequalities (after sorting), and the exact constructive inverse chain and 2-power division. It does not prove any complex-analytic claims, the asymptotic clock theorem, or any statement of general Collatz termination. Proof of the complex claims is in PROOF.md.

Replay independently divides every polynomial synthetically, compares against the state-weighted list, verifies exact ratio and product bounds, checks small integer evaluations, and re-evaluates the inverse-family coefficient recurrence and the clock-equation identity over rationals. No floating roots are used for verification.
