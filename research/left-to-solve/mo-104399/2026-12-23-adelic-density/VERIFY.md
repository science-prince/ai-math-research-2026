# Reproduce this stage

Strict kernel run used Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release. All 39 axiom audits succeeded; the only listed dependencies are the Lean standard propext, Classical.choice, and Quot.sound (four tables are axiom-free). No other libraries, native evaluation, or sorry are required.

1. sha256sum -c SHA256SUMS
2. lean --threads=1 --trust=0 -DwarningAsError=true EulerAdelic.lean > fresh-lean.log
3. python3 -I -B Replay.py > fresh-replay.log
4. cmp Lean.log fresh-lean.log && cmp Replay.log fresh-replay.log

The original runs supplied the exact same sources on stdin to a read-only environment. Both exited 0. See the mathematical note for the exact boundary between Lean-certified finite algebra, independent arithmetic fixtures, and unformalized p-adic/real analysis. Nothing here is an official verifier run.
