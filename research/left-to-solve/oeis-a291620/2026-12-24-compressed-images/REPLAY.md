# Replaying the A291620 upper-density certificate

Reference execution: 2026-12-24 UTC. Platform: x86_64, Node.js 24.24.0, Python 3.12.16, Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). Both Node programs are intentionally run consecutively; have at least a few GB of free RAM. Each dense bitset peaks at about 628 MB; multiple buffers may coexist. No external dependencies are required beyond the three runtimes.

From this packet directory, run:

    LEAN=/absolute/path/to/lean python3 -I -B verify.py

If Lean 4.33.1 is already on the PATH, omit the LEAN assignment. The script checks individual SHA-256 hashes, runs the Lean kernel in trust zero with warnings as errors, repeats the literal Python checks and both integer bitset runs, compares the normalized 78-step traces and audits the exact density inequalities. Whole-digest checks at steps 3 to 28 use native little-endian words. The script expects a little-endian system.

The supplied logs are actual runs, not generated sample output. Strict Lean and literal Python exited zero. The Python fixtures include 3,200 checks of the row-coordinate formula, 5,000 least-preimage checks, 18 complete small two-prime CRT fixtures, and 156 deterministic exact fiber-transfer fixtures. The two Node runs exited zero, agreeing on the exact occupied-residue counts through step 31 and on all subsequent safety bounds through step 80. They use different bitset transitions and different compressed step-31 evaluations, but the final bound recurrence is the same proved recurrence. The Lean declarations do not purport to compute the largest bitsets or certify an official statement. SHA-256 is used only for reproducibility.

This is an offline stage packet. No PR, official validation, novelty verdict, theorem about the true natural density, or solution of the original inverse-tree conjecture is claimed.
