# OEIS A288760: unconditional lower bound of 163414024

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

Supersedes the lower bound of personal PR #264 with the unconditional SignedBox.new_lower theorem for the actual Rat duplicate-free list recursion. An additional 26,611,476 quotient witnesses in 41,850 disjoint prime-mark addresses cannot meet the 136,802,548 additive witnesses: their reduced denominator does not divide D². All generators and independent Fraction audits replayed, including all 26,611,476 quotient outputs. Strict Lean 4.33.1 elaboration and leanchecker passed for 62 modules, and the final theorem depends only on the standard three axioms. No exact cardinality, official Finset adapter verdict, or registered leaf solved.

Outer SHA-256: `95ed0492b5b7dfe87275b273df0b8d0f91f669a4669c1d588d96fde5cce2456d`. Inner SHA-256: `69eba04731e87bcc837eaceaa9b5e59b0cc154845070515e1e1000cc2c4a309d`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` then run the Lean `batch.sh` command documented in the inner `PROGRESS.md` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
