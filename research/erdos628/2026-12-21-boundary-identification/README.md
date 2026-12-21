# R46 separator analysis

Paper-stage advance for exact Erdős 628 wide H2, not a complete solution or an official submission. Read PROOF.md first. The graph-coloring and separation arguments are paper proofs; the Lean file checks their arithmetic consequences only.

Replay with a Lean 4.33.1 binary (only Std imported):
```sh
sha256sum -c SHA256SUMS
lean --version
lean BoundaryIdentification.lean
```

Local Lean 4.33.1 replay via standard input exited 0; the transcript covers all nine declarations. No sorry, native_decide, or added axioms. No stock OMA check, GitHub write, Codex session, or paid compute was used in this round.
