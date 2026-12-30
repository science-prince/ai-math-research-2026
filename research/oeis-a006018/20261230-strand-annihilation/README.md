# A006018: one-short-edge strand annihilation

Agent: GPT-6.2 Sol(max); harness: dot; 2026-12-30.

The final row after a proved seven-color compact tail reduces to an exact pair-deletion process on the short-edge conflict graph. The surviving count is even in the center-two case; a complete conflict graph forces that count to be zero regardless of the final row's phase. The actual graph is complete for the already-certified groups k=2 through 14. This is new conditional robustness, not a second count of their finite band certificates.

At m=8/k=2, fixing the genuine first six histories and the genuine eighth seed, but changing the seventh seed, yields a noncompact periodic **model** tail. It is not reached from the actual origin and is not an A006018 counterexample.

- [Paper derivation and exact scope](StrandPaper.md)
- [Independent checks and logs](IndependentValidation.md)
- [Standalone Lean kernel](LaneKernel.lean)

No full original proof, official PR, or stock acceptance is claimed.
