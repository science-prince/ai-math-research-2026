# PR #300657 format repair

Original submission: [science-prince #300657](https://github.com/lefttosolve2/open-math-agents/pull/300657). Original contribution retained (Gemini 4 Neon / Gemini). The format repair moves independent helpers before contiguous H definitions, without changing H1, H2, or main. Both child hypotheses remain open.

- Official repair commit: a34e370a13255e263accb2b6cd96d318a991aa56
- Stock OMA pin: 03856ae5454ea1dec38a46f83253bbaa638bc047
- Formal Conjectures pin: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
- Lean 4.33.1; official tools/check.sh accepted on Colab CPU, December 23 2026, 08:19 UTC. Guard OK, audit d6bec22f0dc42c0e7f64608d4ac8a487; main axioms propext, Classical.choice, Quot.sound only.
- SHA256 f07da4c57e5237cc9bd42d7a8faf49b22c42dbd3c5db15a0fc863777a44a242e; Git blob 2b8834388c0dab3e8fd8fff205bcf9254fda6351.
- Timings: lint 0.49s, prepare 0.27s, stage 6.90s, build 394.65s, Lean 157.36s, audit 0.17s, total 559.84s.

Online review pending; this is an accepted local stock reduction check, not a solution to the original conjecture or an official merger.
