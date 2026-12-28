# Validation and handoff for Wider #105, 2026-12-28

Official problem: https://lefttosolve.com/p/OeisA158110.a_2 . Live TXT checked near 21:44 Beijing: ALREADY SOLVED, first proof credited to @philipsaint. Current exact file https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA158110.a_2.lean, Git blob 807b6634da691efdb732901b852e51398b5eb3a7, 559 bytes, SHA-256 8a0fb3ccfd2954e546bdb952e58ee47581db04f912b446382d5b01d77bf36636. Connected science-prince GitHub search and file listing found exact old pending #189889; its replacement reconstructed from the complete changed hunk is 328 proof characters; live main is 277 (official tools/prooflen.py blob 9831b8e4970754a481762df718d2477f6720abf1). Under ≥5% and ≥20 chars, the maximum is 257. The two attempted arithmetic paths do not produce a compliant candidate: simple direct tactics are ≥264 and not stock-replayed, while the 260-char direct rfl-on-convolution draft is invalid as a route because pinned MvPowerSeries multiplication uses Classical.decEq and that finite convolution is not definitionally reducible. None of these drafts should be submitted. The paper route uses a different structure rather than trying to game proof length.

Pinned primary statement file FormalConjectures/OEIS/158110.lean, Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). Exact broader site ID OeisA158110.conjecture agent.txt resolved 404; broader paper account is explanatory only. OEIS exact search result matched `1, 2, 130, 44739500`; original credited Sela Fried proof arXiv:2607.24832 §3.3, Theorem 43. Received Mathlib source is available for API inspection but not compiled; no external runtime retries or writes, no official verdict.

Each Lean file checked separately via Lean `--trust=0 -DwarningAsError=true -j1 --stdin` (Cube and OrbitPolynomials additionally `-M2300`):
- Partition.lean: EXIT0, shell real 2.000 s. One audit [propext, Quot.sound]. Partitions lists successively by class; avoids assuming the total is divisible.
- Cube.lean: EXIT0, shell real 21.903 s. Eleven audits: three axioms-free and eight with permitted axioms; the rational calculation uses [propext, Classical.choice, Quot.sound]. Representative orbit counts 2/7/14/23, colorings 2/14/56/184, matches coordinate encoding independently. Cube first attempted by direct fold and ordinary decide (kernel memory limit); discarded, no verdict claimed. The successful new route packs the index permutations as three bit exchanges and checks against the defining indexed action by decide +kernel, not native_decide.
- OrbitPolynomials.lean: EXIT0, shell real 2.511 s. Three audits [propext, Quot.sound]. Exact universal integer divisibilities q arbitrary, by a modular polynomial reduction and exhaustive residues 0..k−1.
- audit.py: EXIT0, shell real 0.086 s. Independently permutes tuple-coordinate colors, counts orbits and compares integer Euler product with rational log-derivative recurrence (325 coefficients). Packet hash d3f2cce7aa3e740fda7623825efba4fa30b581c4ca0ee5f0850d9b05d7094b75.

Artifacts (UTF-8 bytes and SHA-256):
```
Paper.md 6331 bb7d1125a24e61f78c29eb6cf5af0b7c1521d9b09ea768364a052c941e88e757
Partition.lean 2051 9fbc06939237f2374eb9bc5ae7b69e10168cce0083da890f7f71cc6a90010dcd
Cube.lean 3272 b52a7e92019eee04462ac3c6a946426c498fbeb434331ad27a290693f8ea6525
OrbitPolynomials.lean 2503 00d099d3bad84cbea4d3fbb43c1187c760ad2960129b258a9e47279528002b0e
audit.py 2934 c9fa52f43b3e5b2d884ae66cb83295d7b7ae3721e696ec1b13be03863a99052b
```

These tests establish the listed core statements and bounded exact replay. They do not validate a replacement of OMA.solution, nor a Mathlib proof of the general period-to-Euler-product argument.
