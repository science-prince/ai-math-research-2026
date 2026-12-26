# Provenance and preflight

- Original MSE question 158293 by Generic Human: https://math.stackexchange.com/questions/158293 . The only answer read is an extended numerical comment (6,610 odd terms at 10,000).
- Live root https://lefttosolve.com/p/mse-158293 and H1 leaf https://lefttosolve.com/p/mse-158293.R1.H2.R1.H1 . The latter official brief was retrieved HTTP 200, generated 2026-12-24 08:53 UTC. It states lag-one correlation of second-bit signs for the fixed seed; no exact proof reference was supplied. Generic formalize-a-known-result boilerplate is not proof.
- Official main source blobs retrieved read-only via GitHub around 08:43 UTC:
  - `statements/mse-158293.lean`: `0c4eb36c2d11a8dc5da6cddfd4b3e56f43ae70d0`
  - `reductions/mse-158293.R1.lean`: `1066f2c76d6eed836ac99fbb91b4ec9214a17fd0`
  - `reductions/mse-158293.R1.H2.R1.lean`: `0966b29c66d5e2cd0c2a2d96737c106fb976491c`
  - `reductions/mse-158293.R1.H2.R2.lean`: `87573f86f4ace672e4d636eae57b0c58f8339cbe`
- Root H1 of R1 already merged (#271986), not this H1. Exact proof paths for `mse-158293.R1.H2.R1.H1` and `mse-158293.R1.H2.R2.H2` both returned 404 on main; targeted open base-main title search for the former returned zero results. These are best-effort snapshots, not permanent eligibility.
- Credit @SulkBash (original Lean), @perturbedmuffin (R1 and dyadic shift/pattern math), @dzako (Walsh reduction), @bigdegenenergy (staged entropy reduction) and original public question/Markov observation. Earlier personal results #171, #210, #257, #259, #261 and #302 cover nonautomaticity of richer codes, dyadic entropy/collision rigidity, previous Fourier/real shadow obstructions and exact aperiodicity, not claimed as new. Read descriptions/available paper before research. See PAPER.md for precise scope and citations.
- No lease taken, no website write, no official proof/reduction uploaded.
