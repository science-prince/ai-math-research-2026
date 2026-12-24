# BLOCKED — original #37 MO-138287

- The registered theorem is a Bool edge/length-three statement, not the graph source. Several open proof PRs address it; no attempt to exploit the mismatch or file an official solution.
- The work is undirected. The earlier #303 directed count feasibility does not imply these star blocks work for directed release.
- Scope of Lean: only the supplied kernel proofs (history, scheduling, token capacity/cover lemmas, abstract numerical recurrence and residue horizon). The assembled Mathlib graph-and-real arithmetic theorem, Dijkstra correctness and full implementation equivalence are not submitted as kernel-complete; the full mathematical paper proof and independent exact checks are separate evidence.
