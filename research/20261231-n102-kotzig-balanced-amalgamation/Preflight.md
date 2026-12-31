# Exact target and duplicate checks

Checked 2026-12-31 before the personal archive.

* Queue: N102, Find a proof, Kotzig cyclic tree decomposition. Exact still-open OMA leaf on the checked main commit `dea2f27f60fd219808c41c89d4a5d924f1ba6567`: `KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1.H2`.
* The [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/dea2f27f60fd219808c41c89d4a5d924f1ba6567/reductions/KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1.lean) is present and declares for this H2 a tree of more than ten vertices, excludes the elementary path/star/double-star patterns, assumes a vertex of degree greater than three, and asks for an injective vertex map into `Fin (2*n+1)` with injective directed-dart differences.
* At the immutable main commit above, `proofs/KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.lean` and `reductions/KotzigConjecture.kotzig_conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean` both return 404; open PR searches for the exact target and original statement string returned no entries. Broader keyword results were checked by changed files: #134858 is a different asymptotic-Arxiv target, #402825 is GracefulLabeling R4.H2, #185782 only changes an Erdos103 file despite its batch title, #408943 only changes an OEIS note, and #248894 is a different Ringel target. None changes the exact leaf.
* Personal archive PR searches for Kotzig and graceful returned no matches. The branch was absent before creation.
* This personal archive is solely a **research stage**. The cyclic theorem proves the stated compositional subclasses, not any complete official leaf. The noncyclic extension and the local Lean arithmetic are separately scoped. There is no official PR and no OMA stock checker claim.
