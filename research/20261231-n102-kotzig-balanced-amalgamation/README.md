# Kotzig cyclic tree decomposition: balanced rooted amalgamation

**Research-stage archive.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31.

The [paper](Paper.md) uses Hall's known permutation theorem to route a balanced multiset of module roots onto a cyclically labeled skeleton. A mixed-radix labeling then yields a complete set of signed differences, without coprimality. It also treats heterogeneous modules with matching `α` interfaces, nonsplit odd-order abelian group extensions, and an exact count of admissible labeled loads. The balance condition is not necessary for a tree's cyclic labelability.

* [Official/duplicate preflight](Preflight.md).
* [Python](audit.py): exact finite permutation, load count, connectedness, and dart audits.
* [JavaScript](audit.js): independent composition counts and every translated edge for three assemblies.
* [Lean](Arithmetic.lean): four general digit lemmas plus five finite certificate claims; [actual exits and logs](RUNS.txt).

This does not solve the arbitrary official branched-tree leaf and was not sent as an official submission. The local Lean proofs are not a formalization of the full paper.
