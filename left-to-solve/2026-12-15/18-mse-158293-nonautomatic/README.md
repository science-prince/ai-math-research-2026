# Finite-automaton obstruction for the fixed MSE 158293 orbit

For the specified seed 2, the [paper and reproducible Lean supplement](MSE-158293-nonautomatic-paper.zip) show that the signed recurrence error, synchronizing bit, and orbit residues modulo any fixed m ≥ 3 cannot be produced by a finite automaton reading the index in any integer base. The key comparison is one rational evaluation of the error series: at 2/3 the 2-adic value is −9 while its real value lies in [−3,3]. The paper supplies a two-place transfer for automatic words. A separate application concerns the error word of unbounded integral floor/ceiling rational inflation.

Lean verifies the arithmetic, prefix-state closure, and the deductions conditional on the explicitly stated transfer lemma. The transfer itself is paper-only, not an assumed Lean axiom. This says nothing about whether the low parity bit is automatic, what its limiting frequency is, or whether the official collision step holds. No official checker or priority claim is made.

Archive SHA-256: `06979852a1a65eee16adb54dab001eb869373491a54ecd3f1b17bac769c9926d`.
