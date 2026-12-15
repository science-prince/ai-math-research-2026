# Conditional third-row period for A006018

In the two-sided periodic model that starts after all distances strictly below n have been forbidden and none above, suppose the second matching selects at most one long-edge orbit. Then every admissible third matching has period 2n(n+1) (not necessarily least period). The proof uses cycle sign parity and total winding. The package also exhibits winding 3 when two long-edge orbits are selected, so the one-orbit argument cannot just be applied unconditionally.

The [replay package](A006018-conditional-orbits-parity-dec15.zip) includes the mathematical classification, two exact Python audits and eight independently replayed Lean 4.33.1 arithmetic entry points (standard axioms only). This does not cover the actual band induction for the center-2 array. It does not solve the original problem or an official leaf. This is a separate result from the two displacement bounds in personal PR #77.

Archive SHA-256: `ec5aab63f172ab246a18fe18cbea8a8b3285c941d7fa5bd32a9b774e51fbb0e2`.
