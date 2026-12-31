# 645 threshold roots and exact scalar endpoint seeds

Two new independent strict local checks on stock Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), one thread, stdin.

| Exact appended module | Exit and wall time | New audits |
|---|---|---:|
| CubicThresholdConjugates | 0 / 34.554034545s | 3 standard only |
| Cubic645EndpointNumerics | 0 / 6.284923695s | 6 axiom-free |

The threshold root packet goes beyond a numeral substitution:
for any ordered-field threshold T≥2 the actual Cardano
construction now works under q≥T³, reusing the same radical and
complex-operation interfaces as the successful older proof.
`packet_645` specializes the actual conjugate packet (including
the common norm identity) to T=645. A future Mathlib wrapper
can use the previously verified `ConcreteRoots.realRadicals`,
real embedding, magnitude and complex operations directly rather
than proving new radical existence.

The second accepted module checks exact integer witnesses for the
645 shape and capacity inequalities, root-log and terminal scalar
constants, the 645 and 12.9 exponential upper checks, and eight
exponential lower checks through positive Taylor terms. It includes
the exact split from the actual rounded row budget .602610 and
four other strict bounds to 10.976672<10.9767<10.980589025. This
does not yet imply a Real.log theorem inside Lean: one still
needs the real casting/Taylor bridge and larger analytic splice.

Exact source SHA-256:
- Threshold roots `ef62a1188bdc7492ac3369cad4cc0a47d6792b60a272ae6b97b7dfbe665b41af`.
- Endpoint numerics `56e310f1eca401c5566ac4f6bccdae9dce135c0e5599a971c59c8a21c31a1656`.

No Mathlib executable check or external job, q scan, complete
645 analytic Lean bound, or official submission is asserted.
