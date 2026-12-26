# Hard n=29,204 modular arithmetic and assembly boundary

These are **partial** Lean audit logs; both full fixtures were interrupted by their 3.5 GiB aggregate RSS guard and produced no compiled module. Neither has any strict old-coprime-gate or H2 case credit.

- V5: verified seven numeric groups covering thirteen exact coprimality factor blocks, plus the separate divisibility gate, all with [propext]. All eight printed by 2.01 s, sampled 2,198,196 KiB. The process stopped after 15.181 s as later assembly reached 3,671,548 KiB. No diagnostic or final modular/old-gate audit.
- V6: byte-identical arithmetic declarations, replacing the broad concrete simplification by typed append proof applications. In addition to all eight numeric audits, typed allGood and blocksGood printed standard-only by 3.214 s at 2,234,596 KiB. It stopped at 17.401 s and 3,693,076 KiB while attempting the remaining unsplit proposition. No diagnostic or final old-gate audit.

The observations isolate the remaining expensive boundary after individually certified modular arithmetic and typed block lookup. A separately staged direct theorem uses common divisibility and the individual Coprime block proofs, not an intermediate giant unsplit residue proposition. The contiguous H2 count remains 6,304 (other archived verifications).
