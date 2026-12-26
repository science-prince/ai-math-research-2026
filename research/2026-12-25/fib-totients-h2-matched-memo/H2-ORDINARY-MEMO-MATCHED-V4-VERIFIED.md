# Exact old versus memoized ordinary Lean check, 126 already-proved rows

Control input: n=11,061,…,11,188 except the two nonordinary residuals 11,084 and 11,131. This gives 88 basic and 38 dyadic rows, split in eight blocks on a shared hashed .olean. Both scope manifests pin the same shared data artifact, imports and input indices; the corrected V4 manifest references the original V3 scope hash and actual old receipt. Old and new use the same pinned Lean 4.33.1, strict trust, single CPU and data artifact. The new path includes its eight per-block literal rank certificates and formal equivalence. The common setup is excluded from both verification times.

| Phase | Strict Lean exit and expected audits | Wall seconds | Peak RSS KiB | Available at start KiB |
| --- | --- | ---: | ---: | ---: |
| Shared data | EXIT 0, definitions only | 7.663 | 2,166,708 | 9,296,860 |
| Old baseline | EXIT 0, 8/8 clean | 13.895 | 2,434,924 | 9,342,524 |
| Memoized V4 | EXIT 0, 17/17 clean | 14.979 | 2,324,380 | 7,900,216 |

All audited used axioms are standard, and no diagnostics were present for these three phases. The prior V3 new path failed a syntactic tactic audit; it is superseded, and its timing is not evidence of acceleration.

One actual pair therefore measured 1.084 s more wall time (+7.8%) and 110,544 KiB less peak RSS (−4.54%) for the memoized path. Background memory conditions differed, and this single pair is not a speedup or a whole-range performance prediction. Keep the existing old ordinary route as the throughput baseline, retaining the new verified method as a memory option if warranted.

The shared-data, old, and new physical .olean fingerprints are recorded in their respective exact actual receipts. The proof and artifacts affect **zero new H2 comparisons**. This is not a stock verdict, an external submission, or a completed H2 proof.
