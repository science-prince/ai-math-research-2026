# Data-free modular masks across the full remaining grid width

This is checked phase-mask engineering, not a full-grid exclusion. The Lean proof computes the exact cubic image as a natural-number bit word, implements binary modular powering without constructing the huge unreduced power, checks each local period before use, and soundly tiles its periodic forbidden residues across a wide interval. No external table is trusted by the construction. The independent Python oracle computes exact illustrative mask checksums by direct modular powers and cubic images. The checksums are benchmarks, not coverage certificates.

The generic SyntheticPeriods proof was actual Lean 4.33.1 EXIT0 in 2.405228777 s, with 11 standard-only audits. Four separate selected-mask checks also passed under the kernel:

| Master modulus and phase | Width | Auxiliary moduli | Actual EXIT0 time |
|---|---:|---:|---:|
| 120, 2 | 65,536 | 12 | 4.256 s |
| 2520, 1928 | 65,536 | 18 | 30.471 s |
| 120, 2 | 8,554,514 | 12 | 3.857 s |
| 2520, 1928 | 8,554,514 | 17 | 13.914 s |

The 65,536-lane D2520 case includes modulus 2521, deliberately omitted from the full-width D2520 benchmark; the times are not controlled width-only ratios. The output only certifies these computed illustrative words for the stated modulus sets. It does not assert every grid lane is covered, even for those selected phases.

The second recurrent power-table proof also passed, actual 1.973 s / 9 audits. Its dense Array implementation was slower for the matched 12-modulus case (34.588 s at width 65,536 instead of 4.256 s), and the 18-modulus case timed out and did not count. The generic soundness proof is useful independently of this unsuccessful timing approach. A future packed/cache implementation should use the same actual-run discipline.

Raw logs, both repaired source attempts' initial diagnostics, timings, and exact source/log/object hashes are included. Only 2,944 contiguous all-phase q lanes are currently certified. No official checker, submission, remote job or credits.
