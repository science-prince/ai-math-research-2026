# Original comparison gap and exact wheel-slice bridge

A strict Lean 4.33.1 --trust=0 --threads=1 check exported the generic theorem that reconstructs the original checkProgression predicate from small modular coprimality slices and discards only tail portions provably beyond the cutoff. It also proved the unchanged original cheapGap for n=29,204 and three actual width-32, -64, and -128 slices of the first progression. Exact runtime was 5.645 seconds, peak aggregate RSS 2,190,824 KiB, no guard or diagnostics. All eight printed declarations used standard axioms only. The output module is 119,864 bytes, SHA-256 13c8789bc3cc0ae0ae44bd4d357f61da7dc56425da54c92f3bdf6efd9ba74837. The markers were observed in batches, not reliable per-width timings.

Independent arithmetic checked every one of 20,982 wheel-admissible cells under several exact blockings. Widths 32, 64, and 128 correspond to 1,520, 760, and 380 blocks, respectively; maximum modulus bits 482, 793, and 1,373. These counts are exact replay, not kernel validation of those whole block sets.

**Scope:** three Lean wheel slices, generic bridge and original gap only. No complete wheel, hard-row comparison, new H2 case, official stock check or submission.
