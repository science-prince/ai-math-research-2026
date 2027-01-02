# Finite cubic child: complete local shared-period lane replay

**Local Lean certificate component, not an official H2 proof.** For the exact bounded child `mse-3202090.R1.H2.R3.H1.R1.H2`, 5,138 old modular-mask occurrences share 874 genuine modes. The key is `(ℓ, e mod gcd(360,ℓ−1))`; the 69 moduli do not exceed 2,161. Separate integer enumeration matched all old physical masks and audited 43,692 proposed residue tags. This numerical provenance is not required as a trusted assertion by the Lean proof.

The new Lean certificate directly validates every set lane bit by an ordinary one-, two-, or three-lift modular exclusion and transfers it by congruence. Its mathematical soundness is independent of the old packed powers and phase-mask source. The actual pinned Lean 4.33.1 runs were:

| Check | Result | Wall | Sampled peak RSS |
| --- | --- | ---: | ---: |
| Direct soundness and retention theorems | EXIT 0 | 1.263 s | 508,480 KiB |
| Four full mode lists (104/136/200/250; 146 distinct modes) | EXIT 0 | 14.811 s | 568,512 KiB |
| All 874 numerical modes and all 120 phase agreements | EXIT 0 | 107.351 s | 698,352 KiB |

The displayed dependencies are the standard `propext`, `Classical.choice`, and `Quot.sound`. The 120 checks are phase-agreement/mask checks, not 120 complete grid proofs.

The next complete V6 source draft was 1,784,745 bytes versus the exact 1,894,400-byte lint limit, and its exact original `--batch-lint-only` run exited 0 for the prescribed `OMA.solution`. SHA-256 of that draft is `91fea5ae1d73de82b1b3b9d9395d5ece03f088bfbb252af1f1ebdebe6474c0e4`. This is explicitly lint, not an original stock theorem acceptance. That source is distinct from the recorded V4 rejection.

Additional **offline arithmetic**, not kernel timings: all 462,226 existing arithmetic calls reduce to 66,213 distinct checked residue slots within 7,057 modes with zero failed reductions. A design experiment promoting masks to the prescreen removes 202,815 of 312,040 old candidate rows using 512 modes, or 252,212 using 1,024, preserving the old exact candidate witnesses for survivors. The 1,024-mode design leaves 59,828 rows before a stronger composite filter. New full-coverage Lean proofs for this promotion remain separate.

`lean-and-numeric-certificate.tar.gz` contains the source for the local replays and numeric provenance; SHA-256 `6fb8068ef64426b75f29d97f0846299df61d84be8647dcc362f795d3ba8af9d9`. The local source uses the existing verified finite arithmetic modules `FastKeys`, `SavedPrimeScreen`, and `ShortPeriod` from the previous implementation. All reported timing and lint files are included without replacing the original results.
