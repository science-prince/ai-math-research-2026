# Kernel exclusion of every individually listed D2520 tail

The exact 1,024 listed final candidates (870 distinct grid q values) from the [dual external survey](https://github.com/science-prince/ai-math-research-2026/commit/25ce1ccf5916695e7d35de44982ad1a9a39793f6) have now all been excluded by the Lean kernel. This theorem is unconditional **on membership in the precise checked list**, with no upper bound on the exponent:

```lean
CubicGlobalTails.all_listed_pairs_excluded (p q m : Nat)
  (hit : (m % 2520, q) ∈ tailKeys) : p ^ 3 + q ≠ q ^ m + p
```

**Remaining logical gap:** the Lean proof does not yet establish that all possible cases in the 8,555,538-lane remaining grid land in that list. The exhaustive scan establishing that implication remains externally computed. Thus contiguous all-phase Lean coverage is still 1,920 q-grid lanes / 570 prime lanes. No original stock checker, no official PR, no cloud run or credits.

## Accepted proof and data

A single checked catalogue shares 1,617 forbidden residues across 178 auxiliary moduli. Sixteen exact 64-pair packets check 1,732 refinement branches and 2,359 modular lifts in all. The data and checked list were separately compared row-for-row against the independent sweep TSV (SHA-256 `d0ed0d74b3e31ce031a0945dc8a1c525489e4bf82a29179bb7d13a1dc1a66ebf`), including every `q`, exponent phase, refinement size, auxiliary modulus, period and actually needed forbidden residue.

Actual released Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, compiled **all 38 modules** listed in the independent receipt, with **207 standard-only named audits**; these counts exclude failed attempts. The final assembly EXIT0 in 1.044243530 s, .olean 191,128 bytes, standard axioms only. A separate import typed the exact conditional exclusion and the count: EXIT0 in 0.492599569 s, .olean 10,744 bytes, two standard audits. Final source/log/object SHA-256 are in `actual-receipt.json`.

## Failure discrimination and replay

The old sparse-list buckets 02, 05 were killed (EXIT137) and 14 timed out (EXIT124). The V2 catalogue packs marks into words at cardinality 3 or more, and all 18 bounded buckets then succeeded. V2's initial combined verification tried to re-elaborate the whole appended pack and timed out; the accepted terminal instead assembles 16 already-verified parts logically. Its first assembly had an extra tactic after simplification had closed the goal; that failure is retained and not counted.

Reproduce from `modules/` with the released Lean and the previously archived [GroupVerified premise](https://github.com/science-prince/ai-math-research-2026/commit/52ff1eaec3308a3461057da226bbecbf778f4a5d) on LEAN_PATH; compile CompactTail, TailMarks00–17, TailMarksJoin, TailPacket00–15, TailAll, and TailReceipt in order (the buckets and packets are independently compilable within each stage). The preterminal source generator is archived for comparison; the accepted TailAll.lean uses the distinct proof-only assembly above. To replay the local data audit, position the logs and sources together (per the `modules/` directory), point --compact-original-timing to its archived file and supply the cover JSON and TSV from the dual survey archive. For native binary hash verification also pass --objects to the compilation directory.
