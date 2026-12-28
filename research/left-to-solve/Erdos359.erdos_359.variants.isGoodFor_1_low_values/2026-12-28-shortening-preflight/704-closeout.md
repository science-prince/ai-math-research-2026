# Erdős 359 shorter proof revision 704 — verified preflight, stock pending

The 763-character revision archived in personal PR #447 remains valid as a preflight. The 704 revision is smaller and finished strict mirror replay faster. Neither has been run with the pinned Mathlib stock nor submitted upstream by this worker.

- Exact draft `704-stock-DRAFT.lean`: 1,308 bytes, SHA-256 `23ea223a4431003920770e1eb3e8e50bacffc17f371ebc6bac351bbacb443f0e`.
- Full interval/image mirror `704-strict-mirror.lean`: 3,309 bytes, SHA-256 `84673080313ad4ff705d6074c04503aa9f4ee67638f809cebb0fa75460f6291a`.
- Same target, baseline proof blob `40ac828e4b05c355ff366f8d901af1a251116ad9`, and official comparison script `9831b8e4970754a481762df718d2477f6720abf1`. 704 vs 861 is 157 characters / 18.23% shorter. 713-character variant using branch-restricted `grind only` also passed the mirror in isolation; 763 is the relatively conservative fallback archived in #447. Do not try 672/694/698 from experiments: localizing the finite certificate triggers irrelevant E-matching and failed the strict mirror.
- Improvements: factor out the next value in the finite certificate, use a single shared proof search with names specifying exactly how closed intervals contribute, keep both least-value directions and exact index image. `Finset.Icc_eq_empty` is the pinned alias at Mathlib/Order/Interval/Finset/Basic.lean:103 of the implication `¬a≤b → Icc a b=∅`; other stock dependencies as in the 763 validation note. The finished source uses none of the experiments that failed. Actual kernel acceptance of official stock is still the hard gate.

```
Lean 4.33.1 --stdin --trust=0 -j1 -M2300 -DwarningAsError=true
'Erdos359Mirror.mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos359Mirror.mem_Iic' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.Icc_eq_empty' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.sum_congr' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.Erdos359Mirror.P' depends on axioms: [propext, Quot.sound]
'Erdos359Mirror.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos359Mirror.exactImage' depends on axioms: [propext, Classical.choice, Quot.sound]

--- official prooflen OLD NEW (verbatim tool source) ---
elapsed=0m4.519s
shorter 704 861

--- official lint --code ---
{"ok": true, "checked": ["/dev/fd/3"], "errors": []}

mirror=0 official_prooflen=0 official_lint=0
stock 1236 1308 23ea223a4431003920770e1eb3e8e50bacffc17f371ebc6bac351bbacb443f0e
mirror 3309 84673080313ad4ff705d6074c04503aa9f4ee67638f809cebb0fa75460f6291a
next #95 prooflen 612
```

## Rotation recommendation, not started
Among nearby low-difficulty shortlist items, #95 `Erdos1171.erdos_1171.variants.mono_k` is a bounded manual-shortening target; not an open original Erdős 1171 problem. Official main proof blob `6b5a0c63a2b7c15d67eac0d648001e468530327b` measures 612; threshold is ≤581. Historical science-prince #269888 merged. The only exact open PR surfaced (#251800) reports a 622-character proposal against an older 656; it does not overtake current main by length, and its palette-inclusion trick must not be redone as if novel. A real alternative would eliminate repetition in transporting order type / cardinality or remove universe transport if the pinned theorem enables it. Assign only after current official brief and ordinary stock availability are confirmed. No research started and no filing. Original #16 A020495 is not a low-difficulty shortcut: exact fixed-convergence H1 already has another contributor's open #326399; remaining diagonal H2 in the accepted reduction is substantially deeper, not a finite computation.
