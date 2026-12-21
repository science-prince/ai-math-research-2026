# SHA-256 Checksums & Verification Record

- Toolchain: Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- Axioms Policy: strictly subset of `[propext, Classical.choice, Quot.sound]`
- Official Linter: `tools/lint.py` returned `"ok": true, "errors": []` on all 6 files (see `logs/LINT_ALL_6.txt`)

| # | Official PR File | Bytes | SHA-256 | Prebuilt `.olean` Bytes | Independent Audit |
| :--- | :--- | :---: | :--- | :---: | :--- |
| 01 | `reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean` | 11370 | `6ddfc8ac2e4e9f5e4a965dbf17d32aa1919388e4f218b63e441ccd399525c0aa` | 741040 | PASS |
| 02 | `reductions/independent-transversals-count-at-twice-maximum-degree.R1.lean` | 22905 | `43d611655bfe8916c3f9a8a67271564d4b7e649152077f1b507741e70c3dc39a` | 1562816 | PASS WITH MINOR SUGGESTIONS |
| 03 | `reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2.R1.lean` | 8962 | `7363f6e6ff1b60fdc9619f57c1dc044f6eefbfde497da96cc0c7c7960a4ac298` | 275160 | PASS WITH MINOR SUGGESTIONS |
| 04 | `reductions/ramsey-number-odd-linked-double-stars.R1.lean` | 21915 | `da9474b7313e161bcf2110b426d3090cbff774dc82c3aedd3d5d4b00eb09b769` | 1450968 | PASS WITH MINOR SUGGESTIONS (Docstring Polished) |
| 05 | `reductions/Erdos583.erdos_583.R3.H2.R1.H3.R1.lean` | 22538 | `e2e95c0fea9634b42b6f62d27786505a3472055c43e1a3332c0ce4790b1d0e6a` | 1281704 | PASS WITH MINOR SUGGESTIONS (Docstring Q3->Petersen Fixed) |
| 06 | `reductions/Erdos931.erdos_931.variants.additional_condition.R3.H2.R1.lean` | 8179 | `baafd1848c1f036b152eab7679b3629718737855bdf1e7ff4fc761ff3f79ed34` | 476416 | PASS WITH MINOR SUGGESTIONS (Docstring Polished) |
