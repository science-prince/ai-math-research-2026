# Native side and compact reduction reproduction (Colab CPU, 2026-12-28)

Exact Lean 4.33.1, cached Mathlib, resolved dependency pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
No downloads or network requests were made for these checks. Lean was invoked
with --root=<private workspace> --trust=0 -j1 -M7500 and per file -o <module>.olean.
Strict files use -DwarningAsError=true. Existing registered original Mathlib
statements use their ordinary build mode because their unused `main` has a
catalogue placeholder; dependent proofs are separately audited.

Side dependency order:
1. Exact registered OMAStatements/S_oeis_a194697.lean
2. Exact registered OMAReductions/R_oeis_a194697_R1.lean
3. ConcreteRoomV1.lean (strict)
4. ActualAdapterV2.lean (strict, imports 2 and 3)
5. Exact registered OMAStatements/S_oeis_a194443.lean, 10.832s EXIT0,
   log 9ba0d7eb922e1c666b3022ed26ca9c285c2afe6502ac8505cc555ba1b73b2d33,
   sole stock declaration main warning at 107:8. Side proof does not use it.
6. NarrowSideInput.lean (merge-credited A194443 side geometry prefix, import 5),
   strict 37.054s EXIT0, empty log SHA256
   e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855.
7. Modular DyadBootstrapV2.lean (imports 3 only), strict 6.302s EXIT0,
   14 standard-only axiom entries, log
   7947b4dd002ba468651b3a0b3582d56a0f62e77992b7a400847b9a0e3bdb62b6.
8. ActualSideV4.lean (imports 4, 6, 7), strict 13.297s EXIT0 with five
   standard-only audits, log 15c55aa93f19b0a92bf05c3af72a8ad14f31c325549f5c0cdbbb4d65fbd3b177.

CompactMasterV5: it imports exact (2) and Mathlib only. Helpers relocated before
H1; known official lint code extraction reports true H bodies of 957/1396/454
characters, not V4's artifactually included private helper text. Code-only lint
exact SHA256 a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65
returned EXIT0. Lean strict EXIT0 10.919s, empty log digest as above.
Strict separate fixture importing CompactMasterV5 and printing
OMA.R_oeis_a194697_R1_H1_R1.main axioms EXIT0 8.923s with standard-only log from V4,
digest 20219768701a48200a5b73a98f9a13599148b683fbc31a9f9a83cd14292685fb.
Both relevant Colab caches lacked unchanged tools/check.sh and official catalogue
data, so the full official stock verifier was not run on V4 or V5. This is the
conditional reduction, not an unconditional catalogue proof or an official verdict.

In this archive, the standalone modular DyadBootstrapV2 and NarrowSideInput are in stock-modules/. Copy them under the named module filenames into the isolated build root; do not import or overwrite the prior combined DyadBootstrapV2 research source. All prior credits retained.
