# Exact accepted-source dependency replay for A194697

This local reproduction is not a submission to the Left to Solve checker.
It replays already accepted source for A194433 and links it to the new
oblique-room bridge. Do not count these old A194433 proofs as new results.

1. Stage the byte-exact nine-file source bundle `Wider70-LegacyExactInputs.zip`
   (515,633 bytes, SHA-256
   bffa86e4906b12f3552017f868273484610ba77bb052528930256f3dadc0dced).
   The original source and its two ancestor modules must be placed in their
   canonical `OMAStatements/` and `OMAReductions/` paths. The four legacy
   proof inputs are under `accepted-proofs/` in the ZIP. No Drive account or
   unrelated notebook state is needed to reproduce.
2. `python3 LegacyReplayPlanV1.py Wider70-LegacyExactInputs.zip` gives a
   read-only source fingerprint/order manifest. Add `--out NEW_DIR` to
   materialize the wrappers and local audit modules. The planner first checks
   all four accepted source sizes and hashes, refuses a questionable private
   name crossing, and preserves the original proof text with only an enclosing
   namespace, the original solution renamed to `solution`, root scope opens
   copied, and explicit dependency imports at balanced closed-section cuts.
   No private name promotions were needed. The H2 manifest exactly matched
   the six source descriptors observed in Colab cell 132.
3. Use the exact Lean 4.33.1 toolchain and compatible pinned Mathlib under
   Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
   Compile the canonical original A194433 statement, R1, and R1.H1.R1 in
   order; the original statement’s placeholder warning is not a proof
   dependency. Compile the four local namespaces serially with
   `lean --root=PACKAGE --trust=0 -j1 -M7500 -o NAME.olean NAME.lean`,
   with PACKAGE and dependencies on LEAN_PATH. Submit no local wrappers as
   official solutions. Run each audit with `-DwarningAsError=true` and accept
   only standard axioms, no `sorryAx`.
4. H1 is the bounded monolithic exception: a 7,500 MB Lean cap produced
   `lean::memory_exception` (exit -6, 217.231s). One monitored 10,240 MiB
   pass compiled the same exact H1 wrapper (e68038f8ba79a2c34f64af010f622d7ddbbc79afbc4325e72075a93ce9ccec39,
   517,554 bytes) with exit 0 in 452.435s, peak RSS 8,489 MiB, minimum
   available RAM 6,498 MiB, no resource guard intervention. Raw compiler
   output SHA-256 7566ff11d55164d8f168d67a878813112b8746fa484305e226123ad724a87730.
   Strict standalone audit took 63.896s, exit 0, exactly the standard three
   axioms. Verbatim 89-byte receipt `RoomInput1Audit.log` has SHA-256
   77c9304b11320b3381a888e44364401d7617aa8d496e3751bbac8bf917fb5f50.
5. The original monolithic H2, H3, H4 at 7,500 MB also exhausted Lean
   memory, not type errors. Closed-section replacements preserve source
   commands except imports/namespace/alias and compile as H2 six modules,
   H3 five, H4 five. Initial H2.Step01 exit 0 in 98.117s, exact source
   SHA 6762b744df66ed671138c3f74e9513c70526c66e6d1386b5385e994eab053768,
   output SHA 606af5afbe37f28e9da965cb2965a90523cb15fcdc82b2e7fe88b1c28cad0b2f.
   Later actual statuses remain live: this file is a checkpoint, not a pass
   claim for unfinished reads.
6. With four exact inputs, apply `Wider70ExactLegacy.original_from_legacy_inputs`
   to prove exact registered A194697.R1.H1. To also close its exact full
   original statement, use the previously accepted top-row H2 recurrence and
   A194697 R1.main; the separate `CatalogueFinishV2` check remains pending at
   this checkpoint. Verify a final joint theorem and its axiom audit before
   claiming closure. Official full checker and actual registration of #393490
   remain separate criteria.

Credit upstream A194433 authors for the pre-existing four supporting
arguments, @yxchen-leo for A194697's pre-existing top rows, Qwert-ly for
the original narrow reduction, and @thematthewdunlop-cpu for the exact
A194443 side boundary input.
