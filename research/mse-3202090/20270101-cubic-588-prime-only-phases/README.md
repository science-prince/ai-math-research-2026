# MSE-3202090 H1 · 588/840 exact fine phase checkpoint

The exact official target is `mse-3202090.R1.H2.R3.H1`. The pre-existing original reductions are credited; the analytic upper bound is `q < 590^3`. This stage checks 30 new coarse classes modulo 360, so the previous 378 plus their seven-way fine refinements reach 588 of 840 legal residues modulo 2520, within the original H1 hypotheses, including `m ≥ 14` where needed. This stage is an exact partial exclusion. It does not establish the remaining H1 cases or stock-checker acceptance.

`MidCombined.lean` binds the exact finite-to-original bridge and `Receipt588.lean` independently type-checks the result. `actual-receipt.json` reports names, axiom sets, source/log/object digests and independent C++ checks. Prime screening, residue-image caches and prior accepted proof stages are upstream prerequisites. No unchecked Python or C++ output is taken as a proof: the Lean kernel checks the concrete finite witnesses and coverage separately.

Replay using the toolchain and source pins in `actual-summary.json`, all accepted upstream module directories in `LEAN_PATH`, and prime-mask raw artifacts in `../prime-screen/full`. Then run `LEAN=[pinned lean] bash replay.sh`; it fails on any unsuccessful proof. Recorded elapsed times are historical. Restore the previous 378-class archive before rebuilding this one. No new CI or Colab compute.
