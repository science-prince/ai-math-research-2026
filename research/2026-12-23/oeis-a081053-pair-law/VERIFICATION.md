# Verification

Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 was run with --stdin --threads=1 --trust=0 -DwarningAsError=true. Exit 0. There are 34 distinct axiom reports; only propext, Classical.choice and Quot.sound or no axioms. Finite local sums use kernel decide, never native_decide. Integer arithmetic and finite product cancellation only. Does not Lean-formalize the analytical limit theorem, prior circle-method input, density/tails or eventual mathematical conjecture.

Independent Python executed isolated, exit 0. The local unit-pair enumeration and the Legendre/hyperbola method agree; independent Ramanujan inclusion-exclusion and multiplicative local formulas agree. CRT moment grids check exact numerator equality; 32768 prior control and the illustrative restricted box are finite examples. See logs for checked counts. No floating point is used in the replay.

Replay: bash replay.sh /absolute/path/to/pinned/lean. Packet SHA256SUMS checks each payload file before any rerun. Root should independently rerun and audit source before filing.
