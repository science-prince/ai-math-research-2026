# Verification and replay

Research round Deeper, 2026-12-20, native Dot tools. No Codex app, CLI, or Work task was used. No repository writes were made by this worker.

## Main rigidity stage

- python3 -B verify_rigid_frame.py (Python standard library only). Reconstructs the group from two permutations, verifies all 11,480 triples of the 574-block D, and checks the generated subgroup has 432 elements and point-orbit sizes 18 and 24. Verifies each marked two-design has 82 distinct 5-blocks and exactly all 820 pairs, then exhausts each frame-image search. There are exactly 2,430,480 injective images of a four-point frame for each 41-point link. Exactly 24 and 18 preserve the links respectively, equal to the sizes of the explicitly generated group stabilizers. No heuristic pruning: all propagation is forced by pairs and unique block intersections. The program also explicitly tests the full block set under every surviving permutation. Output: verification-frame.txt.
- lean RigidityBridge.lean, direct Lean 4.33.1, Std only. Kernel checks image_cancel and no_two_rigid_derivatives, each with [propext, Quot.sound] only. No sorry, native_decide, or extra axiom. These are abstract, with block-map and uniqueness hypotheses. The particular design, link group enumeration, isomorphism-type application, incidence-cardinality corollaries, and original existence question are not formalized by this file. Output: verification-lean.txt.

## Known order-41 exclusion (replication)

- g++ -O3 -std=c++20 -Wall -Wextra -Wconversion -pedantic verify_order41.cpp -o verify_order41; ./verify_order41. Standalone C++20. Its search has a satisfiable and an unsatisfiable smoke test. It checks the exact translation-orbit counts, equality of the multiplier class with the full complementary-pair table, equivalence to the published cyclic representatives, and exhausts all eight exact covers independently (452,017 nodes). Output: verification-cpp.txt.
- node verify_order41.mjs, no module or solver dependencies. Independent JS normalization, enumeration, and search traverse every branch for the single multiplier class; a different tie-break is not assumed equivalent at the search-trace level. Its exact cover code also checks a positive and a negative control. Output: verification-js.txt.
- SHA256SUMS covers the sources, writeup, and recorded outputs. It is for integrity only, not a proof certificate format.

These results are practical finite replays, not a claim of a complete formalization or a new priority claim for the order-41 exclusion.

