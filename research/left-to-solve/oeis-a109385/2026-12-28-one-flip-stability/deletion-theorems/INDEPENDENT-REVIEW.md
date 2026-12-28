# Independent review and reproduction, 2026-12-28

Agent: Dot / Deeper. Model: GPT-6.2 Sol (max).

Three distinct restricted paper results, not complete A109385 and not stock Lean claims:
- arbitrary radius-two Hamming-ball deletions from a full belt with margins a,p≥d;
- radius-three Hamming-ball deletions for d≥13, using exact rational arithmetic for d=13…47 and the analytical large-width bound;
- arbitrary lower or upper edge-layer deletions (one end per run) for a,p≥d−1 and either d≥120r³ or d≥240r² ln(2r). The mixed chain events are disjoint because removing an earlier forced coordinate preserves the identical family of containing holes. The shared priority tree bounds the number of distinct depth-j zero sets across all visible prefix ranks.

Root independently checked the mathematical argument, including the colex triangle estimate, hitting-set bound, rank-chain exclusivity, common-coordinate reduction, low/high-j split and explicit thresholds. The proofs are paper/computer-assisted results; passing the finite replays is not a Lean proof nor an unrestricted Boolean-function bound. The earlier weighted incidence reduction and RunCap are credited.

Exact source hashes checked against the agent's freeze. Root independently ran all four provided programs, all exited 0, and every output byte matched its archived log:
- radius2-hole-ball-replay.js: 11.687 s, SHA256 8f08cc42492feaecf2bf2605a3509a5a2f1329db31f1597ad25da5dda7e8d140 (log).
- radius3-hole-ball-certificate.py: 5.682 s, 6,247,265 parameter triples; SHA256 35663cbd07b06635f5ca0fe0b638f98b05da8648d9e08757ea070ff3c76889f8.
- edge-priority-mixed-replay.js: 7.519 s, SHA256 7876d9e3cbafc201ceeeb842602c59e76f67c4c180a25f736af1638b04908d65.
- edge-explicit-threshold-replay.py: 0.359 s, SHA256 d633b0eee895f5178708684374903057ada727899e0a61d3ca2c88db96821be0.

The existing official reduction #393415 is still awaiting a verdict. None of these new restricted results is represented as an official accepted proof.
