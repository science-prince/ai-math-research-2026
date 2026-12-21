# Left to Solve #52: prediction error across coalescing spectral lines

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

Uniform no-gap Gaussian-pilot analysis and a colliding-line staircase. With two equal lines, no white floor and unit noise, the leading expected error coefficient is 2 for separated lines, 4 in the intermediate sub-Rayleigh regime, and 1 when the lines virtually coincide. The critical spacing gives an explicit transition. A half-turn fixed gap shows an even/odd second-order oscillation. These are different sequences of experiments, not monotonicity in N for a fixed covariance. The stochastic estimates are paper proofs. Seven strict Lean 4.33.1 Init modules (52 theorem declarations, 11 printed axiom reports) verify exact ridge and tone computations; fresh root kernel replay and independent diagnostics match the worker log.

Outer SHA-256: `5e9c64e6f9ac38072a2d4d06f636caa075e4f4f64f8d89aed1e3cfe0c67db743`. Inner SHA-256: `dd6abd3ddc78d0fba8512dd59b08f17621aa79c832ed70728ee1724e2a409fbc`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
