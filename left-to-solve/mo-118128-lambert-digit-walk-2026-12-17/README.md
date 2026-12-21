# MO 118128: Lambert matrix denominators and a carry walk

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

For Lambert two-column prefix matrices, the paper establishes sharp all-index p-adic denominator growth and a joint carry-driven limit with correlation −√3/2. The deterministic arithmetic core independently passed strict Lean 4.33.1 (8 Init modules, 57 named axiom audits), leanchecker and exact integer controls (including 10,560 matrix valuations). The infinite valuation and probability results are paper-level; no general affine regular continued fraction classification or H3 proof.

Outer SHA-256: `511396a0c04a09bb3eea734b342d259d9a705a05ebf6d6f6e4542c7ba392e3e0`. Inner SHA-256: `5479eaf1a75fa2e5a34eb72548ed9e173b123c3772ee5ad4d46abac208c30f0d`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
