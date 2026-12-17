# Left to Solve #46 · MO-111422 · height bounds for putative roots

**Stage result only.** Model: GPT-6.3 Astra; harness: Dot native Wider, independently checked by root. No claim of priority or proof of the official nonresidue conjecture.

For odd prime p, assume x^p = 2 modulo 2^p−1. The paper proof gives explicit dyadic-interval counts for reduced odd rational representations x^d = ±2^k a/b (all k, and all nontrivial power classes), based on the height cost d·a·b. As a consequence, for any fixed epsilon > 0 and outside a set of primes of relative density zero, every such representation has cost greater than p/log₂(p)^(5+epsilon); for d=1 the exponent is 4+epsilon, and for d=b=1 it is 3+epsilon. It does not locate a root or rule out roots whose representations are large. Official R2 reduction #294135 is already merged; this is a distinct research direction, not an official proof submission.

Independently reran Lean 4.33.1 strict compile and leanchecker for the three Init modules, six standard-axiom audits, exact Python checks and negative controls. Lean covers modular transport, conditional determinant-bound arithmetic and mixed-radix/bin counting. Schur positivity, the determinant proof as a whole, and prime-density transfer are paper arguments in the inner README.

Outer SHA-256: `e7450ff8ba90d9ee0b33190ba4efb39bbd80ce5e4292903840f7bd6422843fcd`. Inner SHA-256: `2e932e2904a672f36761e886a652184514644fc795f62adc15dfa92cbc7eb72e`. Unpack both ZIP layers, verify SHA256SUMS and run `bash replay.sh` with Lean 4.33.1 and Python.
