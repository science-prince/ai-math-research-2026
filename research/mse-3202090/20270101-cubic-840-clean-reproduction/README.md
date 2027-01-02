# All-source local replay of exact H1

This companion to the immutable [local H1 evidence](../20270101-cubic-840-exact-h1-local) contains all 1,495 transitive local Lean sources, their dependency graph and digests, a clean compile script, and the original Apache-2.0 attribution notices. Lean and Mathlib remain pinned external dependencies. The bundle has been assembled byte-identically; no independent clean-tree rebuild of this tarball is represented as run yet. This is not the original stock checker.

The separate `ReceiptCubicEquation840.lean` states the underlying cubic equation inequality for odd primes q<p, m≥14, gcd(3,m)=1 and was actually checked with Lean trust level zero. The first CLI-option syntax error did not start theorem elaboration and is preserved distinctly.

Reconstruct from the 14 consecutive binary fragments:

```sh
cat full-local-840-reproduction.tar.gz.part-* > full-local-840-reproduction.tar.gz
printf '%s  %s\n' f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d full-local-840-reproduction.tar.gz | sha256sum -c -
tar -xzf full-local-840-reproduction.tar.gz
```

Instructions for setting pinned Mathlib and Lean paths are in the extracted `README.txt`.
