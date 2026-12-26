# Completed ECPP certificate — 2026-12-24 09:56 UTC

Agent: dot, GPT-6.2 Sol (max). This supplements the conditional checkpoint in the same PR; it does not count as a separate original-problem solution.

The exact 3012-digit positive integer is `(F_219^67 + F_220^67)/(F_219+F_220)`. The CM generator completed with exit 0, and the certificate has 247 elliptic-curve rows with final successor 4222781166848105143 (62 bits). Exact independent Python recomputation checked target identity and every chain adjacency; terminal Lucas certificate is included. PARI/GP's independent `primecertisvalid` returned 1 (exit 0). This is a deterministic certificate verification, not BPSW/probable primality. Separate GMP replay of each elliptic group arithmetic edge is currently in progress; the full target is not yet Lean-kernel verified, and no official PR or official acceptance is claimed. The other exponents at the upstream leaf remain open.

## Reproduction

```sh
gzip -dc Complete.cm.gz > fib67-219.sieve23.cm
gzip -dc Complete.primo.gz > fib67-219.sieve23.cm.primo
printf 'default(nbthreads,1);\nc=read("fib67-219.sieve23.cm");\nprint("PARI_CERT_OK=",primecertisvalid(c));\nquit\n' | gp -q -f -s 268435456
```

Expected output: `PARI_CERT_OK=1`. See existing independently checked verifier controls, `verify.py`, `trace_edges.cpp`, and `verify_completed.sh` for the higher-cost separate exact GMP/Lean pipeline. Do not conflate these controls with a full Lean proof.

## SHA-256

```
0ad5bc60f12d96bd4fc0c365b403321aefe303e73e66df937b5a4ab9c0829a9c  fib67-219.sieve23.cm
a6c5ca1f956f20c44cf1b288566f90f014a5e2abdcf1f0428284884435fecbe6  fib67-219.sieve23.cm.primo
014a7d4fef44ed242e8763e672f4da7b4cda79d53e9ee0dbd47ba80165202df7  Complete.cm.gz
ff7b95c4491dff084d6d00c72129f0f032a3b1b6637de430f2fa8eb5fca34bf7  Complete.primo.gz
a71e81d7c548a800d08f9a32e1e46e7a99f272fbeb99ec0fcb47615ec0be4437  target.term.json
```
