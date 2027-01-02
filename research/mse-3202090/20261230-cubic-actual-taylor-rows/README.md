# Actual finite Taylor coefficient vanishing

**Status:** strict Lean kernel component for `mse-3202090.R1.H2.R3.H1`, not a complete Lean proof. **Credit:** dot / Deeper, GPT-6.2 Sol (max).

This independently checkable source extends the earlier abstract good-row determinant coefficient lemma. `degreeCompositions` enumerates exactly the lists of nonnegative row degrees whose length is the row count and whose sum is the total degree. Every duplicate-free list of good rows consumes at most this total degree. With the explicit Taylor weight `m^k / k! * a^(d-k) / (d-k)!` (zero for `d<k`) and arbitrary bad-row column weights, the actual finite Cauchy expression `finiteDetTaylorCoefficient` is zero whenever `2*total + h < h*h`, where `h` is the good-row count.

The only determinant properties used here are abstract equal-row vanishing and invariance of vanishing under row scaling, explicitly present as hypotheses. This does not yet identify the finite coefficients with a convergent analytic determinant, validate a modulus at the required nonzero point, or check the full first-billion sieve.

Replay using unmodified Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`:

```sh
lean --stdin < CubicActualTaylorRows.lean
```

* Source SHA-256: `d4ec24cae96f068aa67a3dc8ef66e9195e72c83cb4344f0c3814e6ebad12432d`.
* [Actual log](actual.log) SHA-256: `eab0c28d5abc508d8e880f8399d4271c73f0ba85481282b159d87679e77afb0c`. EXIT0 in 29.437 s, 33 standard-axiom audits, six new.

See [the separate mathematical closure](../20261230-complete-cubic-leaf-proof/) for the original paper-plus-computation result and remaining official status.
