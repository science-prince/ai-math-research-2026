# Isolated fix candidate for #758's last real-scalar theorem

The previous [actual run](../20261231-cubic-590-stage-a-circleci-758/README.md)
remains FAILED. This archive has **not** been remotely run.

- Qualify the two old/new overlapping names as
  `Cubic590Numeric.wNum`, `Cubic590Numeric.wDen` in the final
  theorem only. The general `Cubic645RealScalars.log_lt_from_lower`
  is explicitly named.
- Check the positive width numerator and denominator separately
  with `decide +kernel` and pass them explicitly. A local
  `maxRecDepth 3072` guards this width-only adapter; it does not
  change other declarations, statement mathematics, source
  constants, or any axiom audit. All bytes before the final
  width theorem and all 11 print commands are identical.
- Local Init test EXIT0, 5 s, one standard-only audit. The fixture
  imports both conflicting *namespace bodies* in the same joined
  Init source; with explicit arguments, the exact width cap
  fits the generic argument interface of the old accepted
  logarithm lemma. This does not itself apply that real lemma.
- If independently authorized later, the minimum complete module
  test is still the identical five inherited submodules + accepted
  590 Numeric + this one repaired RealScalars byte sequence.
  The previous environment has no persisted custom objects.
  The last actual job took 137 s (84.164 s cache, 27.592 s Lean
  stage), so the same 180 s / 60 Free-credit hard cap would
  remain realistic, with no B/C, first error stops, and no
  automatic retry. No live balance or new job asserted here.

Candidate SHA-256 `6c7045b6d7b4a4ab4b1245348518c3a67bb6603a6e601cd78d44caf7493205dd`.
