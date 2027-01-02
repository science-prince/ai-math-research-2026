# Static splice repair after CircleCI #723, not yet kernel checked

The original failed run is preserved under
[the unchanged run archive](../20261231-cubic-750-circleci-723/).
The three files here are unrun Lean drafts. No new external job or
finite sweep was executed, and this is not a stock submission.

- `Cubic750YoungProduct`: only the private `halfLogPoint` proof changes.
  Write the negative as `-(3/5:ℝ)` for `Real.exp_neg`. Use a directional
  `calc` for the identity `v² = C*((v²/C−1)+1)` and multiplication of
  the tangent inequality, not a global inverse rewrite. The remaining
  square inequality is delegated to the existing positive exponential
  integer-power theorem and the exact Mathlib `sq_le_sq₀` lemma.
  Public statements and all four axiom commands are unchanged.
- `Cubic750RealMoments`: keep the prior unrun association correction to
  the fourth-moment right side. Add the missing second congruence in
  each cast-of-list-sum proof so that `funext` receives a function
  equality rather than a list equality. The small independent
  `congr-scope` Init probe actually passed: its stdout shows that the
  first `congr 1` leaves `List.map f xs = List.map g xs`. This is a
  tactic-scope diagnostic, not validation of either Mathlib cast.
- `CubicPlain750Polynomial`: keep the earlier unrun one-lemma name
  correction to `div_mul_eq_mul_div₀` for the real field. Centering,
  widths, signed permutation/injectivity, and all statements stay as
  previously frozen.
- `CubicPlain750Endpoint` and `CubicPlain750ConditionalAnalytic` remain
  byte-identical to the original drafts. Their exact root threshold,
  selection density, (P/Z) correction, and final constant signs were
  checked statically. The rational debt bound is approximately
  (6.498883296816<6.5). The exact final scalar margin is
  (338361/40000000).

Remaining risk is Lean elaboration in real coercions, list rewrites,
and the still-unrun downstream wiring, not a demonstrated false
mathematical inequality. The next useful isolated validation would
stop after YoungProduct, RealMoments, and Endpoint; the conditional
and final polynomial-application stages are intentionally later.

See [exact source SHA and scalar replay](static-rational-and-source-check.txt).
