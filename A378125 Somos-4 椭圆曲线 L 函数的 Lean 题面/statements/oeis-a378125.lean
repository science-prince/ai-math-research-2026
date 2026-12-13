import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# A378125: Vanishing at s = 1 of the Hasse-Weil L-function for the Somos-4 elliptic curve family

Source: https://oeis.org/A378125

The elliptic curve family defined by
  -4 * x^3 + ((m + 1)^2 + 8) * x^2 - 2 * (m + 3) * x + 1 - y^2 = 0
is isomorphic over ℚ, via the change of variables X = -4 * x, Y = 4 * y, to the
standard Weierstrass curve
  Y^2 = X^3 + ((m + 1)^2 + 8) * X^2 + 8 * (m + 3) * X + 16.
For every integer m with m > 0 or m < -1, this curve has a rational point of
infinite order; by the Birch and Swinnerton-Dyer conjecture, its Hasse-Weil
L-function L(E, s) is expected to vanish at s = 1.

Since `WeierstrassCurve.LSeries` is defined as the Dirichlet series (convergent
for `Re(s) > 3/2`), `main` states that for every integer `m` with `m > 0` or
`m < -1`, `(curve m).LSeries` admits an entire analytic continuation `L : ℂ → ℂ`
(unique by the identity theorem) satisfying `L 1 = 0`.
-/

namespace OMA.S_oeis_a378125

/-- The standard Weierstrass model over `ℚ` isomorphic to
`-4 * x^3 + ((m + 1)^2 + 8) * x^2 - 2 * (m + 3) * x + 1 - y^2 = 0`
via `X = -4 * x`, `Y = 4 * y`. -/
noncomputable def curve (m : ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := ((m : ℚ) + 1) ^ 2 + 8
  a₃ := 0
  a₄ := 8 * ((m : ℚ) + 3)
  a₆ := 16

theorem main :
    ∀ m : ℤ, 0 < m ∨ m < -1 →
      ∃ L : ℂ → ℂ,
        Differentiable ℂ L ∧
        (∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = (curve m).LSeries s) ∧
        L 1 = 0 := by
  sorry

end OMA.S_oeis_a378125
