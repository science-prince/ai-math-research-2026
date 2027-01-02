
namespace CubicRoundedClosure750
open Lean.Grind Std
open CubicDiscreteLogBounds CubicLogFactorial CubicLogTerminalMinor CubicLogActualScale
open CubicGeometry750 CubicCost750 CubicGeometryExponentCost
open CubicGridPolynomialGain CubicCanonicalArchCapacity
open CubicBandBounds (span)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The exact scalar terminal inequality, with ceilings, factorial,
    number-of-rows cost and both geometric costs actually discharged.
    What remains to supply are the same-minor determinant estimates
    and the elementary scalar logarithm/series endpoint data. -/
theorem rounded_scalar_terminal (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m K R S2 D : Nat) (mh : 13300≤m) (x q radius u v w : E)
    (xh : (x₀:E)<x) (round : CeilingPacket m K R S2 x)
    (q0 : 0<q) (rad0 : 0<radius) (logq : log q=3*x)
    (lograd : 2557*(160000000:E)⁻¹<log radius)
    (logK0 : log (11100:E)<47*(5:E)⁻¹)
    (logN0 : log (66600:E)<56*(5:E)⁻¹)
    (lw : log (widthScale:E)<3269*(1000:E)⁻¹)
    (u0 : 0≤u) (v0 : 0≤v) (w0 : 0≤w)
    (lower : 1≤q^(2*D)*(u*v*w))
    (cap : 10000*D<1689*(K*6)*6*(S2+5))
    (upper :
      let P := ((List.finRange (K*6)).map rowDegree).sum
      let B := polyScale (E:=E) m R (S2+5) K 6
      let N := ((K*6:Nat):E)
      let G1 := g*N*6*(R:E)*(2:E)⁻¹
      let G2 := g*N*6*((S2+5:Nat):E)*(2:E)⁻¹
      let M := radEll*((m:E)*G1+G2)
      let rhs := (CubicDeterminantConstants.fac (K*6):E)*B*exp (-(P:E)*315*(1000:E)⁻¹+M+1)
      radius^(2061276*K^2)*u≤rhs ∧ radius^(2061276*K^2)*v≤rhs ∧ radius^(2061276*K^2)*w≤rhs) :
    False := by
  let N : E := ((K*6:Nat):E)
  let G1 : E := g*N*6*(R:E)*(2:E)⁻¹
  let G2 : E := g*N*6*((S2+5:Nat):E)*(2:E)⁻¹
  let M : E := radEll*((m:E)*G1+G2)
  have B := derive_750_geometry m K R S2 x mh xh round
  have K0 : 0<K := by have t := B.highK; omega
  have hk : 11100≤K := Nat.le_of_lt B.highK
  have Wpos : 0<span m R (S2+5) := by
    unfold span
    have t := B.wide
    have f : 0<(R-1)*m := Nat.mul_pos (by omega) (by omega)
    omega
  have wSpan0 : (0:E)<(span m R (S2+5):E) := by
    simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ Wpos
  have Kpos : (0:E)<(K:E) := by
    simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) _ _ K0
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have pos : 0<halfSpan (E:=E) m R (S2+5)*(K:E)⁻¹ :=
    OrderedRing.mul_pos (OrderedRing.mul_pos wSpan0 (Field.IsOrdered.inv_pos_iff.mpr two))
      (Field.IsOrdered.inv_pos_iff.mpr Kpos)
  have scale : log (halfSpan (E:=E) m R (S2+5)*(K:E)⁻¹)<3269*(1000:E)⁻¹ := by
    have e : halfSpan (E:=E) m R (S2+5)*(K:E)⁻¹ < widthScale := B.scale
    exact Preorder.lt_of_le_of_lt (h.monotone _ _ pos (Preorder.le_of_lt e)) lw
  have count := Preorder.le_of_lt (log_count_cost log h K hk logN0)
  have expCost := two_part_exp_cost m K R (S2+5) D x K0 (by omega) xh round.k_curr B.r_up B.s_up cap
  change 2*M+4*(D:E)*x<N*(K:E)*13*(2:E)⁻¹ at expCost
  exact actual_three_log_bounds_conflict log exp h he m R (S2+5) K D hk Wpos q radius x M u v w
    q0 rad0 logq lograd logK0 scale u0 v0 w0 lower count (Preorder.le_of_lt expCost) upper

#print axioms rounded_scalar_terminal
end CubicRoundedClosure750
