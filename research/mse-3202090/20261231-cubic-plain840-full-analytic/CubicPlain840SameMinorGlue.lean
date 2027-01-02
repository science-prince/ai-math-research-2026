import ConcreteMinorSandwich
import CubicPlain840Geometry
import CubicPlain840Poly
import CubicPlain840RealLog
import CubicPlain840Terminal
import CubicPlain840ErrorScale
import Mathlib.Tactic

/- Unrun assembly glue for the actual same-minor upper factors.  It retains
   exactly the geometricG and weighted radius in checked v3; it replaces
   each upper factor by one common scalar using explicit ell/lambda bounds. -/
noncomputable section
namespace CubicPlain840SameMinorGlue

open CubicDeterminantConstants (fac)
open CubicArchArgumentBridge (geometricG)
open CubicCanonicalArchCapacity (rowDegree)
open CubicActualMajorant (gapThreshold)
open CubicConcreteMinorSandwich
open CubicPlain840RealLog (smallRadius)
open CubicPlain840Terminal (cap)

def Gscale (K T : Nat) : ℝ := geometricG 1689 10000 K 6 T
def P (K : Nat) : Nat := ((List.finRange (K*6)).map rowDegree).sum
def A (K R S m : Nat) (E : ℝ) : ℝ :=
  (129/10:ℝ)*E*((m:ℝ)*Gscale K R+Gscale K S)

theorem scale_formula (K T : Nat) :
    Gscale K T=(1689/10000:ℝ)*((K*6:Nat):ℝ)*6*(T:ℝ)/2 := by
  unfold Gscale geometricG
  norm_num [div_eq_mul_inv]

theorem Gscale_nonneg (K T : Nat) : 0≤Gscale K T := by rw [scale_formula]; positivity

theorem upper_at_uniform (K R S m : Nat) (p q s : Int) (w : ℂ) (V E : ℝ) (V0 : 0≤V)
    (he : ‖ellAt s w‖≤E)
    (hl : smallRadius^(82400*(K*6))*(‖lambdaAt p q m w‖*Gscale K R)≤1) :
    upperAt K 6 R S 1689 10000 p q s m smallRadius V w≤
      cap (fac (K*6):ℝ) V (P K) (A K R S m E) := by
  have cg : 0≤(m:ℝ)*Gscale K R+Gscale K S :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Gscale_nonneg K R)) (Gscale_nonneg K S)
  have hf : Real.exp ((129/10:ℝ)*(‖ellAt s w‖*((m:ℝ)*Gscale K R+Gscale K S)))≤
      Real.exp (A K R S m E) := by
    apply Real.exp_le_exp.mpr
    simpa only [A,mul_assoc] using
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he cg) (show 0≤(129/10:ℝ) by norm_num))
  have h2 := Real.exp_le_exp.mpr hl
  have N0 : (0:ℝ)≤(fac (K*6):ℝ) := Nat.cast_nonneg _
  have rp0 : (0:ℝ)≤(129/10:ℝ)^(P K) := by positivity
  have wgt0 := mul_nonneg V0 rp0
  unfold upperAt
  rw [CubicPlain840RealLog.smallRadius_first]
  change (fac (K*6):ℝ)*(V*(129/10:ℝ)^(P K)*
    Real.exp ((129/10:ℝ)*(‖ellAt s w‖*((m:ℝ)*Gscale K R+Gscale K S)))* 
    Real.exp (smallRadius^(82400*(K*6))*(‖lambdaAt p q m w‖*Gscale K R)))≤_
  have hh := mul_le_mul hf h2 (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg N0 wgt0)
  unfold cap
  rw [Real.exp_add]
  calc
    _ = (fac (K*6):ℝ)*(V*(129/10:ℝ)^(P K))*
        (Real.exp ((129/10:ℝ)*(‖ellAt s w‖*((m:ℝ)*Gscale K R+Gscale K S)))*
        Real.exp (smallRadius^(82400*(K*6))*(‖lambdaAt p q m w‖*Gscale K R))) := by ring
    _ ≤ _ := hh'.trans_eq (by ring)

theorem argument_debt (m : Nat) (x : ℝ) (hm : 13300<m)
    (hx : CubicPlain840Geometry.x0<x) (G : CubicPlain840Geometry.Packet m x)
    (E : ℝ) (E0 : 0≤E) (Ecap : E≤(601/200:ℝ)/840)
    (D : Nat)
    (Dcap : 10000*D<1689*(CubicPlain840Geometry.K m x*6)*6*CubicPlain840Geometry.S m) :
    let K := CubicPlain840Geometry.K m x
    let R := CubicPlain840Geometry.R x
    let S := CubicPlain840Geometry.S m
    2*(D:ℝ)*x+A K R S m E<((K:ℝ)*((6*K:Nat):ℝ)/2)*(3099/500:ℝ) := by
  let K := CubicPlain840Geometry.K m x
  let R := CubicPlain840Geometry.R x
  let S := CubicPlain840Geometry.S m
  change 2*(D:ℝ)*x+A K R S m E<((K:ℝ)*((6*K:Nat):ℝ)/2)*(3099/500:ℝ)
  have x0 : 0<x := (by norm_num [CubicPlain840Geometry.x0] : 0<CubicPlain840Geometry.x0).trans hx
  have kp : (0:ℝ)<(K:ℝ) := by exact_mod_cast (by have h:=G.largeK; change 11100<K at h; omega : 0<K)
  have dC : ((10000*D:Nat):ℝ)<((1689*(K*6)*6*S:Nat):ℝ) := by exact_mod_cast Dcap
  push_cast at dC
  have db : (D:ℝ)≤(1689/10000:ℝ)*((K*6:Nat):ℝ)*6*(S:ℝ) := by
    push_cast
    nlinarith only [dC]
  have dsc := mul_le_mul_of_nonneg_right db (show 0≤(2:ℝ)*x by positivity)
  let cost := (1689/10000:ℝ)*6/(K:ℝ)*((129/10:ℝ)*E*((R:ℝ)*(m:ℝ)+(S:ℝ))+4*(S:ℝ)*x)
  have costlt : cost<3099/500 := CubicPlain840Geometry.first_cost m x E G hx hm E0 Ecap
  have normK : (0:ℝ)<(K:ℝ)*((6*K:Nat):ℝ)/2 := by
    push_cast
    positivity
  have rearrange : ((K:ℝ)*((6*K:Nat):ℝ)/2)*cost=
    ((1689/10000:ℝ)*((K*6:Nat):ℝ)*6*(S:ℝ))*(2*x)+A K R S m E := by
    unfold cost A
    rw [scale_formula,scale_formula]
    push_cast
    field_simp [kp.ne'] <;> ring
  calc
    _ ≤ ((1689/10000:ℝ)*((K*6:Nat):ℝ)*6*(S:ℝ))*(2*x)+A K R S m E := by
        nlinarith only [dsc]
    _ = ((K:ℝ)*((6*K:Nat):ℝ)/2)*cost := rearrange.symm
    _ < _ := mul_lt_mul_of_pos_left costlt normK

theorem error_Gscale (m : Nat) (x : ℝ) (hx : CubicPlain840Geometry.x0<x)
    (G : CubicPlain840Geometry.Packet m x) :
    5*Gscale (CubicPlain840Geometry.K m x) (CubicPlain840Geometry.R x)<20*(m:ℝ)*x^2 := by
  let K := CubicPlain840Geometry.K m x
  let R := CubicPlain840Geometry.R x
  have x0 : 0<x := (by norm_num [CubicPlain840Geometry.x0] : 0<CubicPlain840Geometry.x0).trans hx
  have n0 : (0:ℝ)≤(K:ℝ)*6 := by positivity
  have nm : (0:ℝ)<(m:ℝ)*x := n0.trans_lt G.upperN
  have rr : (R:ℝ)<7*x := by
    exact G.upperR.trans (mul_lt_mul_of_pos_right (by norm_num [CubicPlain840Geometry.rp,
      CubicPlain840Geometry.r0,CubicPlain840Geometry.x0]) x0)
  have nR : ((K*6:Nat):ℝ)*(R:ℝ)<7*(m:ℝ)*x^2 := calc
    _ ≤ ((m:ℝ)*x)*(R:ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right G.upperN.le (Nat.cast_nonneg _)
    _ < ((m:ℝ)*x)*(7*x) := mul_lt_mul_of_pos_left rr nm
    _ = _ := by ring
  have k := mul_lt_mul_of_pos_left nR (by norm_num : (0:ℝ)<5*(1689/10000:ℝ)*6/2)
  change 5*Gscale K R<20*(m:ℝ)*x^2
  rw [scale_formula]
  have mx2 : 0≤(m:ℝ)*x^2 := by positivity
  nlinarith only [k,mx2]

#print axioms scale_formula
#print axioms upper_at_uniform
#print axioms argument_debt
#print axioms error_Gscale

end CubicPlain840SameMinorGlue
