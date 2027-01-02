
namespace CubicCenterNormCancellation

open Lean.Grind Std CubicExponentialCentering CubicFiniteMagnitude
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Field F]

def columnCenter (L m Rsum Wsum : Nat) (ell lam : F) : F :=
  phaseAvg L*((Rsum:F)*((m:F)*ell-lam)+(Wsum:F)*ell)

theorem squared_center_factor (L m Rsum Wsum : Nat) (hL : 0<L) (ell lam : F)
    (exp : F→F) (he : ExpLaws exp) (two : (2:F)≠0) :
    (exp (columnCenter L m Rsum Wsum ell lam))^2=
      (exp ((m:F)*ell-lam))^((L-1)*Rsum)*(exp ell)^((L-1)*Wsum) := by
  rw [pow_exp exp he,pow_exp exp he,pow_exp exp he,←he.add]
  apply congrArg exp
  have d : (2:F)*phaseAvg L=(L:F)-1 := by
    unfold phaseAvg
    have inv := Field.mul_inv_cancel two
    grind only
  have castSub : ((L-1:Nat):F)=(L:F)-1 := by
    have l : L-1+1=L := by omega
    have t := congrArg (fun k : Nat=>(k:F)) l
    rw [Semiring.natCast_add,Semiring.natCast_one] at t
    grind only
  simp only [Semiring.natCast_mul,castSub,Semiring.natCast_eq_ofNat 2]
  unfold columnCenter
  grind only

theorem three_centers_square (L m Rsum Wsum : Nat) (hL : 0<L) (two : (2:F)≠0)
    (ell1 ell2 ell3 lam1 lam2 lam3 : F)
    (exp : F→F) (he : ExpLaws exp)
    (h1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1)
    (h2 : exp ell1*exp ell2*exp ell3=1) :
    (exp (columnCenter L m Rsum Wsum ell1 lam1)*
      exp (columnCenter L m Rsum Wsum ell2 lam2)*
      exp (columnCenter L m Rsum Wsum ell3 lam3))^2=1 := by
  simp only [CommSemiring.mul_pow,squared_center_factor L m Rsum Wsum hL _ _ exp he two]
  let n := (L-1)*Rsum
  let t := (L-1)*Wsum
  have e : ((exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3))^n)*
    ((exp ell1*exp ell2*exp ell3)^t)=1 := by rw [h1,h2,Semiring.one_pow,Semiring.one_pow,Semiring.one_mul]
  simp only [CommSemiring.mul_pow] at e
  dsimp only [n,t] at e
  grind only

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem mag_square_one (mag : F→E) (hm : Magnitude mag) (z : F) (h : z^2=1) :
    mag z=1 := by
  have t := congrArg mag h
  rw [magnitude_pow mag hm,hm.one] at t
  have p := hm.nonnegative z
  have one := OrderedRing.zero_lt_one (R:=E)
  have c : mag z+1≠0 := by grind only
  have f := Field.mul_inv_cancel c
  grind only

theorem triple_center_factors_mag_one (L m Rsum Wsum : Nat) (hL : 0<L) (two : (2:F)≠0)
    (ell1 ell2 ell3 lam1 lam2 lam3 : F)
    (exp : F→F) (he : ExpLaws exp)
    (h1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1)
    (h2 : exp ell1*exp ell2*exp ell3=1) (mag : F→E) (hm : Magnitude mag) :
    mag (exp (columnCenter L m Rsum Wsum ell1 lam1))*
      mag (exp (columnCenter L m Rsum Wsum ell2 lam2))*
      mag (exp (columnCenter L m Rsum Wsum ell3 lam3))=1 := by
  have e := mag_square_one mag hm _ (three_centers_square L m Rsum Wsum hL two _ _ _ _ _ _ exp he h1 h2)
  simpa only [hm.multiply] using e

theorem centered_norm_product
    (d1 d2 d3 f1 f2 f3 c1 c2 c3 : F) (mag : F→E) (hm : Magnitude mag)
    (h1 : d1=c1*f1) (h2 : d2=c2*f2) (h3 : d3=c3*f3)
    (h : mag c1*mag c2*mag c3=1) :
    mag d1*mag d2*mag d3=mag f1*mag f2*mag f3 := by
  rw [h1,h2,h3,hm.multiply,hm.multiply,hm.multiply]
  grind only

#print axioms squared_center_factor
#print axioms three_centers_square
#print axioms mag_square_one
#print axioms triple_center_factors_mag_one
#print axioms centered_norm_product

end CubicCenterNormCancellation
