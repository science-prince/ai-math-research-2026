import Init

namespace Cubic645GrowthAlgebra
open Lean.Grind Std
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem polynomial_log_budget (w Z logh logK C F : E)
    (wp : 0<w) (wz : w≤Z)
    (width : 1000*(logh-logK)<3269)
    (ce : 100000*C=150099)
    (prefixBound : w*(logK-C)<F) :
    1000000*(w*logh-F)<4769990*Z := by
  have H : (1000000:E)*(logh-logK+C)<4769990 := by grind only
  have Q := OrderedRing.mul_lt_mul_of_pos_right H wp
  have Lo : w*logh-F<w*(logh-logK+C) := by
    have e : w*logh-w*(logh-logK+C)=w*(logK-C) := by grind only
    grind only
  have a := OrderedRing.mul_lt_mul_of_pos_left Lo (by grind only : (0:E)<1000000)
  have la : (1000000:E)*(w*(logh-logK+C))=(1000000*(logh-logK+C))*w := by grind only
  rw [la] at a
  exact Preorder.lt_of_lt_of_le (Preorder.lt_trans a Q)
    (OrderedRing.mul_le_mul_of_nonneg_left wz (by grind only : (0:E)≤4769990))

theorem crude_factorial_log_budget (K U T : E)
    (Kmin : 9851≤K) (lf : U≤6*K*T) (lT : 197020*T<221*K) :
    1000000*(U+1)<6732*K^2 := by
  have kp : 0<K := by grind only
  have n := OrderedRing.mul_pos (by grind only : (0:E)<6) kp
  have P := OrderedRing.mul_lt_mul_of_pos_right lT n
  have A := OrderedRing.mul_le_mul_of_nonneg_left lf (by grind only : (0:E)≤197020)
  have e1 : (197020:E)*(6*K*T)=(197020*T)*(6*K) := by grind only
  have e2 : (221:E)*K*(6*K)=1326*K^2 := by grind only
  rw [e1] at A
  rw [e2] at P
  have B := Preorder.lt_of_le_of_lt A P
  have C : (97042201:E)≤K^2 := by
    have c1 := OrderedRing.mul_le_mul_of_nonneg_right Kmin (by grind only : (0:E)≤9851)
    have c2 := OrderedRing.mul_le_mul_of_nonneg_left Kmin (Preorder.le_of_lt kp)
    have c3 := IsPreorder.le_trans _ _ _ c1 c2
    change (9851:E)*9851≤K*9851 at c1
    rw [Semiring.pow_two]
    have eq : (97042201:E)=9851*9851 := by grind only
    rwa [eq]
  have Q := OrderedRing.mul_le_mul_of_nonneg_left C (by grind only : (0:E)≤338640)
  have R : (197020000000:E)<338640*K^2 := by
    have q : (197020000000:E)<338640*97042201 := by grind only
    exact Preorder.lt_of_lt_of_le q Q
  have F : (1000000*(U+1))*197020<(6732*K^2)*197020 := by
    have x := OrderedRing.mul_lt_mul_of_pos_left B (by grind only : (0:E)<1000000)
    grind only
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right
    (by grind only : (0:E)<197020)).mp F

theorem gamma_anchor_discrepancy (m L gamma ell : E)
    (Lm : 6469<1000*L) (logq : 3*L≤(7*(10:E)⁻¹)+gamma)
    (gm : 3*gamma≤m*ell+(1000:E)⁻¹)
    (mp : 0≤m) (em : 129000*ell≤601) (Mm : m≤12045) : False := by
  have ml := OrderedRing.mul_le_mul_of_nonneg_left em mp
  have reg := OrderedRing.mul_le_mul_of_nonneg_left Mm (by grind only : (0:E)≤601)
  have ellbound : (129000:E)*(m*ell)≤7239045 := by
    have H : (601:E)*12045=7239045 := by grind only
    rw [H] at reg
    have K : (129000:E)*(m*ell)=m*(129000*ell) := by grind only
    rw [K]
    exact IsPreorder.le_trans _ _ _ ml (by
      have E' : m*601=601*m := CommSemiring.mul_comm _ _
      rwa [E'])
  have h10 := Field.inv_mul_cancel (by grind only : (10:E)≠0)
  have h1000 := Field.inv_mul_cancel (by grind only : (1000:E)≠0)
  have co1 : (129000:E)*3*(7*(10:E)⁻¹)=270900 := by grind only
  have co2 : (129000:E)*(1000:E)⁻¹=129 := by grind only
  have B : (129000:E)*(9*L)≤7510074 := by
    have H : 9*L ≤ (3*(7*(10:E)⁻¹))+m*ell+(1000:E)⁻¹ := by grind only
    have T := OrderedRing.mul_le_mul_of_nonneg_left H (by grind only : (0:E)≤129000)
    have eq : (129000:E)*(3*(7*(10:E)⁻¹)+m*ell+(1000:E)⁻¹) =
        270900+129000*(m*ell)+129 := by
      calc
        _ = (129000:E)*3*(7*(10:E)⁻¹)+129000*(m*ell)+129000*(1000:E)⁻¹ := by grind only
        _ = _ := by rw [co1,co2]
    rw [eq] at T
    exact IsPreorder.le_trans _ _ _ T (by grind only)
  have M := OrderedRing.mul_lt_mul_of_pos_left Lm (by grind only : (0:E)<1161)
  have low : (7510509:E)<(129000:E)*(9*L) := by
    have e1 : (1161:E)*6469=7510509 := by grind only
    have e2 : (1161:E)*(1000*L)=129000*(9*L) := by grind only
    exact (e1 ▸ (e2 ▸ M))
  exact (Preorder.not_gt_of_lt (by grind only : (7510074:E)<7510509))
    (Preorder.lt_of_lt_of_le low B)

#print axioms polynomial_log_budget
#print axioms crude_factorial_log_budget
#print axioms gamma_anchor_discrepancy
end Cubic645GrowthAlgebra
