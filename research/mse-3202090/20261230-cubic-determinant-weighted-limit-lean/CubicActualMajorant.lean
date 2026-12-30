
namespace CubicActualMajorant

open Lean.Grind Std CubicFactorialCauchy CubicFiniteMagnitude CubicActualCauchyCoefficient
open CubicCompletePermutations (completePerms)
open CubicDeterminantConstants (fac)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

def gapWeight (n d c : Nat) : Nat := 160000*d+82400*n*c
def gapThreshold (n : Nat) : Nat := 70591*n^2-80000*n

def partialExp (x : E) (D : Nat) : E := ((List.range (D+1)).map (ecoef x)).sum

def exposedTerm {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (p : CubicPermutationWindow.SignedPermutation n) (d c : Nat) : F :=
  (p.sign:F)*
    (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) d*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum c)

def prefNorm {n : Nat} (mag : F→E) (m : F) (k : Fin n→Nat) (z : Fin n→F)
    (p : CubicPermutationWindow.SignedPermutation n) : E :=
  mag (p.sign:F)*mag (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)

def argNorm {n : Nat} (mag : F→E) (a z : Fin n→F)
    (p : CubicPermutationWindow.SignedPermutation n) : E :=
  mag (((List.finRange n).map (fun i=>a i*z (p.fn i))).sum)

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem exp_coeff_scale (q x : E) (d : Nat) : q^d*ecoef x d=ecoef (q*x) d := by
  rw [ecoef,ecoef,CommSemiring.mul_pow,Semiring.mul_assoc]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem exp_shift_scale (q x : E) (P d : Nat) :
    q^d*shift P (ecoef x) d=q^P*shift P (ecoef (q*x)) d := by
  by_cases h : P≤d
  · simp only [shift,h,if_true]
    have e : q^d=q^P*q^(d-P) := by rw [←Semiring.pow_add,Nat.add_sub_of_le h]
    rw [e,Semiring.mul_assoc,exp_coeff_scale]
  · simp only [shift,h,if_false,Semiring.mul_zero]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem sum_shift_ecoef (x : E) (P D : Nat) :
    ((List.range (D+1)).map (shift P (ecoef x))).sum=shift P (partialExp x) D := by
  have h := conv_shift_left (ecoef x) (fun _=>(1:E)) P D
  have e : conv (ecoef x) (fun _=>(1:E))=partialExp x := by
    funext t
    simp only [conv,Semiring.mul_one,partialExp]
  rw [e] at h
  simpa only [conv,Semiring.mul_one] using h

theorem power_nonnegative (x : E) (hx : 0≤x) (d : Nat) : 0≤x^d := by
  induction d with
  | zero => simpa only [Semiring.pow_zero] using (Preorder.le_of_lt (OrderedRing.zero_lt_one (R:=E)))
  | succ d ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx

theorem coefficient_nonnegative (x : E) (hx : 0≤x) (d : Nat) : 0≤ecoef x d := by
  exact OrderedRing.mul_nonneg (power_nonnegative x hx d)
    (Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg)

theorem partial_exp_nonnegative (x : E) (hx : 0≤x) (d : Nat) : 0≤partialExp x d := by
  unfold partialExp
  have z (s : List Nat) : 0≤(s.map (ecoef x)).sum := by
    induction s with
    | nil => exact IsPreorder.le_refl _
    | cons a s ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := OrderedAdd.add_le_add (coefficient_nonnegative x hx a) ih
      simpa only [Semiring.add_zero] using h
  exact z _

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem term_weight_exact {n : Nat} (mag : F→E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) (q : E)
    (p : CubicPermutationWindow.SignedPermutation n) (d c : Nat) :
    q^(gapWeight n d c)*mag (exposedTerm m a b k z r p d c) =
      (prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        shift ((List.finRange n).map k).sum (ecoef (q^160000*argNorm mag a z p)) d)*
      ecoef (q^(82400*n)*argNorm mag b r p) c := by
  simp only [gapWeight,Semiring.pow_add,integer_power_mul q 160000 d,
    integer_power_mul q (82400*n) c,exposedTerm,hm.multiply,
    magnitude_shift_ecoef mag hm,magnitude_ecoef mag hm]
  let R := q^160000
  let Y := q^(82400*n)
  let P := ((List.finRange n).map k).sum
  let A := argNorm mag a z p
  let B := argNorm mag b r p
  change R^d*Y^c*(mag (p.sign:F)*
    (mag (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
      shift P (ecoef A) d*ecoef B c))=_
  calc
    _ = (prefNorm mag m k z p*(R^d*shift P (ecoef A) d))*(Y^c*ecoef B c) := by
      unfold prefNorm
      grind only
    _ = _ := by rw [exp_shift_scale,exp_coeff_scale,←Semiring.mul_assoc (prefNorm mag m k z p) (R^P)]
omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem rectangular_product (xs ys : List Nat) (a : E) (f g : Nat→E) :
    rectSum xs ys (fun d c=>(a*f d)*g c)=
      (a*(xs.map f).sum)*(ys.map g).sum := by
  unfold rectSum
  have h : (xs.map (fun d=>(ys.map (fun c=>(a*f d)*g c)).sum)).sum =
      (xs.map (fun d=>(a*f d)*(ys.map g).sum)).sum := by
    apply congrArg (fun l : List E=>l.sum)
    apply List.map_congr_left
    intro d hd
    rw [CubicDeterminantListLaws.sum_map_mul_left]
  rw [h,CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_left]

def actualPartialBound {n : Nat} (mag : F→E) (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (q : E) (D C : Nat) : E :=
  ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
    shift ((List.finRange n).map k).sum (partialExp (q^160000*argNorm mag a z p)) D*
    partialExp (q^(82400*n)*argNorm mag b r p) C)).sum

/-- Actual rectangular partial sums of the merged cubic coefficients are
    majorized after multiplication by one integer power of the radius. -/
theorem actual_weighted_partial_bound {n : Nat} (mag : F→E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F)
    (q : E) (hq : 1<q) (D C : Nat)
    (hnat : Function.Injective fun x : Nat=>(x:F)) (two : (2:F)≠0) :
    q^(gapThreshold n)*mag (rectSum (List.range (D+1)) (List.range (C+1))
          (mergedCoefficient m a b k z r)) ≤
      actualPartialBound mag m a b k z r q D C := by
  let ds := List.range (D+1)
  let cs := List.range (C+1)
  let ps := completePerms n
  let f := mergedCoefficient m a b k z r
  have zeroL : ∀ d∈ds,∀ c∈cs,gapWeight n d c<gapThreshold n→f d c=0 := by
    intro d hd c hc low
    have low' : 160000*d+82400*n*c+80000*n<70591*n^2 := by
      simp only [gapWeight,gapThreshold] at low
      omega
    exact merged_coefficient_zero_below_gap m a b k z r d c hnat two low'
  have h := rect_norm_gap mag hm ds cs f (gapWeight n) q hq (gapThreshold n) zeroL
  apply IsPreorder.le_trans _ _ _ h
  have h2 : rectSum ds cs (fun d c=>q^(gapWeight n d c)*mag (f d c))≤
      rectSum ds cs (fun d c=>(ps.map (fun p=>q^(gapWeight n d c)*mag (exposedTerm m a b k z r p d c))).sum) := by
    apply rect_sum_order
    intro d hd c hc
    rw [CubicDeterminantListLaws.sum_map_mul_left]
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (Preorder.le_of_lt
      (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans OrderedRing.zero_lt_one hq) _))
    exact magnitude_sum mag hm ps (fun p=>exposedTerm m a b k z r p d c)
  apply IsPreorder.le_trans _ _ _ h2
  rw [rect_sum_exchange]
  unfold actualPartialBound
  apply sum_order
  intro p hp
  simp only [term_weight_exact mag hm,rectangular_product,ds,cs,sum_shift_ecoef,partialExp]
  exact IsPreorder.le_refl _

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem shift_partial_bound (x : E) (P D : Nat) (M : E) (hM : 0≤M)
    (h : ∀ t,partialExp x t≤M) :
    shift P (partialExp x) D≤M := by
  unfold shift
  by_cases e : P≤D
  · simpa only [e,if_true] using h (D-P)
  · simpa only [e,if_false] using hM

/-- Uniform bounds for the two ordinary exponential tails give a
    uniform bound independent of the rectangle endpoints. -/
theorem bound_partial_by_majorants {n : Nat} (mag : F→E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F)
    (q : E) (hq : 1<q) (D C : Nat)
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→E)
    (hM1 : ∀ p,0≤M1 p)
    (h1 : ∀ p t,partialExp (q^160000*argNorm mag a z p) t≤M1 p)
    (h2 : ∀ p t,partialExp (q^(82400*n)*argNorm mag b r p) t≤M2 p) :
    actualPartialBound mag m a b k z r q D C≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  unfold actualPartialBound
  apply sum_order
  intro p hp
  have q0 := Preorder.le_of_lt (Preorder.lt_trans OrderedRing.zero_lt_one hq)
  let v := prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum
  have v0 : 0≤v := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hm.nonnegative _) (hm.nonnegative _))
    (power_nonnegative _ (power_nonnegative _ q0 _) _)
  refine IsPreorder.le_trans _ (v*M1 p*partialExp (q^(82400*n)*argNorm mag b r p) C) _ ?_ ?_
  · exact OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_left (shift_partial_bound _ _ _ _ (hM1 p) (h1 p)) v0)
      (partial_exp_nonnegative _ (OrderedRing.mul_nonneg (power_nonnegative _ q0 _) (hm.nonnegative _)) _)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h2 p C) (OrderedRing.mul_nonneg v0 (hM1 p))

#print axioms exp_coeff_scale
#print axioms exp_shift_scale
#print axioms sum_shift_ecoef
#print axioms power_nonnegative
#print axioms coefficient_nonnegative
#print axioms partial_exp_nonnegative
#print axioms term_weight_exact
#print axioms rectangular_product
#print axioms actual_weighted_partial_bound
#print axioms shift_partial_bound
#print axioms bound_partial_by_majorants

end CubicActualMajorant
