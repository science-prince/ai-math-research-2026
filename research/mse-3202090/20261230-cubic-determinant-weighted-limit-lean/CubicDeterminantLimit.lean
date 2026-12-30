
namespace CubicDeterminantLimit

open Lean.Grind Std CubicFiniteMagnitude CubicMagnitudeLimit CubicActualMajorant
  CubicActualCauchyCoefficient CubicExponentialCentering
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
open CubicFactorialCauchy (shift ecoef)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

def prefValue {n : Nat} (m : F) (k : Fin n→Nat) (z : Fin n→F)
    (p : CubicPermutationWindow.SignedPermutation n) : F :=
  (p.sign:F)*((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod

def argValue {n : Nat} (a z : Fin n→F) (p : CubicPermutationWindow.SignedPermutation n) : F :=
  ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum

theorem merged_rectangular_value {n : Nat}
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) (D C : Nat) :
    rectSum (List.range (D+1)) (List.range (C+1)) (mergedCoefficient m a b k z r) =
      ((completePerms n).map (fun p=>prefValue m k z p*
        shift ((List.finRange n).map k).sum (partialExp (argValue a z p)) D*
        partialExp (argValue b r p) C)).sum := by
  unfold mergedCoefficient
  rw [rect_sum_exchange]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  simp only [argValue,prefValue,←Semiring.mul_assoc,rectangular_product,sum_shift_ecoef,partialExp]

def TaylorHypothesis (mag : F→E) (exp : F→F) : Prop :=
  ∀ z : F,Approaches mag (partialExp z) (exp z)

theorem actual_determinant_taylor_limit {n : Nat}
    (mag : F→E) (hm : Magnitude mag) (exp : F→F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) :
    Approaches mag (fun D=>rectSum (List.range (D+1)) (List.range (D+1))
      (mergedCoefficient m a b k z r))
      (numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n)) := by
  have v : numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n) =
      ((completePerms n).map (fun p=>prefValue m k z p*exp (argValue a z p)*exp (argValue b r p))).sum := by
    rw [complete_exponential_determinant_value exp he]
    simp only [Semiring.one_pow,Semiring.one_mul,prefValue,argValue,he.add,Semiring.mul_assoc]
  rw [v]
  simp only [merged_rectangular_value]
  apply approaches_sum mag hm
  intro p hp
  apply approaches_mul mag hm
  · apply approaches_mul mag hm
    · exact approaches_constant mag hm _
    · exact approaches_after_index_shift mag _ _ _ (hTaylor _)
  · exact hTaylor _

/-- The gap and all finite reordering are already checked; this theorem
    consumes just the ordinary univariate Taylor limit for the field
    exponential and upper majorants for the two real partial sums. -/
theorem actual_determinant_weighted_majorant {n : Nat}
    (mag : F→E) (hm : Magnitude mag) (exp : F→F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F)
    (q : E) (hq : 1<q) (two : (2:F)≠0) (hnat : Function.Injective fun v : Nat=>(v:F))
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→E)
    (hM1 : ∀ p,0≤M1 p)
    (h1 : ∀ p t,partialExp (q^160000*argNorm mag a z p) t≤M1 p)
    (h2 : ∀ p t,partialExp (q^(82400*n)*argNorm mag b r p) t≤M2 p) :
    q^(gapThreshold n)*mag (numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n))≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  have lim := actual_determinant_taylor_limit mag hm exp he hTaylor m a b k z r
  refine norm_upper_of_approaches mag hm _ _ lim _ _
    (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans OrderedRing.zero_lt_one hq) _) ?_
  intro n'
  exact IsPreorder.le_trans _ _ _
    (actual_weighted_partial_bound mag hm m a b k z r q hq n' n' hnat two)
    (bound_partial_by_majorants mag hm m a b k z r q hq n' n' M1 M2 hM1 h1 h2)

#print axioms merged_rectangular_value
#print axioms actual_determinant_taylor_limit
#print axioms actual_determinant_weighted_majorant

end CubicDeterminantLimit
