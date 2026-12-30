
namespace CubicActualCauchyCoefficient

open Lean.Grind CubicFactorialCauchy CubicCompositionCauchy
  CubicBivariateTaylor CubicSyntheticRoots CubicNumericActualDet CubicCompletePermutations
  CubicExponentialCentering
open CubicDeterminantConstants (fac degreeCompositions degAt taylorRowWeight)

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

def rowPrefactor (m z : F) (k : Nat) : F := (m*z)^k*(fac k:F)⁻¹

theorem cell_coefficient {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (ds cs : List Nat) (i j : Fin n) :
    bivariateRows m a b k z r ds cs i j =
      (rowPrefactor m (z j) (k i)*shift (k i) (ecoef (a i*z j)) (degAt ds i))*
        ecoef (b i*r j) (degAt cs i) := by
  let d := degAt ds i
  let c := degAt cs i
  change bivariateRowWeight m (a i) (b i) (k i) d c*(z j^d*r j^c)=
    (rowPrefactor m (z j) (k i)*shift (k i) (ecoef (a i*z j)) d)*ecoef (b i*r j) c
  by_cases e : k i≤d
  · simp only [bivariateRowWeight,taylorRowWeight,rowPrefactor,shift,ecoef,e,if_true,
      CommSemiring.mul_pow]
    have po : z j^d=z j^(k i)*z j^(d-k i) := by
      rw [←Semiring.pow_add,Nat.add_sub_of_le e]
    rw [po]
    grind only
  · simp only [bivariateRowWeight,taylorRowWeight,shift,e,if_false,
      Semiring.mul_zero,Semiring.zero_mul]

theorem numeric_det_complete_row_term {n : Nat} (M : Fin n→Fin n→F) :
    numericDet M (completeChoices F n)=
      ((completePerms n).map (fun p=>(p.sign:F)*
        ((List.finRange n).map (fun i=>M i (p.fn i))).prod)).sum := by
  simp only [numericDet,completeChoices,List.map_map,Function.comp_def,
    CubicCanonicalNorm.column_choice_equals_row_choice]

theorem perm_coefficient_merged {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (D C : Nat) (p : CubicPermutationWindow.SignedPermutation n)
    (hnat : Function.Injective fun x : Nat=>(x:F)) :
    ((degreeCompositions n D).map (fun ds=>
      ((degreeCompositions n C).map (fun cs=>
        ((List.finRange n).map (fun i=>bivariateRows m a b k z r ds cs i (p.fn i))).prod)).sum)).sum =
      ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) D*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum C := by
  simp only [cell_coefficient]
  change bicomp (fun i d=>rowPrefactor m (z (p.fn i)) (k i)*shift (k i) (ecoef (a i*z (p.fn i))) d)
    (fun i c=>ecoef (b i*r (p.fn i)) c) D C=_
  rw [bicomp_row_constant,bicomp_factor,compose_shifted_exp _ _ _ hnat,compose_exp _ _ hnat,
    ←Semiring.mul_assoc]

def mergedCoefficient {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (D C : Nat) : F :=
  ((completePerms n).map (fun p=>(p.sign:F)*
    (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) D*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum C))).sum

theorem finite_coeff_eq_merged {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (D C : Nat) (hnat : Function.Injective fun x : Nat=>(x:F)) :
    finiteBivarCoefficient (fun M=>numericDet M (completeChoices F n))
      m a b k z r D C=mergedCoefficient m a b k z r D C := by
  let f := fun ds cs (p : CubicPermutationWindow.SignedPermutation n)=>
      ((List.finRange n).map (fun i=>bivariateRows m a b k z r ds cs i (p.fn i))).prod
  let ps := completePerms n
  let dd := degreeCompositions n D
  let cc := degreeCompositions n C
  simp only [finiteBivarCoefficient,numeric_det_complete_row_term]
  change (dd.map (fun ds=>(cc.map (fun cs=>(ps.map (fun p=>(p.sign:F)*f ds cs p)).sum)).sum)).sum=_
  have h : (dd.map (fun ds=>(cc.map (fun cs=>(ps.map (fun p=>(p.sign:F)*f ds cs p)).sum)).sum)).sum =
      (dd.map (fun ds=>(ps.map (fun p=>(cc.map (fun cs=>(p.sign:F)*f ds cs p)).sum)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro ds _
    exact CubicDeterminantListLaws.sum_exchange cc ps (fun cs p=>(p.sign:F)*f ds cs p)
  rw [h,CubicDeterminantListLaws.sum_exchange]
  unfold mergedCoefficient
  change (ps.map (fun p=>(dd.map (fun ds=>(cc.map (fun cs=>(p.sign:F)*f ds cs p)).sum)).sum)).sum=_
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  simp only [CubicDeterminantListLaws.sum_map_mul_left]
  rw [show (dd.map (fun ds=>(cc.map (fun cs=>f ds cs p)).sum)).sum = _ from
    perm_coefficient_merged m a b k z r D C p hnat]

theorem merged_coefficient_zero_below_gap {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (D C : Nat) (hnat : Function.Injective fun x : Nat=>(x:F))
    (two : (2:F)≠0) (low : 160000*D+82400*n*C+80000*n<70591*n^2) :
    mergedCoefficient m a b k z r D C=0 := by
  rw [←finite_coeff_eq_merged m a b k z r D C hnat]
  exact CubicActualRankAndCoefficients.actual_bivariate_complete_determinant_zero
    m a b k z r D C two low

def exponentialMatrix {n : Nat} (exp : F→F) (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : Fin n→F) (Z Y : F) : Fin n→Fin n→F :=
  fun i j=>(Z*(m*z j))^(k i)*(fac (k i):F)⁻¹*exp (Z*(a i*z j)+Y*(b i*r j))

theorem actual_exponential_matrix {K L R S : Nat} (hL : 0<L) (exp : F→F)
    (ell lam C Z Y : F) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) :
    centeredExpArray hL exp ell lam C Z Y m cols =
      exponentialMatrix exp 1 (fun i=>tau hL i*ell) (fun i=> -(tau hL i*lam))
        (fun i=>(CubicActualSelectedMinor.decodeRow hL i).1.val)
        (fun j=>(((cols j).1.val*m+(cols j).2.val:Nat):F)-C) (fun j=>((cols j).1.val:F)) Z Y := by
  funext i j
  simp only [centeredExpArray,exponentialMatrix,Semiring.one_mul]
  let x := (((cols j).1.val*m+(cols j).2.val:Nat):F)
  let k := (CubicActualSelectedMinor.decodeRow hL i).1.val
  let t := (tau hL i : F)
  have ea : Z*x-Z*C=Z*(x-C) := by grind only
  have eb : Z*t*ell*x-Z*t*ell*C-Y*t*((cols j).1.val:F)*lam=
      Z*(t*ell*(x-C))+Y*(-(t*lam)*((cols j).1.val:F)) := by grind only
  change ((fac k:F)⁻¹*(Z*x-Z*C)^k)*exp (Z*t*ell*x-Z*t*ell*C-Y*t*((cols j).1.val:F)*lam)=
    (Z*(x-C))^k*(fac k:F)⁻¹*exp (Z*(t*ell*(x-C))+Y*(-(t*lam)*((cols j).1.val:F)))
  rw [ea,eb,CommSemiring.mul_comm ((fac k:F)⁻¹) ((Z*(x-C))^k)]

theorem product_pow_sum {I : Type} (xs : List I) (x : F) (k : I→Nat) :
    (xs.map (fun i=>x^(k i))).prod=x^(xs.map k).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,Semiring.pow_zero]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,Semiring.pow_add]

theorem permutation_exponential_merge {n : Nat} (exp : F→F) (he : ExpLaws exp)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) (Z Y : F)
    (p : CubicPermutationWindow.SignedPermutation n) :
    ((List.finRange n).map (fun i=>exponentialMatrix exp m a b k z r Z Y i (p.fn i))).prod =
      (Z^((List.finRange n).map k).sum*
        ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
      exp (Z*((List.finRange n).map (fun i=>a i*z (p.fn i))).sum+
        Y*((List.finRange n).map (fun i=>b i*r (p.fn i))).sum) := by
  have e : ((List.finRange n).map (fun i=>exponentialMatrix exp m a b k z r Z Y i (p.fn i))) =
      ((List.finRange n).map (fun i=>(Z^(k i)*rowPrefactor m (z (p.fn i)) (k i))*
        exp (Z*(a i*z (p.fn i))+Y*(b i*r (p.fn i))))) := by
    apply List.map_congr_left
    intro i hi
    simp only [exponentialMatrix,CommSemiring.mul_pow,rowPrefactor,Semiring.mul_assoc]
  rw [e,CubicDeterminantListLaws.product_map_pair,CubicDeterminantListLaws.product_map_pair,
    product_pow_sum,exp_sum _ he,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_left,CubicDeterminantListLaws.sum_map_mul_left]


theorem complete_exponential_determinant_value {n : Nat} (exp : F→F) (he : ExpLaws exp)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) (Z Y : F) :
    numericDet (exponentialMatrix exp m a b k z r Z Y) (completeChoices F n) =
      ((completePerms n).map (fun p=>(p.sign:F)*
        ((Z^((List.finRange n).map k).sum*
          ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
        exp (Z*((List.finRange n).map (fun i=>a i*z (p.fn i))).sum+
          Y*((List.finRange n).map (fun i=>b i*r (p.fn i))).sum)))).sum := by
  rw [numeric_det_complete_row_term]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  rw [permutation_exponential_merge _ he]

#print axioms cell_coefficient
#print axioms numeric_det_complete_row_term
#print axioms perm_coefficient_merged
#print axioms finite_coeff_eq_merged
#print axioms merged_coefficient_zero_below_gap
#print axioms actual_exponential_matrix
#print axioms permutation_exponential_merge
#print axioms complete_exponential_determinant_value

end CubicActualCauchyCoefficient
