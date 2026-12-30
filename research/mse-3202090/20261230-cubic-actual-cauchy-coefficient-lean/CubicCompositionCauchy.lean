
namespace CubicCompositionCauchy

open Lean.Grind CubicFactorialCauchy
open CubicDeterminantConstants (degreeCompositions degAt)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Field F]

def composition {n : Nat} (a : Fin n→Nat→F) (D : Nat) : F :=
  ((degreeCompositions n D).map (fun ds=>
    ((List.finRange n).map (fun i=>a i (degAt ds i))).prod)).sum

theorem compose_succ {n : Nat} (a : Fin (n+1)→Nat→F) (D : Nat) :
    composition a D=conv (a 0) (composition (fun i : Fin n=>a i.succ)) D := by
  unfold composition conv
  rw [degreeCompositions,CubicDeterminantPivot.field_sum_flatMap]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro t h
  rw [←CubicDeterminantListLaws.sum_map_mul_left,List.map_map]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro ds hs
  simp only [Function.comp_def,List.finRange_succ,List.map_cons,List.map_map,List.prod_cons]
  rfl

theorem compose_row_constant {n : Nat} (a : Fin n→Nat→F) (c : Fin n→F) (D : Nat) :
    composition (fun i d=>c i*a i d) D=((List.finRange n).map c).prod*composition a D := by
  unfold composition
  simp only [CubicDeterminantListLaws.product_map_pair,←CubicDeterminantListLaws.sum_map_mul_left]

theorem compose_shifted_exp {n : Nat} (a : Fin n→F) (k : Fin n→Nat) (D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    composition (fun i=>shift (k i) (ecoef (a i))) D=
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map a).sum) D := by
  induction n generalizing D with
  | zero =>
    cases D with
    | zero => simp [composition,degreeCompositions,shift,ecoef_zero,Semiring.add_zero]
    | succ D =>
      simp only [composition,degreeCompositions,Nat.succ_ne_zero,if_false,List.map_nil,List.sum_nil,
        List.finRange_zero,shift_zero,ecoef,Semiring.pow_succ,Semiring.mul_zero,Semiring.zero_mul]
  | succ n ih =>
    simp only [List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,List.sum_cons]
    rw [compose_succ]
    have e : composition (fun i : Fin n=>shift (k i.succ) (ecoef (a i.succ))) =
        shift ((List.finRange n).map (fun i=>k i.succ)).sum
          (ecoef ((List.finRange n).map (fun i=>a i.succ)).sum) := by
      funext t
      exact ih (fun i=>a i.succ) (fun i=>k i.succ) t
    rw [e,conv_shifted_exp _ _ _ _ _ hn]

theorem compose_exp {n : Nat} (a : Fin n→F) (D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    composition (fun i=>ecoef (a i)) D=ecoef ((List.finRange n).map a).sum D := by
  have t := compose_shifted_exp a (fun _=>0) D hn
  have h : ((List.finRange n).map (fun _=>(0:Nat))).sum=0 := by
    have g (l : List (Fin n)) : (l.map (fun _=>(0:Nat))).sum=0 := by
      induction l with
      | nil => rfl
      | cons i is ih => simp [ih]
    exact g _
  simpa only [h,shift_zero] using t

def bicomp {n : Nat} (a b : Fin n→Nat→F) (D C : Nat) : F :=
  ((degreeCompositions n D).map (fun ds=>
    ((degreeCompositions n C).map (fun cs=>
      ((List.finRange n).map (fun i=>a i (degAt ds i)*b i (degAt cs i))).prod)).sum)).sum

theorem bicomp_factor {n : Nat} (a b : Fin n→Nat→F) (D C : Nat) :
    bicomp a b D C=composition a D*composition b C := by
  unfold bicomp composition
  rw [←CubicDeterminantListLaws.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro ds hd
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  simp only [CubicDeterminantListLaws.product_map_pair]

theorem bicomp_row_constant {n : Nat} (a b : Fin n→Nat→F) (c : Fin n→F) (D C : Nat) :
    bicomp (fun i d=>c i*a i d) b D C=((List.finRange n).map c).prod*bicomp a b D C := by
  rw [bicomp_factor,bicomp_factor,compose_row_constant,Semiring.mul_assoc]

#print axioms compose_succ
#print axioms compose_row_constant
#print axioms compose_shifted_exp
#print axioms compose_exp
#print axioms bicomp_factor
#print axioms bicomp_row_constant

end CubicCompositionCauchy
