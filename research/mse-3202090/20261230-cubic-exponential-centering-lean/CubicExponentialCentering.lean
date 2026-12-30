
namespace CubicExponentialCentering

open Lean.Grind CubicActualSelectedMinor CubicSyntheticRoots CubicActualCentering
  CubicNumericActualDet

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

structure ExpLaws (exp : F→F) : Prop where
  zero : exp 0=1
  add : ∀ x y,exp (x+y)=exp x*exp y

theorem pow_exp (exp : F→F) (he : ExpLaws exp) (a : F) (n : Nat) :
    (exp a)^n=exp ((n:F)*a) := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,he.zero]
  | succ n ih =>
    rw [Semiring.pow_succ,ih,Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul,he.add]

theorem exp_sum {I : Type} (exp : F→F) (he : ExpLaws exp) (s : List I) (f : I→F) :
    (s.map (fun i=>exp (f i))).prod=exp ((s.map f).sum) := by
  induction s with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,he.zero]
  | cons a as ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,he.add,ih]

theorem determinant_col_scale {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F)
    (choices : List (SignedChoice F n)) :
    numericDet (fun i j=>M i j*v j) choices=
      numericDet M choices*((List.finRange n).map v).prod := by
  unfold numericDet
  rw [←CubicSyntheticRoots.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p _
  unfold numericChoice
  rw [prod_map_mul]
  grind only

theorem determinant_row_scale {n : Nat} (M : Fin n→Fin n→F) (v : Fin n→F) :
    numericDet (fun i j=>v i*M i j) (completeChoices F n)=
      ((List.finRange n).map v).prod*numericDet M (completeChoices F n) := by
  simp only [complete_numeric_det_eq]
  exact CubicDeterminantListLaws.canonical_det_scale v M

theorem scalar_int_sum {I : Type} (xs : List I) (f : I→Int) :
    (((xs.map f).sum:Int):F)=(xs.map (fun i=>(f i:F))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Ring.intCast_zero]
  | cons a as ih => simp only [List.map_cons,List.sum_cons,Ring.intCast_add,ih]

def phaseAvg (L : Nat) : F := ((L:F)-1)*(2:F)⁻¹

def tau {K L : Nat} (hL : 0<L) (i : Fin (K*L)) : F :=
  ((decodeRow hL i).2.val:F)-phaseAvg L

theorem tau_total_zero {K L : Nat} (hL : 0<L) (two : (2:F)≠0) :
    ((List.finRange (K*L)).map (tau hL : Fin (K*L)→F)).sum=0 := by
  let k := fun i : Fin (K*L)=>i.val/L
  let l := fun i : Fin (K*L)=>i.val%L
  have ri : Function.Injective (fun i=>(k i,l i)) := by
    intro i j e
    have d := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    have ii := Nat.mod_add_div i.val L
    have jj := Nat.mod_add_div j.val L
    change i.val/L=j.val/L at d
    change i.val%L=j.val%L at m
    rw [d,m,jj] at ii
    exact Fin.ext ii.symm
  have rows := CubicLaurentWindow.row_full_rect k l rfl ri
    (fun i => (Nat.div_lt_iff_lt_mul hL).mpr i.isLt) (fun i => Nat.mod_lt _ hL)
  let f := fun a : Nat×Nat => CubicCapacity.cent L a.2
  have sumEq : ((List.finRange (K*L)).map (fun i=>CubicCapacity.cent L (l i))).sum=0 := by
    change (List.map _ _).sum=0
    have e : CubicCapacity.island (CubicLaurentWindow.rowPairs k l) f=0 := by
      rw [CubicCapacity.island_perm _ rows]
      rw [CubicLaurentWindow.rect_sum_second]
      change (K:Int)*CubicCapacity.sumCent L=0
      rw [(CubicCapacity.centered_sum_and_sq L).1,Int.mul_zero]
    simpa only [CubicCapacity.island,CubicLaurentWindow.rowPairs,List.map_map,Function.comp_def,f] using e
  have eq : (tau hL : Fin (K*L)→F) = fun i=>((CubicCapacity.cent L (l i):Int):F)*(2:F)⁻¹ := by
    funext i
    have z := Ring.intCast_add (α:=F) 1 1
    change ((2:Int):F)=((1:Int):F)+((1:Int):F) at z
    rw [Ring.intCast_one] at z
    have iTwo : ((2:Int):F)=(2:F) := by grind only
    simp only [tau,phaseAvg,CubicCapacity.cent,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,
      Ring.intCast_natCast,Ring.intCast_one,iTwo]
    change (l i:F)-((L:F)-1)*(2:F)⁻¹ =
      ((2:F)*(l i:F)-(L:F)+1)*(2:F)⁻¹
    have g := Field.mul_inv_cancel two
    grind only
  rw [eq,CubicDeterminantListLaws.sum_map_mul_right,←scalar_int_sum,sumEq,
    Ring.intCast_zero,Semiring.zero_mul]

def centeredExpArray {K L R S : Nat} (hL : 0<L) (exp : F→F)
    (ell lam C Z Y : F) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) :
    Fin (K*L)→Fin (K*L)→F :=
  fun i j =>
    (((CubicDeterminantConstants.fac (decodeRow hL i).1.val:Nat):F)⁻¹*
      (Z*(((cols j).1.val*m+(cols j).2.val:Nat):F)-Z*C)^(decodeRow hL i).1.val)*
    exp (Z*tau hL i*ell*(((cols j).1.val*m+(cols j).2.val:Nat):F)-Z*tau hL i*ell*C-
      Y*tau hL i*((cols j).1.val:F)*lam)

theorem exponential_entry_factor {K L R S : Nat} (hL : 0<L) (exp : F→F)
    (he : ExpLaws exp) (ell lam C : F) (m : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (i j : Fin (K*L)) :
    centeredEntry hL (exp ((m:F)*ell-lam)) (exp ell) C m i (cols j)=
      exp (tau hL i*C*ell)*
      (centeredExpArray hL exp ell lam C 1 1 m cols i j*
       exp (phaseAvg L*(((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell))) := by
  unfold centeredExpArray centeredEntry
  simp only [Semiring.one_mul]
  simp only [pow_exp _ he,←he.add,Semiring.natCast_add,Semiring.natCast_mul]
  have e : (tau hL i*C*ell+
     (tau hL i*ell*(((cols j).1.val:F)*(m:F)+((cols j).2.val:F))-tau hL i*ell*C-
      tau hL i*((cols j).1.val:F)*lam+
      phaseAvg L*(((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell))) =
      ((decodeRow hL i).2.val:F)*
      (((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell) := by
    unfold tau
    grind only
  have h := congrArg exp e
  simp only [he.add] at h
  grind only

theorem centered_exponential_determinant {K L R S : Nat} (hL : 0<L) (exp : F→F)
    (he : ExpLaws exp) (ell lam C : F) (m : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (two : (2:F)≠0)
    (hnat : Function.Injective fun a : Nat=>(a:F)) :
    numericDet (fun i j=>laurentEntry hL pascalChoose (exp ((m:F)*ell-lam)) (exp ell) m i (cols j))
      (completeChoices F (K*L)) =
      exp (phaseAvg L*(((List.finRange (K*L)).map (fun j=>((cols j).1.val:F))).sum*
              ((m:F)*ell-lam)+((List.finRange (K*L)).map (fun j=>((cols j).2.val:F))).sum*ell))*
      numericDet (centeredExpArray hL exp ell lam C 1 1 m cols) (completeChoices F (K*L)) := by
  rw [←centered_minor_eq hL _ _ C m cols two hnat]
  simp only [exponential_entry_factor hL exp he]
  rw [determinant_row_scale,determinant_col_scale,exp_sum _ he,exp_sum _ he]
  rw [CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_right,
    tau_total_zero hL two,Semiring.zero_mul,Semiring.zero_mul,he.zero,Semiring.one_mul,
    CubicDeterminantListLaws.sum_map_mul_left,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_right,
    CommSemiring.mul_comm]

#print axioms pow_exp
#print axioms exp_sum
#print axioms determinant_col_scale
#print axioms determinant_row_scale
#print axioms tau_total_zero
#print axioms exponential_entry_factor
#print axioms centered_exponential_determinant

end CubicExponentialCentering
