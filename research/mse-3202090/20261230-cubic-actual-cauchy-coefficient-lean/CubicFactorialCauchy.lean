
namespace CubicFactorialCauchy

open Lean.Grind
open CubicDeterminantConstants (fac)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Field F]

def ecoef (a : F) (n : Nat) : F := a^n*(fac n:F)⁻¹

def conv (a b : Nat→F) (D : Nat) : F :=
  ((List.range (D+1)).map (fun i=>a i*b (D-i))).sum

def shift (k : Nat) (f : Nat→F) (D : Nat) : F := if k≤D then f (D-k) else 0

theorem ecoef_zero (a : F) : ecoef a 0=1 := by
  simp only [ecoef,Semiring.pow_zero,fac,Semiring.natCast_one,Field.inv_one,Semiring.mul_one]

theorem nat_cast_succ_nonzero (n : Nat) (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((n+1:Nat):F)≠0 := by
  intro e
  have h := hn (e.trans Semiring.natCast_zero.symm)
  omega

theorem ecoef_derivative (a : F) (n : Nat) (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((n+1:Nat):F)*ecoef a (n+1)=a*ecoef a n := by
  have q := Field.mul_inv_cancel (nat_cast_succ_nonzero n hn)
  rw [ecoef,ecoef,fac,Semiring.natCast_mul,Field.inv_mul,Semiring.pow_succ]
  grind only

theorem conv_succ_left_weight (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((List.range (n+1+1)).map (fun i : Nat=>(i:F)*ecoef a i*ecoef b (n+1-i))).sum =
    a*conv (ecoef a) (ecoef b) n := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def, List.sum_cons,
    Semiring.natCast_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
  unfold conv
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i _
  have h : n+1-i.succ=n-i := by omega
  rw [h]
  change (((i+1:Nat):F)*ecoef a (i+1))*ecoef b (n-i)=_
  rw [ecoef_derivative a i hn,Semiring.mul_assoc]

theorem conv_succ_right_weight (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((List.range (n+1+1)).map (fun i=>((n+1-i:Nat):F)*ecoef a i*ecoef b (n+1-i))).sum =
    b*conv (ecoef a) (ecoef b) n := by
  rw [List.range_succ,CubicSyntheticRoots.field_list_sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_self,
    Semiring.natCast_zero,Semiring.zero_mul,Semiring.add_zero]
  unfold conv
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i hi
  have e : n+1-i=(n-i)+1 := by have h := List.mem_range.mp hi; omega
  rw [e]
  have h := ecoef_derivative b (n-i) hn
  grind only

theorem conv_exp_eq (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    conv (ecoef a) (ecoef b) n=ecoef (a+b) n := by
  induction n with
  | zero =>
    simp [conv,ecoef_zero,Semiring.mul_one,Semiring.add_zero]
  | succ n ih =>
    have spl : ((n+1:Nat):F)*conv (ecoef a) (ecoef b) (n+1) =
        ((List.range (n+1+1)).map (fun i : Nat=>(i:F)*ecoef a i*ecoef b (n+1-i))).sum+
        ((List.range (n+1+1)).map (fun i=>((n+1-i:Nat):F)*ecoef a i*ecoef b (n+1-i))).sum := by
      unfold conv
      rw [←CubicDeterminantListLaws.sum_map_mul_left,←CubicDeterminantListLaws.sum_map_add]
      apply congrArg (fun l : List F=>l.sum)
      apply List.map_congr_left
      intro i hi
      have e : i+(n+1-i)=n+1 := Nat.add_sub_of_le (Nat.le_of_lt_succ (List.mem_range.mp hi))
      have ec := congrArg (fun x : Nat=>(x:F)) e
      rw [Semiring.natCast_add] at ec
      grind only
    rw [conv_succ_left_weight a b n hn,conv_succ_right_weight a b n hn,ih] at spl
    have ds := ecoef_derivative (a+b) n hn
    have nz := nat_cast_succ_nonzero n hn
    have hc := Field.inv_mul_cancel nz
    grind only

theorem shift_zero (f : Nat→F) : shift 0 f=f := by
  funext n
  simp [shift]

theorem conv_shift_left (a b : Nat→F) (k D : Nat) :
    conv (shift k a) b D=shift k (conv a b) D := by
  induction k generalizing D with
  | zero => rw [shift_zero,shift_zero]
  | succ k ih =>
    cases D with
    | zero => simp [conv,shift,Semiring.zero_mul,Semiring.add_zero]
    | succ D =>
      unfold conv
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
      have z : shift (k+1) a 0=0 := by simp [shift]
      rw [z,Semiring.zero_mul,AddCommMonoid.zero_add]
      have e : ((List.range (D+1)).map (fun x=>shift (k+1) a x.succ*b (D+1-x.succ))).sum =
          conv (shift k a) b D := by
        unfold conv
        apply congrArg (fun l : List F=>l.sum)
        apply List.map_congr_left
        intro i hi
        simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      rw [e,ih]
      simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,conv]

theorem conv_shift_right (a b : Nat→F) (k D : Nat) :
    conv a (shift k b) D=shift k (conv a b) D := by
  induction k generalizing D with
  | zero => rw [shift_zero,shift_zero]
  | succ k ih =>
    cases D with
    | zero => simp [conv,shift,Semiring.mul_zero,Semiring.add_zero]
    | succ D =>
      unfold conv
      rw [List.range_succ,CubicSyntheticRoots.field_list_sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_self]
      have z : shift (k+1) b 0=0 := by simp [shift]
      simp only [z,Semiring.mul_zero,Semiring.add_zero]
      have e : ((List.range (D+1)).map (fun x=>a x*shift (k+1) b (D+1-x))).sum =
          conv a (shift k b) D := by
        unfold conv
        apply congrArg (fun l : List F=>l.sum)
        apply List.map_congr_left
        intro i hi
        have e : D+1-i=(D-i)+1 := by have h := List.mem_range.mp hi; omega
        simp only [shift,e,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      rw [e,ih]
      simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,conv]

theorem shift_add (k l : Nat) (a : Nat→F) (D : Nat) :
    shift k (shift l a) D=shift (k+l) a D := by
  unfold shift
  by_cases h : k≤D
  · by_cases h' : l≤D-k
    · have c : k+l≤D := by omega
      have e : D-k-l=D-(k+l) := by omega
      simp only [h,h',c,e,if_true]
    · have c : ¬ k+l≤D := by omega
      simp only [h,h',c,if_true,if_false]
  · have c : ¬ k+l≤D := by omega
    simp only [h,c,if_false]

theorem conv_shifted_exp (a b : F) (k l D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    conv (shift k (ecoef a)) (shift l (ecoef b)) D=shift (k+l) (ecoef (a+b)) D := by
  have e : conv (shift k (ecoef a)) (shift l (ecoef b)) =
      shift k (shift l (conv (ecoef a) (ecoef b))) := by
    funext j
    rw [conv_shift_left]
    apply congrArg (fun v=>shift k v j)
    funext t
    rw [conv_shift_right]
  rw [e,shift_add]
  apply congrArg (fun v=>shift (k+l) v D)
  funext j
  exact conv_exp_eq a b j hn

#print axioms ecoef_zero
#print axioms ecoef_derivative
#print axioms conv_succ_left_weight
#print axioms conv_succ_right_weight
#print axioms conv_exp_eq
#print axioms conv_shift_left
#print axioms conv_shift_right
#print axioms shift_add
#print axioms conv_shifted_exp

end CubicFactorialCauchy
