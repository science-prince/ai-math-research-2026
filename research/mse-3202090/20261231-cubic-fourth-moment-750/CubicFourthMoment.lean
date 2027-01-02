import Init
set_option maxHeartbeats 400000
namespace CubicMoment675Recurrence

def progressSq : Nat→Int→Int
  | 0,_ => 0
  | n+1,a => a*a+progressSq n (a+2)

theorem progress_sq_eq_range (n : Nat) (a : Int) :
    progressSq n a=((List.range n).map (fun j:Nat =>
      (a+2*(j:Int))*(a+2*(j:Int)))).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a*a+progressSq n (a+2)=_
    rw [ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have t (j : Nat) : a+2*((j.succ:Nat):Int)=(a+2)+2*(j:Int) := by
      rw [Int.natCast_succ]
      grind only
    simp only [Function.comp_def,t,Int.natCast_zero,Int.mul_zero,Int.add_zero]

theorem progress_sq_closed (n : Nat) (a : Int) :
    3*progressSq n a =
      3*(n:Int)*a*a+6*a*(n:Int)*((n:Int)-1)+2*(n:Int)*((n:Int)-1)*(2*(n:Int)-1) := by
  induction n generalizing a with
  | zero => simp [progressSq]
  | succ n ih =>
      calc
        _ = 3*a*a+3*progressSq n (a+2) := by rw [progressSq]; grind only
        _ = _ := by rw [ih,Int.natCast_succ]; grind only

def center (n i : Nat) : Int := 2*(i:Int)+1-(n:Int)

theorem translated_centered_squares (n : Nat) (A : Int) :
    3*((List.range n).map (fun i=>(A+center n i)*(A+center n i))).sum =
      (n:Int)*(3*A*A+(n:Int)*(n:Int)-1) := by
  have h (i : Nat) : A+center n i=(A+1-(n:Int))+2*(i:Int) := by
    unfold center
    grind only
  simp only [h,←progress_sq_eq_range,progress_sq_closed]
  grind only

#print axioms progress_sq_eq_range
#print axioms progress_sq_closed
#print axioms translated_centered_squares
end CubicMoment675Recurrence

namespace CubicFourthMoment
open CubicMoment675Recurrence

def fourth (a : Int) : Int := a*a*a*a
def quadratic (n : Nat) : Int := (n:Int)*(n:Int)-1
def quartic (n : Nat) : Int := quadratic n*(3*(n:Int)*(n:Int)-7)

def fourthRec : Nat→Int→Int→Int
  | 0, _, _ => 0
  | n+1, A, B => fourth (A-B*(n:Int))+fourthRec n (A+B) B

theorem fourth_rec_eq_range (n : Nat) (A B : Int) :
    fourthRec n A B=((List.range n).map (fun i=>fourth (A+B*center n i))).sum := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have first : A+B*center (n+1) 0=A-B*(n:Int) := by
      simp only [center,Int.natCast_succ,Int.natCast_zero] <;> grind only
    have tail (i : Nat) : A+B*center (n+1) i.succ=(A+B)+B*center n i := by
      simp only [center,Int.natCast_succ] <;> grind only
    change fourth (A-B*(n:Int))+fourthRec n (A+B) B=_
    rw [ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [first,tail,Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem fourth_rec_closed (n : Nat) (A B : Int) :
    15*fourthRec n A B=
      (n:Int)*(15*fourth A+30*A*A*B*B*quadratic n+fourth B*quartic n) := by
  induction n generalizing A with
  | zero => simp [fourthRec]
  | succ n ih =>
    calc
      _ = 15*fourth (A-B*(n:Int))+15*fourthRec n (A+B) B := by
        rw [fourthRec]
        grind only
      _ = _ := by
        rw [ih,Int.natCast_succ]
        unfold fourth quartic quadratic
        grind only

theorem scaled_centered_fourth (n : Nat) (A B : Int) :
    15*((List.range n).map (fun i=>fourth (A+B*center n i))).sum=
      (n:Int)*(15*fourth A+30*A*A*B*B*quadratic n+fourth B*quartic n) := by
  rw [←fourth_rec_eq_range,fourth_rec_closed]

private theorem scale_sum {I : Type} (xs : List I) (f : I→Int) (k : Int) :
    k*(xs.map f).sum=(xs.map (fun i=>k*f i)).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

private theorem sum_affine_two {I : Type} (xs : List I) (f g : I→Int) (A B C : Int) :
    (xs.map (fun i=>A*f i+B*g i+C)).sum=
      A*(xs.map f).sum+B*(xs.map g).sum+(xs.length:Int)*C := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

def rectFourth (R S m : Nat) : Int :=
  ((List.range R).map (fun r=>((List.range S).map
    (fun w=>fourth ((m:Int)*center R r+1*center S w))).sum)).sum

set_option maxHeartbeats 1200000 in
theorem exact_rect_fourth (R S m : Nat) :
    15*rectFourth R S m =
      (R:Int)*(S:Int)*(fourth (m:Int)*quartic R+
        10*(m:Int)*(m:Int)*quadratic R*quadratic S+quartic S) := by
  unfold rectFourth
  rw [scale_sum]
  simp only [scaled_centered_fourth]
  have point (i : Nat) :
      (S:Int)*(15*fourth ((m:Int)*center R i)+
         30*((m:Int)*center R i)*((m:Int)*center R i)*1*1*quadratic S+fourth 1*quartic S)
        = ((S:Int)*fourth (m:Int))*(15*fourth (center R i))+
          ((S:Int)*10*(m:Int)*(m:Int)*quadratic S)*(3*(center R i*center R i))+
          (S:Int)*quartic S := by
    unfold fourth
    grind only
  simp only [point,sum_affine_two,List.length_range]
  rw [←scale_sum (List.range R) (fun i=>fourth (center R i)) 15]
  rw [←scale_sum (List.range R) (fun i=>center R i*center R i) 3]
  have h4 := scaled_centered_fourth R 0 1
  simp only [show fourth 0=0 by decide,show fourth 1=1 by decide,
    Int.one_mul,Int.zero_mul,Int.mul_zero,Int.zero_add] at h4
  have h2 := translated_centered_squares R 0
  simp only [Int.zero_mul,Int.mul_zero,Int.zero_add] at h2
  rw [h4,h2]
  unfold quadratic
  grind only

theorem translated_numeric_check :
    15*fourthRec 5 (-3) 2=266235 := by decide +kernel

theorem rectangle_numeric_check : rectFourth 5 4 7=5460596 := by decide +kernel

#print axioms fourth_rec_eq_range
#print axioms fourth_rec_closed
#print axioms scaled_centered_fourth
#print axioms exact_rect_fourth
#print axioms translated_numeric_check
#print axioms rectangle_numeric_check

end CubicFourthMoment
