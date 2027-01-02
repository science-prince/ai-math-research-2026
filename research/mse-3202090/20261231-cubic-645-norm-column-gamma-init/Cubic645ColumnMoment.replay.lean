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

set_option maxHeartbeats 450000
namespace CubicMoment675Integer

theorem compare_full_rect_coefficients (R S m : Int)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    43*(m*m*(R*R-1)+(S*S-1))≤
      45*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤m := by omega
  have A0 : 0≤A := Int.mul_nonneg (by omega) m0
  have B0 : 0≤B := by unfold B; omega
  have ab : B≤A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤(m*m)*((R-1)*(2*R-88)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤(S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤86*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤B*(90*A-84*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      45*(A+B)*(A+B)-43*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-88))+86*((S-1)*(S-2))+B*(90*A-84*B) := by
    unfold A B
    grind only
  change 43*(m*m*(R*R-1)+(S*S-1))≤45*(A+B)*(A+B)
  omega

theorem bound_selected_with_rect_identity (R S m full selected : Int)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) (hsel : selected≤full)
    (hfull : 3*full=R*S*(m*m*(R*R-1)+(S*S-1))) :
    129*selected≤45*R*S*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  have t := compare_full_rect_coefficients R S m hR hS hSm
  have h := Int.mul_le_mul_of_nonneg_left t (Int.mul_nonneg (by omega) (by omega) : 0≤R*S)
  have e : 129*full=(R*S)*(43*(m*m*(R*R-1)+(S*S-1))) := by grind only
  calc
    _ ≤ 129*full := by omega
    _ = _ := e
    _ ≤ (R*S)*(45*((R-1)*m+(S-1))*((R-1)*m+(S-1))) := h
    _ = _ := by grind only

theorem exact_boundary_sharp :
   43*((17:Int)*17*(44*44-1)+(1*1-1))=45*((44-1)*17+(1-1))*((44-1)*17+(1-1)) := by
  decide +kernel

#print axioms compare_full_rect_coefficients
#print axioms bound_selected_with_rect_identity
#print axioms exact_boundary_sharp
end CubicMoment675Integer


namespace CubicMoment675Full
open CubicMoment675Recurrence

private theorem scale_sum {I : Type} (xs : List I) (f : I→Int) (k : Int) :
    k*(xs.map f).sum=(xs.map (fun i=>k*f i)).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

private theorem sum_affine {I : Type} (xs : List I) (f : I→Int) (A B : Int) :
    (xs.map (fun i=>A*f i+B)).sum=A*(xs.map f).sum+(xs.length:Int)*B := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

def rectMoment (R S m : Nat) : Int :=
    ((List.range R).map (fun r=>((List.range S).map
      (fun w=>((m:Int)*center R r+center S w)*((m:Int)*center R r+center S w))).sum)).sum

theorem exact_rect_moment (R S m : Nat) :
    3*rectMoment R S m =
      (R:Int)*(S:Int)*((m:Int)*(m:Int)*((R:Int)*(R:Int)-1)+((S:Int)*(S:Int)-1)) := by
  unfold rectMoment
  rw [scale_sum]
  simp only [translated_centered_squares]
  have point (i : Nat) :
      (S:Int)*(3*((m:Int)*center R i)*((m:Int)*center R i)+(S:Int)*(S:Int)-1) =
      ((S:Int)*(m:Int)*(m:Int))*(3*(center R i*center R i))+
      (S:Int)*((S:Int)*(S:Int)-1) := by grind only
  simp only [point,sum_affine,List.length_range]
  rw [←scale_sum (List.range R) (fun i=>center R i*center R i) 3]
  have h := translated_centered_squares R 0
  simp only [Int.zero_add,Int.mul_zero,Int.zero_mul] at h
  rw [h]
  grind only

private theorem sum_filter_le_of_nonneg {I : Type} (xs : List I) (keep : I→Bool)
    (f : I→Int) (nonneg : ∀ a,0≤f a) :
    ((xs.filter keep).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have z := nonneg a
      cases h : keep a <;> simp [List.filter_cons,h] <;> omega

private theorem sum_map_le_pointwise {I : Type} (xs : List I) (f g : I→Int)
    (h : ∀ a,f a≤g a) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have e := h a
    simp only [List.map_cons,List.sum_cons]
    omega

def selectedRectMoment (R S m : Nat) (choose : Nat→Nat→Bool) : Int :=
    ((List.range R).map (fun r=>(((List.range S).filter (choose r)).map
      (fun w=>((m:Int)*center R r+center S w)*((m:Int)*center R r+center S w))).sum)).sum

theorem selected_rect_moment_le (R S m : Nat) (choose : Nat→Nat→Bool) :
    selectedRectMoment R S m choose≤rectMoment R S m := by
  unfold selectedRectMoment rectMoment
  apply sum_map_le_pointwise
  intro r
  apply sum_filter_le_of_nonneg
  intro w
  let z := (m:Int)*center R r+center S w
  change 0≤z*z
  by_cases h : 0≤z
  · exact Int.mul_nonneg h h
  · have z0 : z≤0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos z0 z0

theorem t675_selected_moment_bound (R S m : Nat) (choose : Nat→Nat→Bool)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    129*selectedRectMoment R S m choose≤
      45*(R:Int)*(S:Int)*(((R:Int)-1)*(m:Int)+((S:Int)-1))*
        (((R:Int)-1)*(m:Int)+((S:Int)-1)) := by
  have r : (44:Int)≤(R:Int) := by omega
  have s : (1:Int)≤(S:Int) := by omega
  have sm : (S:Int)≤(m:Int) := by omega
  exact CubicMoment675Integer.bound_selected_with_rect_identity
    (R:Int) (S:Int) (m:Int) (rectMoment R S m) (selectedRectMoment R S m choose)
    r s sm (selected_rect_moment_le R S m choose) (exact_rect_moment R S m)

theorem actual_simple_rect : rectMoment 5 4 7=7940 := by decide +kernel
theorem actual_simple_filtered_rect :
    selectedRectMoment 5 4 7 (fun r w=>decide ((r+w)%3=1))≤7940 := by
  rw [←actual_simple_rect]
  exact selected_rect_moment_le 5 4 7 _

#print axioms exact_rect_moment
#print axioms selected_rect_moment_le
#print axioms t675_selected_moment_bound
#print axioms actual_simple_rect
#print axioms actual_simple_filtered_rect
end CubicMoment675Full


namespace CubicMoment675ActualColumns
open CubicMoment675Recurrence (center)
open CubicMoment675Full (selectedRectMoment)

def gridPairs (rs ws : List Nat) : List (Nat×Nat) :=
    rs.flatMap (fun r=>ws.map (fun w=>(r,w)))

def valCol {N R S : Nat} (cols : Fin N→Fin R×Fin S) (j : Fin N) : Nat×Nat :=
  ((cols j).1.val,(cols j).2.val)

private theorem map_nodup_of_inj {A B : Type} (f : A→B) (inj : Function.Injective f)
    (xs : List A) (nd : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup at nd ⊢
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro a b heq e
  exact heq (inj e)

theorem grid_nodup (rs ws : List Nat) (hr : rs.Nodup) (hw : ws.Nodup) :
    (gridPairs rs ws).Nodup := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
      obtain ⟨hnr,hrr⟩ := List.nodup_cons.mp hr
      change ((ws.map (fun w=>(r,w))) ++ gridPairs rs ws).Nodup
      refine List.nodup_append.mpr ⟨map_nodup_of_inj (fun w=>(r,w))
        (fun _ _ h=>congrArg Prod.snd h) ws hw,ih hrr,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨w,_,E⟩ := List.mem_map.mp hx
      obtain ⟨r',hr',he⟩ := List.mem_flatMap.mp hy
      obtain ⟨w',_,E'⟩ := List.mem_map.mp he
      have q : r'=r := (congrArg Prod.fst E').trans (congrArg Prod.fst E).symm
      exact hnr (q ▸ hr')

theorem valCol_inj {N R S : Nat} (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) : Function.Injective (valCol cols) := by
  intro a b e
  apply inj
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst e)
  · exact Fin.ext (congrArg Prod.snd e)

def actualCols {N R S : Nat} (cols : Fin N→Fin R×Fin S) : List (Nat×Nat) :=
  (List.finRange N).map (valCol cols)

theorem actual_cols_perm_filter {N R S : Nat} (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) :
    (actualCols cols).Perm ((gridPairs (List.range R) (List.range S)).filter
      (fun p=>(actualCols cols).contains p)) := by
  have hnd : (actualCols cols).Nodup :=
    map_nodup_of_inj (valCol cols) (valCol_inj cols inj) _ (List.nodup_finRange N)
  have gnd : (gridPairs (List.range R) (List.range S)).Nodup :=
    grid_nodup (List.range R) (List.range S) List.nodup_range List.nodup_range
  have fnd := (List.filter_sublist (p:=fun p=>(actualCols cols).contains p)).nodup gnd
  apply (List.perm_ext_iff_of_nodup hnd fnd).mpr
  intro p
  rw [List.mem_filter,List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨j,_,jp⟩ := List.mem_map.mp h
    have vp : valCol cols j∈gridPairs (List.range R) (List.range S) :=
      List.mem_flatMap.mpr ⟨(cols j).1.val,List.mem_range.mpr (cols j).1.isLt,
        List.mem_map.mpr ⟨(cols j).2.val,List.mem_range.mpr (cols j).2.isLt,rfl⟩⟩
    exact ⟨jp ▸ vp,h⟩
  · exact fun h=>h.2

private theorem int_sum_of_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans p q ihp ihq => exact ihp.trans ihq

def momentValue (R S m : Nat) (p : Nat×Nat) : Int :=
  let z := (m:Int)*center R p.1+center S p.2
  z*z

private theorem sum_grid_filter (rs ws : List Nat) (choose : Nat→Nat→Bool) (f : Nat×Nat→Int) :
    (((gridPairs rs ws).filter (fun p=>choose p.1 p.2)).map f).sum =
      (rs.map (fun r=>((ws.filter (choose r)).map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w))++gridPairs rs ws).filter
        (fun p=>choose p.1 p.2)).map f).sum=_
    simp only [List.filter_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.filter_map,List.map_map,Function.comp_def,ih]

/-- Directly for the same injective column map used by a determinant. -/
theorem actual_injective_cols_moment_675 {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    129*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤
      45*(R:Int)*(S:Int)*(((R:Int)-1)*(m:Int)+((S:Int)-1))*
        (((R:Int)-1)*(m:Int)+((S:Int)-1)) := by
  let choose (r w : Nat) := (actualCols cols).contains (r,w)
  have p := actual_cols_perm_filter cols inj
  have sum := int_sum_of_perm (p.map (momentValue R S m))
  change (((actualCols cols).map (momentValue R S m)).sum) =
      (((gridPairs (List.range R) (List.range S)).filter (fun q=>choose q.1 q.2)).map
        (momentValue R S m)).sum at sum
  rw [sum_grid_filter] at sum
  have e : ((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum =
      selectedRectMoment R S m choose := by
    simpa only [actualCols,List.map_map,Function.comp_def,selectedRectMoment,momentValue] using sum
  rw [e]
  exact CubicMoment675Full.t675_selected_moment_bound R S m choose hR hS hSm

#print axioms grid_nodup
#print axioms valCol_inj
#print axioms actual_cols_perm_filter
#print axioms sum_grid_filter
#print axioms actual_injective_cols_moment_675
end CubicMoment675ActualColumns


namespace CubicMoment675Normalized
open CubicMoment675ActualColumns

/-- Division-free form of (279/50)/(N W^2) times the selected square
    sum being strictly below 1001/500. -/
theorem normalized_integer_compare (R S N W M : Int)
    (n0 : 0<N) (w0 : 0<W)
    (ratio : 10000*R*S≤10284*N)
    (moment : 129*M≤45*R*S*W*W) :
    139500*M<50050*N*W*W := by
  have w2 : 0<W*W := Int.mul_pos w0 w0
  have nW : 0<N*(W*W) := Int.mul_pos n0 w2
  have c0 : 0≤139500*45*(W*W) := Int.mul_nonneg (by decide) (Int.le_of_lt w2)
  have one : (129*10000)*(139500*M) ≤ (139500*10000)*(45*R*S*W*W) := by
    calc
      _ = (139500*10000)*(129*M) := by grind only
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left moment (by decide)
  have two : (139500*10000)*(45*R*S*W*W) ≤ (139500*45*10284)*(N*(W*W)) := by
    calc
      _ = (139500*45*(W*W))*(10000*R*S) := by grind only
      _ ≤ (139500*45*(W*W))*(10284*N) := Int.mul_le_mul_of_nonneg_left ratio c0
      _ = _ := by grind only
  have three : (139500*45*10284)*(N*(W*W)) < (129*10000)*(50050*N*W*W) := by
    calc
      _ < (129*10000*50050)*(N*(W*W)) := Int.mul_lt_mul_of_pos_right (by decide) nW
      _ = _ := by grind only
  have combo := Int.lt_of_le_of_lt (Int.le_trans one two) three
  omega

theorem normalized_injective_columns_675 {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hN : 0<N) (hR : 44≤R) (hS : 1≤S) (hSm : S≤m)
    (ratio : (10000:Int)*(R:Int)*(S:Int)≤10284*(N:Int)) :
    let W := ((R:Int)-1)*(m:Int)+((S:Int)-1)
    139500*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum <
      50050*(N:Int)*W*W := by
  dsimp only []
  have n0 : 0<(N:Int) := by omega
  have r0 : 0<(R:Int)-1 := by omega
  have m0 : 0<(m:Int) := by omega
  have a0 := Int.mul_pos r0 m0
  have w0 : 0<((R:Int)-1)*(m:Int)+((S:Int)-1) := by omega
  exact normalized_integer_compare (R:Int) (S:Int) (N:Int) _
    (((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum)
    n0 w0 ratio (actual_injective_cols_moment_675 m cols inj hR hS hSm)

#print axioms normalized_integer_compare
#print axioms normalized_injective_columns_675
end CubicMoment675Normalized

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

namespace CubicFourthMomentBound
open CubicMoment675Recurrence CubicFourthMoment

def cube (a : Int) : Int := a*a*a
def cap (n : Int) : Int := (n+2)*(3*n*n+6*n-4)
def form (n s m : Int) : Int :=
  fourth m*(n*cap n)+10*m*m*(n*(n+2))*(s*(s+2))+s*cap s

theorem fourth_nonneg (x : Int) : 0≤fourth x := by
  have eq : fourth x=(x*x)*(x*x) := by unfold fourth; grind only
  rw [eq]
  have h : 0≤x*x := by
    by_cases hx : 0≤x
    · exact Int.mul_nonneg hx hx
    · have h' : x≤0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
  exact Int.mul_nonneg h h

private theorem cap_coeff (n : Int) (hn : 3≤n) :
    30*n*(n+2)+15≤4*cap n := by
  let u := n-3
  have hu : 0≤u := by dsimp only [u]; omega
  have h2 := Int.mul_nonneg hu hu
  have h3 := Int.mul_nonneg h2 hu
  have id : 4*cap n-(30*n*(n+2)+15)=12*(u*u*u)+126*(u*u)+404*u+355 := by
    unfold cap u
    grind only
  omega

private theorem cap_small (s : Int) (hs : 0≤s) : s*cap s≤15*fourth s := by
  by_cases z : s=0
  · subst s
    decide
  · let u := s-1
    have hu : 0≤u := by dsimp only [u]; omega
    have h2 := Int.mul_nonneg hu hu
    have h3 := Int.mul_nonneg h2 hu
    have id : 15*cube s-cap s=12*(u*u*u)+24*(u*u)+4*u := by
      unfold cube cap u
      grind only
    have h : cap s≤15*cube s := by omega
    have e := Int.mul_le_mul_of_nonneg_left h hs
    have f : s*(15*cube s)=15*fourth s := by unfold cube fourth; grind only
    rw [f] at e
    exact e

private theorem cube_mono (s m : Int) (hs : 0≤s) (h : s≤m) : cube s≤cube m := by
  have m0 : 0≤m := by omega
  unfold cube
  calc
    _ ≤ s*s*m := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hs hs)
    _ ≤ s*m*m := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h hs) m0
    _ ≤ m*m*m := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h m0) m0

private theorem fourth_expanded_lower (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    fourth x+4*cube x*y≤fourth (x+y) := by
  have h2 := Int.mul_nonneg (Int.mul_nonneg hx hx) (Int.mul_nonneg hy hy)
  have h3 := Int.mul_nonneg hx (Int.mul_nonneg (Int.mul_nonneg hy hy) hy)
  have h4 := fourth_nonneg y
  have id : fourth (x+y)=fourth x+4*cube x*y+6*(x*x*(y*y))+4*(x*(y*y*y))+fourth y := by
    unfold cube fourth
    grind only
  rw [id]
  omega

set_option maxHeartbeats 2000000 in
theorem width_comparison (n s m : Int) (hn : 3≤n) (hs : 0≤s) (hm : 1≤m) (hsm : s≤m) :
    cube n*form n s m≤cap n*fourth (n*m+s) := by
  have n0 : 0≤n := by omega
  have m0 : 0≤m := by omega
  have n2 : 0≤n+2 := by omega
  have n3 : 0≤cube n := Int.mul_nonneg (Int.mul_nonneg n0 n0) n0
  have cap0 : 0≤cap n := by
    have h := cap_coeff n hn
    have a := Int.mul_nonneg (by decide : (0:Int)≤30) (Int.mul_nonneg n0 n2)
    have eq : 30*(n*(n+2))=30*n*(n+2) := by grind only
    rw [eq] at a
    omega
  let X := cube m*s
  have X0 : 0≤X := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg m0 m0) m0) hs
  let H := 10*m*m*n*(n+2)*s
  have H0 : 0≤H :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide : (0:Int)≤10) m0) m0) n0) n2) hs
  have cross : 10*m*m*(n*(n+2))*(s*(s+2))≤(30*n*(n+2))*X := calc
    _ = H*(s+2) := by unfold H; grind only
    _ ≤ H*(3*m) := Int.mul_le_mul_of_nonneg_left (by omega) H0
    _ = _ := by unfold H X cube; grind only
  have tail : s*cap s≤15*X := calc
    _ ≤ 15*fourth s := cap_small s hs
    _ ≤ 15*(s*cube m) := by
      apply Int.mul_le_mul_of_nonneg_left _ (by decide)
      have e : fourth s=s*cube s := by unfold fourth cube; grind only
      rw [e]
      exact Int.mul_le_mul_of_nonneg_left (cube_mono s m hs hsm) hs
    _ = _ := by unfold X; grind only
  have hTail : 10*m*m*(n*(n+2))*(s*(s+2))+s*cap s≤(4*cap n)*X := calc
    _ ≤ (30*n*(n+2))*X+15*X := Int.add_le_add cross tail
    _ = (30*n*(n+2)+15)*X := by grind only
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right (cap_coeff n hn) X0
  have hComb := Int.add_le_add_left hTail (fourth m*(n*cap n))
  have hl := Int.mul_le_mul_of_nonneg_left hComb n3
  calc
    _ ≤ cube n*(fourth m*(n*cap n)+(4*cap n)*X) := by
      unfold form
      have e : fourth m*(n*cap n)+10*m*m*(n*(n+2))*(s*(s+2))+s*cap s =
          fourth m*(n*cap n)+(10*m*m*(n*(n+2))*(s*(s+2))+s*cap s) := by grind only
      rw [e]
      exact hl
    _ = cap n*(fourth (n*m)+4*cube (n*m)*s) := by
      unfold X cube fourth
      grind only
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left (fourth_expanded_lower (n*m) s (Int.mul_nonneg n0 m0) hs) cap0

private theorem cap_large (n : Int) (hn : 43≤n) : 250*cap n≤821*cube n := by
  let u := n-43
  have hu : 0≤u := by dsimp only [u]; omega
  have h2 := Int.mul_nonneg hu hu
  have h3 := Int.mul_nonneg h2 hu
  have id : 821*cube n-250*cap n=71*(u*u*u)+6159*(u*u)+133837*u+13997 := by
    unfold cap cube u
    grind only
  omega

def width (R S m : Nat) : Int := ((R:Int)-1)*(m:Int)+((S:Int)-1)

set_option maxHeartbeats 2000000 in
theorem rectangular_width_bound (R S m : Nat)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    3750*rectFourth R S m≤821*(R:Int)*(S:Int)*fourth (width R S m) := by
  let n : Int := (R:Int)-1
  let s : Int := (S:Int)-1
  have n43 : 43≤n := by dsimp only [n]; omega
  have s0 : 0≤s := by dsimp only [s]; omega
  have m1 : (1:Int)≤m := by omega
  have sm : s≤(m:Int) := by dsimp only [s]; omega
  have mC := width_comparison n s (m:Int) (by omega) s0 m1 sm
  have F : 15*rectFourth R S m=(R:Int)*(S:Int)*form n s (m:Int) := by
    rw [exact_rect_fourth]
    unfold form n s cap quartic quadratic
    grind only
  have r0 : (0:Int)≤R := by omega
  have s0' : (0:Int)≤S := by omega
  have RS0 : 0≤(R:Int)*(S:Int) := Int.mul_nonneg r0 s0'
  have n3 : 0<cube n := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have w : n*(m:Int)+s=width R S m := rfl
  rw [w] at mC
  refine Int.le_of_mul_le_mul_left ?_ n3
  calc
    _ = (250*((R:Int)*(S:Int)))*(cube n*form n s (m:Int)) := by
       have h : cube n*(3750*rectFourth R S m)=(250*cube n)*(15*rectFourth R S m) := by grind only
       rw [h,F]
       grind only
    _ ≤ (250*((R:Int)*(S:Int)))*(cap n*fourth (width R S m)) :=
      Int.mul_le_mul_of_nonneg_left mC (Int.mul_nonneg (by decide) RS0)
    _ = (250*cap n)*((R:Int)*(S:Int)*fourth (width R S m)) := by grind only
    _ ≤ _ := by
      have e := Int.mul_le_mul_of_nonneg_right (cap_large n n43)
        (Int.mul_nonneg RS0 (fourth_nonneg (width R S m)))
      have swap : (821*cube n)*((R:Int)*(S:Int)*fourth (width R S m)) =
        cube n*(821*(R:Int)*(S:Int)*fourth (width R S m)) := by grind only
      rwa [swap] at e

theorem normalized_rect_example : 3750*rectFourth 44 8 11≤
    821*(44:Int)*8*fourth (width 44 8 11) := by decide +kernel

#print axioms cap_coeff
#print axioms cap_small
#print axioms width_comparison
#print axioms cap_large
#print axioms rectangular_width_bound
#print axioms normalized_rect_example
end CubicFourthMomentBound


namespace CubicMoment675ActualColumns
theorem sum_perm_for_moments {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := int_sum_of_perm h
end CubicMoment675ActualColumns
namespace CubicSelectedFourthMoment
open CubicMoment675Recurrence CubicMoment675ActualColumns CubicFourthMoment CubicFourthMomentBound

private theorem sum_grid (rs ws : List Nat) (f : Nat×Nat→Int) :
    ((gridPairs rs ws).map f).sum=(rs.map (fun r=>(ws.map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change ((ws.map (fun w=>(r,w))++gridPairs rs ws).map f).sum=_
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,ih]

private theorem sum_filter_nonneg {I : Type} (xs : List I) (q : I→Bool) (f : I→Int)
    (nonneg : ∀ i,0≤f i) : ((xs.filter q).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have n := nonneg a
    cases h : q a <;> simp [List.filter_cons,h] <;> omega

def zInt (R S m : Nat) (p : Nat×Nat) : Int :=
  (m:Int)*center R p.1+1*center S p.2

def selectedFourth {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S) : Int :=
  ((List.finRange N).map (fun i=>fourth (zInt R S m (valCol cols i)))).sum

theorem selected_le_rectangle {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols) :
    selectedFourth m cols≤rectFourth R S m := by
  let f := fun ij => fourth (zInt R S m ij)
  let g := gridPairs (List.range R) (List.range S)
  let q := fun ij => (actualCols cols).contains ij
  have e : selectedFourth m cols=((actualCols cols).map f).sum := by
    simp only [selectedFourth,actualCols,List.map_map,Function.comp_def,f]
  have p := actual_cols_perm_filter cols inj
  have hs : ((actualCols cols).map f).sum=((g.filter q).map f).sum :=
    sum_perm_for_moments (p.map f)
  have h := sum_filter_nonneg g q f (fun i=>fourth_nonneg (zInt R S m i))
  have eq : (g.map f).sum=rectFourth R S m := by
    simpa only [g,f,zInt,rectFourth] using sum_grid (List.range R) (List.range S) f
  rw [e,hs,←eq]
  exact h

set_option maxHeartbeats 2000000 in
theorem actual_cols_normalized_fourth {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m)
    (density : 100*(R:Int)*(S:Int)≤103*(N:Int)) :
    500*selectedFourth m cols≤113*(N:Int)*fourth (width R S m) := by
  let W4 := fourth (width R S m)
  have W4non : 0≤W4 := fourth_nonneg _
  have N0 : (0:Int)≤N := by omega
  have mom : 3750*selectedFourth m cols≤821*(R:Int)*(S:Int)*W4 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (selected_le_rectangle m cols inj) (by decide)) (rectangular_width_bound R S m hR hS hSm)
  refine Int.le_of_mul_le_mul_left ?_ (show (0:Int)<750 by decide)
  calc
    _ = 100*(3750*selectedFourth m cols) := by grind only
    _ ≤ 100*(821*(R:Int)*(S:Int)*W4) :=
      Int.mul_le_mul_of_nonneg_left mom (by decide)
    _ = 821*((100*(R:Int)*(S:Int))*W4) := by grind only
    _ ≤ 821*((103*(N:Int))*W4) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right density W4non) (by decide)
    _ = 84563*((N:Int)*W4) := by grind only
    _ ≤ 84750*((N:Int)*W4) :=
      Int.mul_le_mul_of_nonneg_right (show (84563:Int)≤84750 by decide) (Int.mul_nonneg N0 W4non)
    _ = 750*(113*(N:Int)*fourth (width R S m)) := by dsimp only [W4]; grind only

#print axioms selected_le_rectangle
#print axioms actual_cols_normalized_fourth

end CubicSelectedFourthMoment

namespace Cubic750CenteredRows
open CubicMoment675Recurrence

theorem translated_center_sum (n : Nat) (A : Int) :
    ((List.range n).map (fun i=>A+center n i)).sum=(n:Int)*A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have he : A+center (n+1) 0=A-(n:Int) := by
      simp only [center,Int.natCast_succ,Int.natCast_zero] <;> grind only
    have hs (i : Nat) : A+center (n+1) i.succ=(A+1)+center n i := by
      simp only [center,Int.natCast_succ] <;> grind only
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,he,hs,ih,Int.natCast_succ]
    grind only

theorem centered_sum (n : Nat) : ((List.range n).map (center n)).sum=0 := by
  simpa only [Int.zero_add,Int.mul_zero] using translated_center_sum n 0

theorem centered_second_bound (n : Nat) (hn : 11100<n) :
    5000*((List.range n).map (fun i=>center n i*center n i)).sum
      ≤1668*(n:Int)*((n:Int)-1)*((n:Int)-1) := by
  let X := ((List.range n).map (fun i=>center n i*center n i)).sum
  have n1 : (11100:Int)<(n:Int) := by omega
  have n0 : (0:Int)≤n := by omega
  have r0 : (0:Int)≤(n:Int)-1 := by omega
  have w : (5000:Int)*((n:Int)+1)≤5004*((n:Int)-1) := by omega
  have phase := Int.mul_le_mul_of_nonneg_left w (Int.mul_nonneg n0 r0)
  have sx : 3*X=(n:Int)*((n:Int)*(n:Int)-1) := by
    simpa only [X,Int.zero_add,Int.mul_zero] using translated_centered_squares n 0
  change 5000*X≤1668*(n:Int)*((n:Int)-1)*((n:Int)-1)
  refine Int.le_of_mul_le_mul_left ?_ (show (0:Int)<3 by decide)
  calc
    _ = 5000*(3*X) := by grind only
    _ = ((n:Int)*((n:Int)-1))*(5000*((n:Int)+1)) := by rw [sx]; grind only
    _ ≤ _ := phase
    _ = 3*(1668*(n:Int)*((n:Int)-1)*((n:Int)-1)) := by grind only

#print axioms translated_center_sum
#print axioms centered_sum
#print axioms centered_second_bound

end Cubic750CenteredRows


namespace Cubic645ColumnMoment

open CubicMoment675ActualColumns CubicMoment675Full

theorem compare_full_rect_coefficients_645 (R S m : Int)
    (hR : 43≤R) (hS : 1≤S) (hSm : S≤m) :
    42*(m*m*(R*R-1)+(S*S-1))≤
      44*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤m := by omega
  have A0 : 0≤A := Int.mul_nonneg (by omega) m0
  have B0 : 0≤B := by unfold B; omega
  have ab : B≤A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤(m*m)*((R-1)*(2*R-86)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤(S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤84*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤B*(88*A-82*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      44*(A+B)*(A+B)-42*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-86))+84*((S-1)*(S-2))+B*(88*A-82*B) := by
    unfold A B
    grind only
  change 42*(m*m*(R*R-1)+(S*S-1))≤44*(A+B)*(A+B)
  omega

theorem bound_selected_with_rect_identity_645 (R S m full selected : Int)
    (hR : 43≤R) (hS : 1≤S) (hSm : S≤m) (hsel : selected≤full)
    (hfull : 3*full=R*S*(m*m*(R*R-1)+(S*S-1))) :
    126*selected≤44*R*S*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  have t := compare_full_rect_coefficients_645 R S m hR hS hSm
  have h := Int.mul_le_mul_of_nonneg_left t (Int.mul_nonneg (by omega) (by omega) : 0≤R*S)
  have e : 126*full=(R*S)*(42*(m*m*(R*R-1)+(S*S-1))) := by grind only
  calc
    _ ≤ 126*full := by omega
    _ = _ := e
    _ ≤ (R*S)*(44*((R-1)*m+(S-1))*((R-1)*m+(S-1))) := h
    _ = _ := by grind only

private theorem sum_grid_filter (rs ws : List Nat) (choose : Nat→Nat→Bool) (f : Nat×Nat→Int) :
    (((gridPairs rs ws).filter (fun p=>choose p.1 p.2)).map f).sum =
      (rs.map (fun r=>((ws.filter (choose r)).map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w))++gridPairs rs ws).filter
        (fun p=>choose p.1 p.2)).map f).sum=_
    simp only [List.filter_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.filter_map,List.map_map,Function.comp_def,ih]

theorem actual_injective_cols_moment_645 {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 43≤R) (hS : 1≤S) (hSm : S≤m) :
    126*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤
      44*(R:Int)*(S:Int)*(((R:Int)-1)*(m:Int)+((S:Int)-1))*
        (((R:Int)-1)*(m:Int)+((S:Int)-1)) := by
  let choose (r w : Nat) := (actualCols cols).contains (r,w)
  have p := actual_cols_perm_filter cols inj
  have sum := sum_perm_for_moments (p.map (momentValue R S m))
  change (((actualCols cols).map (momentValue R S m)).sum) =
      (((gridPairs (List.range R) (List.range S)).filter (fun q=>choose q.1 q.2)).map
        (momentValue R S m)).sum at sum
  rw [sum_grid_filter] at sum
  have e : ((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum =
      selectedRectMoment R S m choose := by
    simpa only [actualCols,List.map_map,Function.comp_def,selectedRectMoment,momentValue] using sum
  rw [e]
  exact bound_selected_with_rect_identity_645 (R:Int) (S:Int) (m:Int)
    (CubicMoment675Full.rectMoment R S m) (selectedRectMoment R S m choose)
    (by omega) (by omega) (by omega)
    (CubicMoment675Full.selected_rect_moment_le R S m choose)
    (CubicMoment675Full.exact_rect_moment R S m)


def W (R S m : Nat) : Int := ((R:Int)-1)*(m:Int)+((S:Int)-1)

theorem normalized_column_penalty_645 {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hN : 0<N) (hR : 43≤R) (hS : 1≤S) (hSm : S≤m)
    (density : (100000000:Int)*(R:Int)*(S:Int)<102858837*(N:Int)) :
    279*1000000*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum <
      2004278*50*(N:Int)*(W R S m)^2 := by
  let U := (List.finRange N).map (fun i=>momentValue R S m (valCol cols i))
  let X := (W R S m)^2
  let D := (N:Int)*X
  have w2 : X = W R S m*W R S m := by
    unfold X
    rw [Int.pow_succ (W R S m) 1,Int.pow_one]
  have xp : 0<X := by
    have h0 : (0:Int)<(R:Int)-1 := by omega
    have h1 : (0:Int)<(m:Int) := by omega
    have h2 := Int.mul_pos h0 h1
    have hw : 0<W R S m := by unfold W; omega
    have p := Int.mul_pos hw hw
    rwa [w2]
  have dp : 0<D := Int.mul_pos (by omega) xp
  have h := actual_injective_cols_moment_645 m cols inj hR hS hSm
  change 126*U.sum≤44*(R:Int)*(S:Int)*W R S m*W R S m at h
  have hm : 126*U.sum≤44*(R:Int)*(S:Int)*X := by
    rw [w2]
    calc
      _ ≤ 44*(R:Int)*(S:Int)*W R S m*W R S m := h
      _ = _ := by grind only
  have c1 : (126*100000000:Int)*(279*1000000*U.sum)≤
      (279*1000000*44*X)*(100000000*(R:Int)*(S:Int)) := by
    calc
      _ = (100000000*279*1000000:Int)*(126*U.sum) := by grind only
      _ ≤ (100000000*279*1000000:Int)*(44*(R:Int)*(S:Int)*X) :=
        Int.mul_le_mul_of_nonneg_left hm (by decide)
      _ = _ := by grind only
  have c2 : (279*1000000*44*X)*(100000000*(R:Int)*(S:Int))<
      (279*1000000*44*102858837)*D := by
    have p : 0<279*1000000*44*X := Int.mul_pos (by decide) xp
    calc
      _ < (279*1000000*44*X)*(102858837*(N:Int)) := Int.mul_lt_mul_of_pos_left density p
      _ = _ := by dsimp [D]; grind only
  have c3 : (279*1000000*44*102858837)*D <
      (126*100000000)*(2004278*50*(N:Int)*(W R S m)^2) := by
    have hf : (279*1000000*44*102858837:Int)<126*100000000*2004278*50 := by decide +kernel
    calc
      _ < (126*100000000*2004278*50)*D := Int.mul_lt_mul_of_pos_right hf dp
      _ = _ := by dsimp [D,X]; grind only
  have z := Int.lt_trans (Int.lt_of_le_of_lt c1 c2) c3
  exact Int.lt_of_mul_lt_mul_left z (by decide)

#print axioms compare_full_rect_coefficients_645
#print axioms bound_selected_with_rect_identity_645
#print axioms actual_injective_cols_moment_645
#print axioms normalized_column_penalty_645

end Cubic645ColumnMoment
