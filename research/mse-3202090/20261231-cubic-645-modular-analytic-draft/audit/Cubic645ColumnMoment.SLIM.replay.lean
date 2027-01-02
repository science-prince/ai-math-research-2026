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


namespace CubicMoment675ActualColumns

theorem sum_perm_for_moments {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum=ys.sum := int_sum_of_perm h

end CubicMoment675ActualColumns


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


def signedCoord (R S m : Nat) (p : Nat×Nat) : Int :=
  (m:Int)*CubicMoment675Recurrence.center R p.1+CubicMoment675Recurrence.center S p.2

theorem moment_eq_coordinate_square (R S m : Nat) (p : Nat×Nat) :
    momentValue R S m p=signedCoord R S m p*signedCoord R S m p := rfl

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
#print axioms moment_eq_coordinate_square

end Cubic645ColumnMoment
