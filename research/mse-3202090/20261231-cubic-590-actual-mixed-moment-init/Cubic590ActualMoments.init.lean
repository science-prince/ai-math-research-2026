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






end CubicMoment675ActualColumns


namespace CubicMoment675ActualColumns

theorem sum_perm_for_moments {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum=ys.sum := int_sum_of_perm h

end CubicMoment675ActualColumns


namespace Cubic590AbsoluteGrid

def absGrid (n j : Nat) : Nat :=
  (2*(j:Int)-((n:Int)-1)).natAbs
def absSum (n : Nat) : Nat :=
  ((List.range n).map (absGrid n)).sum

theorem translated_inner (n j : Nat) : absGrid (n+2) (j+1)=absGrid n j := by
  unfold absGrid
  congr 1
  omega

theorem left_endpoint (n : Nat) : absGrid (n+2) 0=n+1 := by
  change (2*((0:Nat):Int)-(((n+2:Nat):Int)-1)).natAbs=n+1
  rw [show 2*((0:Nat):Int)-(((n+2:Nat):Int)-1)=-((n+1:Nat):Int) by omega,Int.natAbs_neg]
  rfl

theorem right_endpoint (n : Nat) : absGrid (n+2) (n+1)=n+1 := by
  unfold absGrid
  rw [show 2*((n+1:Nat):Int)-(((n+2:Nat):Int)-1)=((n+1:Nat):Int) by omega]
  rfl

theorem absSum_step (n : Nat) : absSum (n+2)=absSum n+2*(n+1) := by
  unfold absSum
  rw [List.range_succ_eq_map (n:=n+1),List.range_succ (n:=n)]
  rw [List.map_cons,List.sum_cons,List.map_map,List.map_append,List.sum_append]
  have eq : (List.range n).map (absGrid (n+2) ∘ Nat.succ) =
            (List.range n).map (absGrid n) :=
    List.map_congr_left (fun j _ => translated_inner n j)
  rw [eq,left_endpoint]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Function.comp_def,right_endpoint]
  omega

theorem absSum_even (k : Nat) : 2*absSum (2*k)=(2*k)*(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,absSum_step]
    grind only

theorem absSum_odd (k : Nat) : 2*absSum (2*k+1)+1=(2*k+1)*(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,absSum_step]
    grind only

theorem exact_absolute_moment (n : Nat) : 2*absSum n+n%2=n*n := by
  let k := n/2
  have cases : n=2*k∨n=2*k+1 := by dsimp [k]; omega
  rcases cases with H|H
  · rw [H,show (2*k)%2=0 by omega,Nat.add_zero]
    exact absSum_even k
  · rw [H,show (2*k+1)%2=1 by omega]
    exact absSum_odd k

theorem absolute_moment_two_sided (n : Nat) :
    n*(n-1)≤2*absSum n ∧ 2*absSum n≤n*n := by
  have h := exact_absolute_moment n
  have u : 2*absSum n≤n*n := by omega
  refine ⟨?_,u⟩
  cases n with
  | zero => decide
  | succ n =>
    have q := Nat.mul_add (n+1) n 1
    rw [Nat.mul_one] at q
    change (n+1)*n≤2*absSum (n+1)
    omega

private theorem sum_replicate_parts (n a : Nat) : (List.replicate n a).sum=n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem replicate_factor (xs : List Nat) (times : Nat) :
    (xs.flatMap (List.replicate times)).sum=times*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sum_append,sum_replicate_parts,ih,
      List.sum_cons,Nat.mul_add]

theorem rectangular_absolute_moment (R S : Nat) :
    let X := (((List.range R).map (absGrid R)).flatMap (List.replicate S)).sum
    S*R*(R-1)≤2*X ∧ 2*X≤S*R*R := by
  dsimp
  rw [replicate_factor]
  change S*R*(R-1)≤2*(S*absSum R) ∧ 2*(S*absSum R)≤S*R*R
  have I := absolute_moment_two_sided R
  have left := Nat.mul_le_mul_left S I.1
  have right := Nat.mul_le_mul_left S I.2
  grind only

theorem mean_bound_numeric (R : Nat) (h : 35≤R) :
    68*R≤70*(R-1) := by omega









end Cubic590AbsoluteGrid

namespace Cubic590ActualMoments
open CubicMoment675ActualColumns CubicMoment675Full CubicMoment675Recurrence
open Cubic590AbsoluteGrid

def signedCoord (R S m : Nat) (p : Nat×Nat) : Int :=
  (m:Int)*center R p.1+center S p.2
def absoluteValue (R S m : Nat) (p : Nat×Nat) : Int :=
  ((signedCoord R S m p).natAbs:Int)
def width (R S m : Nat) : Int := ((R:Int)-1)*(m:Int)+((S:Int)-1)

private theorem absCenter (n j : Nat) : (center n j).natAbs=absGrid n j := by
  unfold center absGrid
  congr 1
  omega

theorem local_abs_le (R S m : Nat) (p : Nat×Nat) :
    absoluteValue R S m p≤(m:Int)*(absGrid R p.1:Int)+(absGrid S p.2:Int) := by
  have h := Int.natAbs_add_le ((m:Int)*center R p.1) (center S p.2)
  rw [Int.natAbs_mul,show ((m:Int)).natAbs=m by rfl,absCenter,absCenter] at h
  unfold absoluteValue signedCoord
  simpa only [Int.natCast_add,Int.natCast_mul] using Int.ofNat_le.mpr h

private theorem sum_le_by_point {I : Type} (f g : I→Int) (xs : List I) (h : ∀ i, f i≤g i) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simpa only [List.map_cons,List.sum_cons] using Int.add_le_add (h i) ih

private theorem filter_sum_le {I : Type} (f : I→Int) (g : I→Bool) (xs : List I)
    (h : ∀ i,0≤f i) : ((xs.filter g).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases H : g i
    · simp only [List.filter_cons,H,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons]
      have t := h i
      omega
    · simp only [List.filter_cons,H,if_true,List.map_cons,List.sum_cons]
      omega

theorem selected_le_full {N R S : Nat} (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) (f : Nat×Nat→Int) (h : ∀ i,0≤f i) :
    ((List.finRange N).map (fun j=>f (valCol cols j))).sum≤
      ((gridPairs (List.range R) (List.range S)).map f).sum := by
  have p := sum_perm_for_moments ((actual_cols_perm_filter cols inj).map f)
  rw [actualCols,List.map_map] at p
  change ((List.finRange N).map (fun j=>f (valCol cols j))).sum=_ at p
  rw [p]
  exact filter_sum_le f _ _ h

private theorem map_const_plus (xs : List Nat) (a : Int) (g : Nat→Int) :
    (xs.map (fun w=>a+g w)).sum=(xs.length:Int)*a+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

private theorem sum_rect_additive (rs ws : List Nat) (f g : Nat→Int) :
    ((gridPairs rs ws).map (fun p=> f p.1+g p.2)).sum=
      (ws.length:Int)*(rs.map f).sum+(rs.length:Int)*(ws.map g).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w))) ++ gridPairs rs ws).map
      (fun p=>f p.1+g p.2)).sum=(ws.length:Int)*((r::rs).map f).sum+
      (((r::rs).length:Nat):Int)*(ws.map g).sum
    rw [List.map_append,List.sum_append,List.map_map]
    change (ws.map (fun w=> f r+g w)).sum+_ = _
    rw [map_const_plus,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    grind only

private theorem map_nat_cast_sum (f : Nat→Nat) (xs : List Nat) :
    (xs.map (fun j=>(f j:Int))).sum=((xs.map f).sum:Int) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

private theorem map_mul_sum (a : Int) (f : Nat→Int) (xs : List Nat) :
    (xs.map (fun j=>a*f j)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem full_abs_sum_bound (R S m : Nat) :
    ((gridPairs (List.range R) (List.range S)).map (absoluteValue R S m)).sum≤
      (S:Int)*((m:Int)*(absSum R:Int))+(R:Int)*(absSum S:Int) := by
  have h := sum_le_by_point (absoluteValue R S m)
    (fun p=>(m:Int)*(absGrid R p.1:Int)+(absGrid S p.2:Int))
    (gridPairs (List.range R) (List.range S)) (local_abs_le R S m)
  rw [sum_rect_additive (List.range R) (List.range S)
    (fun i=>(m:Int)*(absGrid R i:Int)) (fun j=>(absGrid S j:Int)),
    List.length_range,List.length_range,map_mul_sum,map_nat_cast_sum,map_nat_cast_sum] at h
  exact h

private theorem twice_abs_int (n : Nat) : 2*(absSum n:Int)≤(n:Int)*n := by
  simpa only [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] using
    (Int.ofNat_le.mpr (absolute_moment_two_sided n).2)

theorem normalized_abs_int_bound {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 35≤R) (hS : 1≤S) :
    68*((List.finRange N).map (fun i=>absoluteValue R S m (valCol cols i))).sum≤
      (R:Int)*(S:Int)*(35*width R S m+33*((S:Int)-1)) := by
  have nR : 0≤(R:Int) := Int.natCast_nonneg _
  have nS : 0≤(S:Int) := Int.natCast_nonneg _
  have nm : 0≤(m:Int) := Int.natCast_nonneg _
  have sr : 34*(R:Int)≤35*((R:Int)-1) := by omega
  have lr := Int.mul_le_mul_of_nonneg_left sr nR
  have ar0 := Int.mul_le_mul_of_nonneg_left (twice_abs_int R) (by decide : (0:Int)≤34)
  have ar : 68*(absSum R:Int)≤35*(R:Int)*((R:Int)-1) := by grind only
  have lm := Int.mul_le_mul_of_nonneg_left ar (Int.mul_nonneg nS nm)
  have br := twice_abs_int S
  have bs : (absSum S:Int)≤(S:Int)*((S:Int)-1) := by
    by_cases s1 : S=1
    · subst S
      decide
    · have a : (S:Int)≤2*((S:Int)-1) := by omega
      have b := Int.mul_le_mul_of_nonneg_left a nS
      grind only
  have ls := Int.mul_le_mul_of_nonneg_left bs (Int.mul_nonneg (by decide : (0:Int)≤68) nR)
  have h := selected_le_full cols inj (absoluteValue R S m) (fun _=>Int.natCast_nonneg _)
  have full := full_abs_sum_bound R S m
  have F := Int.mul_le_mul_of_nonneg_left (Int.le_trans h full) (by decide : (0:Int)≤68)
  unfold width
  grind only

theorem compare_square_35 (R S m : Int) (hR : 35≤R) (hS : 1≤S) (hSm : S≤m) :
    34*(m*m*(R*R-1)+(S*S-1))≤
      36*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤m := by omega
  have B0 : 0≤B := by unfold B; omega
  have ab : B≤A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤(m*m)*((R-1)*(2*R-70)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤(S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤68*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤B*(72*A-66*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      36*(A+B)*(A+B)-34*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-70))+68*((S-1)*(S-2))+B*(72*A-66*B) := by
    unfold A B
    grind only
  change 34*(m*m*(R*R-1)+(S*S-1))≤36*(A+B)*(A+B)
  omega


private theorem sum_rect_general (rs ws : List Nat) (f : Nat×Nat→Int) :
    ((gridPairs rs ws).map f).sum=
      (rs.map (fun r=>(ws.map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w)))++gridPairs rs ws).map f).sum=_
    rw [List.map_append,List.sum_append,List.map_map,ih]
    simp only [List.map_cons,List.sum_cons,Function.comp_def]

theorem normalized_square_int_bound {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 35≤R) (hS : 1≤S) (hSm : S≤m) :
    102*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤
      36*(R:Int)*(S:Int)*(width R S m)^2 := by
  have t := compare_square_35 (R:Int) (S:Int) (m:Int) (by omega) (by omega) (by omega)
  have rs : 0≤(R:Int)*(S:Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have mult := Int.mul_le_mul_of_nonneg_left t rs
  have rect := exact_rect_moment R S m
  have sel := selected_le_full cols inj (momentValue R S m) (fun p=>by
    change 0≤signedCoord R S m p*signedCoord R S m p
    simpa only [Int.pow_succ,Int.pow_one,Int.pow_zero,Int.one_mul] using Int.sq_nonneg (signedCoord R S m p))
  rw [sum_rect_general] at sel
  change ((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤rectMoment R S m at sel
  calc
    _ ≤ 102*rectMoment R S m := Int.mul_le_mul_of_nonneg_left sel (by decide)
    _ = ((R:Int)*(S:Int))*(34*((m:Int)*(m:Int)*((R:Int)*(R:Int)-1)+((S:Int)*(S:Int)-1))) := by
      grind only
    _ ≤ ((R:Int)*(S:Int))*(36*((R:Int)-1)*(m:Int)*width R S m +
        36*((S:Int)-1)*width R S m) := by
      unfold width
      grind only
    _ = _ := by unfold width; grind only

theorem signed_coordinate_doubled_actual (R S m r w : Nat) :
    signedCoord R S m (r,w)=2*(((r*m+w:Nat):Int))-width R S m := by
  simp only [signedCoord,width,center,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul]
  grind only

theorem width_positive (R S m : Nat) (hr : 2≤R) (hs : 1≤S) (hm : 0<m) :
    0<width R S m := by
  have a : 0<((R:Int)-1)*(m:Int) := Int.mul_pos (by omega) (by omega)
  unfold width
  omega

#print axioms signed_coordinate_doubled_actual
#print axioms width_positive

#print axioms normalized_square_int_bound

#print axioms normalized_abs_int_bound
#print axioms compare_square_35

end Cubic590ActualMoments
