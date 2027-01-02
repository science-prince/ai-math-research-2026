import Cubic645MomentBase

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
