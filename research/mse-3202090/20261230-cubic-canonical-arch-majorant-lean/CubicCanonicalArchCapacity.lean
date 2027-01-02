
namespace CubicCanonicalArchCapacity

open Lean.Grind Std CubicLaurentWindow CubicPermutationWindow CubicCapacity

def rowDegree {K L : Nat} (i : Fin (K*L)) : Nat := i.val/L
def rowPhase {K L : Nat} (i : Fin (K*L)) : Nat := i.val%L

theorem canonical_rows {K L : Nat} (hL : 0<L) :
    (rowPairs (rowDegree (K:=K) (L:=L)) rowPhase).Perm (rect K L) := by
  have ri : Function.Injective (fun i : Fin (K*L)=>(rowDegree i,rowPhase i)) := by
    intro i j e
    have d := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    have a := Nat.mod_add_div i.val L
    have b := Nat.mod_add_div j.val L
    change i.val/L=j.val/L at d
    change i.val%L=j.val%L at m
    rw [d,m,b] at a
    exact Fin.ext a.symm
  exact row_full_rect rowDegree rowPhase rfl ri
    (fun i => (Nat.div_lt_iff_lt_mul hL).mpr i.isLt) (fun i => Nat.mod_lt _ hL)

theorem swap_grid_nodup {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S)
    (hc : Function.Injective cols) (wIsSecond : Bool) :
    (colPairs (fun j=>if wIsSecond then (cols j).1.val else (cols j).2.val)
      (fun j=>if wIsSecond then (cols j).2.val else (cols j).1.val)).Nodup := by
  cases wIsSecond
  · apply pair_list_nodup
    intro i j e
    exact hc (Prod.ext (Fin.ext (congrArg Prod.snd e)) (Fin.ext (congrArg Prod.fst e)))
  · apply pair_list_nodup
    intro i j e
    exact hc (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))

theorem signed_square_nat_abs (d : Int) : (d.natAbs:Int)^2=d^2 := by
  rcases Int.natAbs_eq d with h|h
  · rw [←h]
  · have e : d^2=(-((d.natAbs:Int)))^2 := congrArg (fun z:Int=>z^2) h
    rw [e]
    grind only

theorem column_capacity_coordinate {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S)
    (hc : Function.Injective cols) (p : SignedPermutation (K*L))
    (a b : Nat) (ha : 0<a) (hb : 0<b) (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int))) :
    b*(doubledCenter L rowPhase (fun j=>(cols j).1.val) p).natAbs < a*(K*L)*L*R ∧
    b*(doubledCenter L rowPhase (fun j=>(cols j).2.val) p).natAbs < a*(K*L)*L*S := by
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  have rows := canonical_rows (K:=K) hL
  have sndPart {U V : Nat} (r w : Fin (K*L)→Nat) (hU : 0<U) (hV : 0<V)
      (h : (b:Int)^2*((U:Int)*(V:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
      (nd : (colPairs r w).Nodup) (hr : ∀ i,r i<U) (hw : ∀ i,w i<V) :
      b*(doubledCenter L rowPhase w p).natAbs < a*(K*L)*L*V := by
    let d := doubledCenter L rowPhase w p
    have cs := exact_laurent_centered_capacity rowDegree rowPhase r w p rows nd
      (pair_list_subset_rect r w U V hr hw)
    have hsq : 36*(d.natAbs:Int)^2≤((K:Int)*(L:Int))*((L:Int)^2-1)*(U:Int)*(V:Int)*((V:Int)^2-1) := by
      rw [signed_square_nat_abs d]
      unfold rowVal colVal at cs
      have e : ((K:Int)*(L:Int))*((L:Int)^2-1)*(U:Int)*(V:Int)*((V:Int)^2-1)=
          ((K:Int)*(L:Int)*((L:Int)^2-1))*((U:Int)*(V:Int)*((V:Int)^2-1)) := by grind only
      rw [e]
      exact cs
    have T := capacity_ratio_bound (d.natAbs:Int) ((K:Int)*(L:Int)) (L:Int) U V a b (by omega)
      (Int.mul_pos (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) hsq h
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul] using T
  have shapeSwap : (b:Int)^2*((S:Int)*(R:Int))<36*(a:Int)^2*((K:Int)*(L:Int)) := by
    rwa [Int.mul_comm (S:Int) (R:Int)]
  exact ⟨sndPart w r hS hR shapeSwap (swap_grid_nodup cols hc false)
      (fun j=>(cols j).2.isLt) (fun j=>(cols j).1.isLt),
    sndPart r w hR hS shape (swap_grid_nodup cols hc true)
      (fun j=>(cols j).1.isLt) (fun j=>(cols j).2.isLt)⟩

theorem rect_sum_first (K L : Nat) :
    island (rect K L) (fun p=>(p.1:Int))=(L:Int)*island (List.range K) (fun k=>(k:Int)) := by
  have H (s : List Nat) :
      island (s.flatMap (fun k=>(List.range L).map (fun j=>(k,j)))) (fun p=>(p.1:Int)) =
      (L:Int)*island s (fun k=>(k:Int)) := by
    induction s with
    | nil => simp [island]
    | cons k s ih =>
      unfold island at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append_int,ih]
      simp only [List.map_map,Function.comp_def,List.map_cons,List.sum_cons]
      have e := island_const (List.range L) (k:Int)
      simp only [island,List.length_range] at e
      rw [e,Int.mul_add]
  exact H (List.range K)

theorem twice_range_index_sum (K : Nat) :
    2*island (List.range K) (fun k=>(k:Int))=(K:Int)*((K:Int)-1) := by
  induction K with
  | zero => decide
  | succ K ih =>
    unfold island at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append_int]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
      Int.natCast_add,Int.natCast_one]
    grind only

theorem canonical_total_degree {K L : Nat} (hK : 0<K) (hL : 0<L) :
    2*((List.finRange (K*L)).map (rowDegree (K:=K) (L:=L))).sum=(K-1)*(K*L) := by
  let z := ((List.finRange (K*L)).map (rowDegree (K:=K) (L:=L))).sum
  have e : (z:Int)=(L:Int)*island (List.range K) (fun k=>(k:Int)) := by
    dsimp only [z]
    rw [int_cast_nat_sum,List.map_map]
    have h := (island_perm (fun (q : Nat×Nat)=>(q.1:Int)) (canonical_rows (K:=K) hL)).trans
      (rect_sum_first K L)
    simpa only [island,rowPairs,List.map_map,Function.comp_def] using h
  have fact := twice_range_index_sum K
  have f : 2*(z:Int)=((K:Int)-1)*((K:Int)*(L:Int)) := by rw [e]; grind only
  have hcast : ((2*z:Nat):Int)=(((K-1)*(K*L):Nat):Int) := by
    simp only [Int.natCast_mul]
    change 2*(z:Int)=((K-1:Nat):Int)*((K:Int)*(L:Int))
    rw [Int.ofNat_sub (by omega : 1≤K)]
    exact f
  exact Int.ofNat.inj hcast

#print axioms canonical_rows
#print axioms swap_grid_nodup
#print axioms signed_square_nat_abs
#print axioms column_capacity_coordinate
#print axioms rect_sum_first
#print axioms twice_range_index_sum
#print axioms canonical_total_degree

end CubicCanonicalArchCapacity
