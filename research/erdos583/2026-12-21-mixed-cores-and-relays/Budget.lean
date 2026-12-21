import Std
set_option autoImplicit false
namespace MixedShores

def surcharge (N d : Nat) : Nat := if N ≤ 2 * (d - 1) then 1 else 0

theorem surcharge_le_one (N d : Nat) : surcharge N d ≤ 1 := by
  unfold surcharge
  split <;> omega

theorem surcharge_tail_zero (N d : Nat) (sizes : List Nat)
    (h : N ≤ 2 * (d - 1)) (hSize : d + sizes.sum ≤ N) (hN : 0 < N) :
    (sizes.map (surcharge N)).sum = 0 := by
  induction sizes with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.sum_cons] at hSize
    have ht : (rest.map (surcharge N)).sum = 0 := by
      apply ih
      omega
    have hx : ¬ N ≤ 2 * (x - 1) := by omega
    simp [ht, surcharge, hx]

theorem surcharge_sum_le_one (N : Nat) (sizes : List Nat)
    (hSize : sizes.sum ≤ N) (hN : 0 < N) : (sizes.map (surcharge N)).sum ≤ 1 := by
  induction sizes with
  | nil => simp
  | cons d rem ih =>
    simp only [List.sum_cons] at hSize
    by_cases hd : N ≤ 2 * (d - 1)
    · have hz := surcharge_tail_zero N d rem hd hSize hN
      simp [surcharge, hd, hz]
    · have hrem : (rem.map (surcharge N)).sum ≤ 1 := ih (by omega)
      simpa [surcharge, hd] using hrem

theorem local_budget (N d paths : Nat)
    (evenCore : d % 2 = 0 → 2 * paths ≤ d)
    (capDelete : d % 2 = 1 → 2 * paths ≤ d + 1)
    (bridgeDouble : d % 2 = 1 → 2 * (d - 1) < N → 2 * paths + 1 ≤ d) :
    2 * paths ≤ d + surcharge N d := by
  unfold surcharge
  split <;> rename_i bound
  · by_cases h : d % 2 = 0
    · have h2 := evenCore h; omega
    · exact capDelete (by omega)
  · by_cases h : d % 2 = 0
    · simpa using evenCore h
    · have h2 := bridgeDouble (by omega) (by omega)
      omega

theorem sum_local_bounds (N : Nat) (rows : List (Nat × Nat))
    (hp : ∀ r ∈ rows, 2 * r.2 ≤ r.1 + surcharge N r.1) :
    2 * (rows.map Prod.snd).sum ≤
      (rows.map Prod.fst).sum + ((rows.map Prod.fst).map (surcharge N)).sum := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    have a := hp head (by simp)
    have b := ih (fun r hr => hp r (List.mem_cons_of_mem head hr))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem final_even_budget (N m q H reducedSize reducedPaths returnedPairs full : Nat)
    (even : N % 2 = 0)
    (cover : reducedSize + 2 * returnedPairs + m = N + q)
    (load : 2 * reducedPaths ≤ reducedSize + 1)
    (glue : 2 * full + H + q = 2 * (reducedPaths + returnedPairs) + m) :
    2 * full ≤ N := by omega

theorem free_odd_gate (N outer : Nat)
    (small : 2 * outer + 2 ≤ N) : 2 * (outer + 1) ≤ N := by omega

theorem count_bridge_rows {A : Type} (left right : List A) (x y z : A) :
    (left ++ [x]).length + (y :: right).length =
      (left ++ z :: right).length + 1 := by simp; omega

def transfer (b : Nat → Nat) (x y : Nat) (v : Nat) : Nat :=
  if v = x then b v - 1 else if v = y then b v + 1 else b v

theorem relay_middle {b : Nat → Nat} {x y z : Nat}
    (hxy : x ≠ y) (hy : b y = 1) :
    (transfer b x y y) = 2 ∧ (transfer (transfer b x y) y z y) = 1 := by
  have hyx : y ≠ x := Ne.symm hxy
  simp [transfer,hyx,hy]

theorem relay_final {b : Nat → Nat} {x y z : Nat}
    (hx : b x = 1) (hz : b z = 1)
    (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    transfer (transfer b x y) y z x = 0 ∧ transfer (transfer b x y) y z z = 2 := by
  have hxy := Ne.symm hyx
  have hxz := Ne.symm hzx
  simp [transfer,hx,hz,hxy,hxz,hzx,hzy]

#print axioms surcharge_le_one
#print axioms surcharge_tail_zero
#print axioms surcharge_sum_le_one
#print axioms local_budget
#print axioms sum_local_bounds
#print axioms final_even_budget
#print axioms free_odd_gate
#print axioms count_bridge_rows
#print axioms relay_middle
#print axioms relay_final
end MixedShores
