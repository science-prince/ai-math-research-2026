import WiderRankWheelProductV1

namespace WiderUnsignedEulerLossV3
open scoped BigOperators
open WiderRankWheelProductV1

/- A product of factors in [0,1] loses at most the sum of the individual losses. -/
set_option maxHeartbeats 2000000 in
theorem productLoss {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i∈s,0≤w i) (h1 : ∀ i∈s,w i≤1) :
    1-(∏ i∈s,w i)≤∑ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hS0 : ∀ j∈s,0≤w j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have hS1 : ∀ j∈s,w j≤1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h0i := h0 i (Finset.mem_insert_self _ _)
    have h1i := h1 i (Finset.mem_insert_self _ _)
    let R : ℚ := ∑ j ∈ s, (1-w j)
    have hsum : 0 ≤ R := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hS1 j hj))
    have hmono : w i * R ≤ R := mul_le_of_le_one_left hsum h1i
    have ihv : 1-(∏ j∈s,w j) ≤ R := ih hS0 hS1
    calc
      _ = (1-w i)+w i*(1-(∏ j∈s,w j)) := by ring
      _ ≤ (1-w i)+w i*R := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ihv h0i)
      _ ≤ (1-w i)+R := add_le_add (le_refl _) hmono

set_option maxHeartbeats 2000000 in
theorem powerLoss {w : ℚ} (h0 : 0≤w) (h1 : w≤1) (k : ℕ) :
    1-w^k≤(k:ℚ)*(1-w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hTail : (0:ℚ)≤(k:ℚ)*(1-w) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
    calc
      _ = (1-w)+w*(1-w^k) := by ring
      _ ≤ (1-w)+w*((k:ℚ)*(1-w)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih h0)
      _ ≤ (1-w)+(k:ℚ)*(1-w) :=
        add_le_add (le_refl _) (mul_le_of_le_one_left hTail h1)
      _ = _ := by ring

theorem eulerPowerLoss {C : ℕ} (hC : 1≤C) (k : ℕ) :
    1-eulerWeight C^k ≤ (k:ℚ)/(C:ℚ) := by
  calc
    _ ≤ (k:ℚ)*(1-eulerWeight C) :=
      powerLoss (eulerWeight_nonneg hC) (eulerWeight_le_one C) k
    _ = _ := by rw [eulerWeight,sub_sub_cancel,div_eq_mul_inv]

theorem safeRoundUp {c d k u : ℕ} (hc : 0<c) (hd : 0<d) (h : k*d≤u*c) :
    (k:ℚ)/(c:ℚ) ≤ (u:ℚ)/(d:ℚ) := by
  apply (div_le_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hd)).mpr
  exact_mod_cast h

/- The many Euler weights may be bounded using one common small denominator. -/
set_option maxHeartbeats 2000000 in
theorem commonDenominator {ι : Type*} (s : Finset ι) (C k u : ι → ℕ) (d : ℕ)
    (hC : ∀ i∈s,1≤C i) (hd : 0<d) (hRound : ∀ i∈s,k i*d≤u i*C i) :
    (1-(∑ i∈s,(u i:ℚ))/(d:ℚ))≤∏ i∈s,eulerWeight (C i)^(k i) := by
  let W : ι → ℚ := fun i => eulerWeight (C i)^(k i)
  have h0 (i : ι) (hi : i∈s) : 0≤W i := pow_nonneg (eulerWeight_nonneg (hC i hi)) _
  have h1 (i : ι) (hi : i∈s) : W i≤1 := by
    dsimp only [W]
    simpa only [pow_zero] using
      (pow_le_pow_of_le_one (eulerWeight_nonneg (hC i hi)) (eulerWeight_le_one (C i))
        (Nat.zero_le (k i)))
  have a : 1-(∏ i∈s,W i) ≤ (∑ i∈s,(1-W i)) := productLoss s W h0 h1
  have b : (∑ i∈s,(1-W i)) ≤ (∑ i∈s,((u i:ℚ)/(d:ℚ))) := by
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [W]
    exact (eulerPowerLoss (hC i hi) (k i)).trans
      (safeRoundUp (by have := hC i hi; omega) hd (hRound i hi))
  have combined := a.trans b
  have hDiv : (∑ i∈s,(u i:ℚ))/(d:ℚ) = (∑ i∈s,((u i:ℚ)/(d:ℚ))) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [← hDiv] at combined
  exact sub_le_comm.mp combined

#print axioms productLoss
#print axioms powerLoss
#print axioms eulerPowerLoss
#print axioms safeRoundUp
#print axioms commonDenominator
end WiderUnsignedEulerLossV3
