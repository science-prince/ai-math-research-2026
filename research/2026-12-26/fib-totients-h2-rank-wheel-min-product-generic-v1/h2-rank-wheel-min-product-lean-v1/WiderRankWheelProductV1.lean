import WiderH2AdaptiveDevCore

namespace WiderRankWheelProductV1
open scoped BigOperators

private theorem subset_left (T Q : Finset ℕ) : T ∩ Q ⊆ T := by
  intro p hp
  exact (Finset.mem_inter.mp hp).1

private theorem subset_right (T Q : Finset ℕ) : T ∩ Q ⊆ Q := by
  intro p hp
  exact (Finset.mem_inter.mp hp).2

private theorem outside_lower {T Q : Finset ℕ} {c : ℕ}
    (covered : ∀ p ∈ T, p < c → p ∈ Q) :
    ∀ p ∈ T \ (T ∩ Q), c ≤ p := by
  intro p hp
  obtain ⟨ht,hnot⟩ := Finset.mem_sdiff.mp hp
  by_contra hh
  exact hnot (Finset.mem_inter.mpr ⟨ht,covered p ht (Nat.lt_of_not_ge hh)⟩)

private theorem missing_upper {T Q : Finset ℕ} {c : ℕ}
    (candidate_upper : ∀ q ∈ Q, q ≤ c) :
    ∀ q ∈ Q \ (T ∩ Q), q ≤ c := by
  intro q hq
  exact candidate_upper q (Finset.mem_sdiff.mp hq).1

/-- A prefix product and one boundary term bound the number of outside factors. -/
theorem outside_card_le_missing {T Q : Finset ℕ} {c F : ℕ}
    (hc : 1 ≤ c) (hf : 0 < F)
    (covered : ∀ p ∈ T, p < c → p ∈ Q)
    (candidate_upper : ∀ q ∈ Q, q ≤ c)
    (hdiv : (∏ p ∈ T, p) ∣ F)
    (ceiling : F < c * ∏ q ∈ Q, q) :
    (T \ (T ∩ Q)).card ≤ (Q \ (T ∩ Q)).card := by
  let C := T ∩ Q
  let X := Q \ C
  let Y := T \ C
  change Y.card ≤ X.card
  have hCX : C ⊆ Q := subset_right T Q
  have hCY : C ⊆ T := subset_left T Q
  have ex : (∏ q ∈ X, q) * (∏ p ∈ C, p) = ∏ q ∈ Q, q := Finset.prod_sdiff hCX
  have ey : (∏ p ∈ Y, p) * (∏ p ∈ C, p) = ∏ p ∈ T, p := Finset.prod_sdiff hCY
  have hX : (∏ q ∈ X, q) ≤ c ^ X.card := by
    calc
      _ ≤ ∏ _ ∈ X, c := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (missing_upper candidate_upper)
      _ = _ := by simp
  have hY : c ^ Y.card ≤ ∏ p ∈ Y, p := by
    calc
      _ = ∏ _ ∈ Y, c := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (outside_lower covered)
  by_contra hn
  have hi : X.card + 1 ≤ Y.card := by omega
  have hprod : c * (∏ q ∈ X, q) ≤ ∏ p ∈ Y, p := by
    calc
      _ ≤ c * c ^ X.card := Nat.mul_le_mul_left _ hX
      _ = c ^ (X.card+1) := by simp [pow_succ,mul_comm]
      _ ≤ c ^ Y.card := pow_le_pow_right₀ hc hi
      _ ≤ _ := hY
  have hbig : c * (∏ q ∈ Q, q) ≤ ∏ p ∈ T, p := by
    rw [← ex, ← ey, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hprod
  exact (not_le_of_gt ceiling) (hbig.trans (Nat.le_of_dvd hf hdiv))

def eulerWeight (q : ℕ) : ℚ := 1 - ((q : ℚ)⁻¹)

theorem eulerWeight_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    eulerWeight a ≤ eulerWeight b := by
  have h0 : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have h1 : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  unfold eulerWeight
  exact sub_le_sub_left (inv_anti₀ h0 h1) 1

theorem eulerWeight_nonneg {a : ℕ} (ha : 1 ≤ a) : 0 ≤ eulerWeight a := by
  simpa [eulerWeight] using (eulerWeight_mono (a:=1) (b:=a) (by decide) ha)

theorem eulerWeight_le_one (a : ℕ) : eulerWeight a ≤ 1 := by
  unfold eulerWeight
  exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The actual Euler tail dominates a finite covering prefix once its outside count
    is no larger than the number of missing low candidates. -/
theorem tail_euler_from_card {T Q : Finset ℕ} {c : ℕ}
    (hc : 1 ≤ c)
    (covered : ∀ p ∈ T, p < c → p ∈ Q)
    (candidate_upper : ∀ q ∈ Q, q ≤ c)
    (hQpos : ∀ q ∈ Q, 1 ≤ q)
    (count : (T \ (T ∩ Q)).card ≤ (Q \ (T ∩ Q)).card) :
    (∏ q ∈ Q, eulerWeight q) ≤ ∏ p ∈ T, eulerWeight p := by
  let C := T ∩ Q
  let X := Q \ C
  let Y := T \ C
  have hCX : C ⊆ Q := subset_right T Q
  have hCY : C ⊆ T := subset_left T Q
  have ex : (∏ q ∈ X, eulerWeight q) * (∏ p ∈ C, eulerWeight p) =
      ∏ q ∈ Q, eulerWeight q := Finset.prod_sdiff hCX
  have ey : (∏ p ∈ Y, eulerWeight p) * (∏ p ∈ C, eulerWeight p) =
      ∏ p ∈ T, eulerWeight p := Finset.prod_sdiff hCY
  have hX : (∏ q ∈ X, eulerWeight q) ≤ eulerWeight c ^ X.card := by
    calc
      _ ≤ ∏ _ ∈ X, eulerWeight c := by
        apply Finset.prod_le_prod
        · intro q hq
          exact eulerWeight_nonneg (hQpos q (Finset.mem_sdiff.mp hq).1)
        · intro q hq
          exact eulerWeight_mono (hQpos q (Finset.mem_sdiff.mp hq).1) (missing_upper candidate_upper q hq)
      _ = _ := by simp
  have hY : eulerWeight c ^ Y.card ≤ ∏ p ∈ Y, eulerWeight p := by
    calc
      _ = ∏ _ ∈ Y, eulerWeight c := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro p hp
          exact eulerWeight_nonneg hc
        · intro p hp
          exact eulerWeight_mono hc (outside_lower covered p hp)
  have hmiddle : eulerWeight c ^ X.card ≤ eulerWeight c ^ Y.card :=
    pow_le_pow_of_le_one (eulerWeight_nonneg hc) (eulerWeight_le_one c) count
  rw [← ex, ← ey]
  exact mul_le_mul_of_nonneg_right (hX.trans (hmiddle.trans hY))
    (Finset.prod_nonneg fun q hq => eulerWeight_nonneg (hQpos q (hCX hq)))

/-- End-to-end prefix domination under a product budget; no sorting operations or
    prime-specific facts are required by this part of the certificate. -/
theorem tail_euler_from_product {T Q : Finset ℕ} {c F : ℕ}
    (hc : 1 ≤ c) (hf : 0 < F)
    (covered : ∀ p ∈ T, p < c → p ∈ Q)
    (candidate_upper : ∀ q ∈ Q, q ≤ c)
    (hQpos : ∀ q ∈ Q, 1 ≤ q)
    (hdiv : (∏ p ∈ T, p) ∣ F)
    (ceiling : F < c * ∏ q ∈ Q, q) :
    (∏ q ∈ Q, eulerWeight q) ≤ ∏ p ∈ T, eulerWeight p :=
  tail_euler_from_card hc covered candidate_upper hQpos
    (outside_card_le_missing hc hf covered candidate_upper hdiv ceiling)

#print axioms outside_card_le_missing
#print axioms eulerWeight_mono
#print axioms eulerWeight_nonneg
#print axioms eulerWeight_le_one
#print axioms tail_euler_from_card
#print axioms tail_euler_from_product
end WiderRankWheelProductV1
