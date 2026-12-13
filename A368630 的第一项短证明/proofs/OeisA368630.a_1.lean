import FormalConjectures.OEIS.«368630»

open PowerSeries Finset OeisA368630

def P (F : ℚ⟦X⟧) (n : ℕ) := (n.factorial : ℚ) * coeff n F ∈ (Int.castRingHom ℚ).range

lemma fc {k n : ℕ} (h : k ≤ n) :
    (n.factorial : ℚ) = n.choose k * k.factorial * (n - k).factorial := by
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm

lemma cs (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) = ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  classical
  rw [coeff_subst' (.of_constantCoeff_zero' (by simp)),
    finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk => by
      by_contra h
      exact hk (by simp [mul_pow, coeff_X_pow_mul', show ¬k ≤ n by simp at h; omega])]
  exact sum_congr rfl fun k hk => by
    simp [mul_pow, coeff_X_pow_mul', show k ≤ n by simp at hk; omega, smul_eq_mul]

lemma cp {F G : ℚ⟦X⟧} {n : ℕ} (h : ∀ k ≤ n, coeff k F = coeff k G) (m : ℕ) :
    coeff n (F ^ m) = coeff n (G ^ m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [pow_succ, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih (fun k hk => h k (by omega)), h p.2 (by omega)]

lemma ce {F G : ℚ⟦X⟧} {n : ℕ} (h : ∀ k < n, coeff k F = coeff k G) :
    coeff n ((exp ℚ).subst (X * F)) = coeff n ((exp ℚ).subst (X * G)) := by
  rw [cs, cs]
  refine sum_congr rfl fun k hk => ?_
  rcases k with _ | k
  · rfl
  · rw [cp (fun i hi => h i (by simp at hk; omega))]

noncomputable def β (n : ℕ) : ℚ :=
  let B : ℚ⟦X⟧ := mk fun k => if _h : k < n then β k else 0
  coeff n (PowerSeries.subst (X * B ^ 2) (PowerSeries.subst (X * B ^ 3) (exp ℚ)))
termination_by n

lemma pm {F G : ℚ⟦X⟧} {n : ℕ} (hF : ∀ k ≤ n, P F k) (hG : ∀ k ≤ n, P G k) : P (F * G) n := by
  rw [P, coeff_mul, mul_sum]
  refine sum_mem fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have hf := fc (show p.1 ≤ n by omega)
  rw [show n - p.1 = p.2 by omega] at hf
  rw [show (n.factorial : ℚ) * (coeff p.1 F * coeff p.2 G) =
      (n.choose p.1 : ℚ) * (p.1.factorial * coeff p.1 F) * (p.2.factorial * coeff p.2 G) by
    rw [hf]; ring]
  exact mul_mem (mul_mem ⟨n.choose p.1, by simp⟩ (hF p.1 (by omega))) (hG p.2 (by omega))

lemma pp {F : ℚ⟦X⟧} {n : ℕ} (hF : ∀ k ≤ n, P F k) (m : ℕ) : P (F ^ m) n := by
  induction m generalizing n with
  | zero => cases n <;> simp [P, one_mem, zero_mem]
  | succ m ih => rw [pow_succ]; exact pm (fun k hk => ih (fun i hi => hF i (by omega))) hF

lemma pe {F : ℚ⟦X⟧} {n : ℕ} (hF : ∀ k < n, P F k) : P ((exp ℚ).subst (X * F)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [P, cs, coeff_exp, one_mem]
    · have hd : derivative ℚ ((exp ℚ).subst (X * F)) =
          (exp ℚ).subst (X * F) * derivative ℚ (X * F) := by
        rw [derivative_subst (.of_constantCoeff_zero' (by simp)), derivative_exp]
      rw [P, show ((n + 1).factorial : ℚ) * coeff (n + 1) ((exp ℚ).subst (X * F)) =
          (n.factorial : ℚ) * coeff n ((exp ℚ).subst (X * F) * derivative ℚ (X * F)) by
        rw [← hd, coeff_derivative, Nat.factorial_succ]; push_cast; ring]
      refine pm (fun k hk => ih k (by omega) fun j hj => hF j (by omega)) fun k hk => ?_
      rw [P, show (k.factorial : ℚ) * coeff k (derivative ℚ (X * F)) =
          ((k + 1 : ℕ) : ℚ) * (k.factorial * coeff k F) by
        rw [coeff_derivative, coeff_succ_X_mul]; push_cast; ring]
      exact mul_mem ⟨k + 1, by simp⟩ (hF k (by omega))

lemma ax {F B : ℚ⟦X⟧} (hB0 : B.constantCoeff = 1) (hB : B = F.subst (X * B ^ 2))
    (hF : F = (exp ℚ).subst (X * B ^ 3)) :
    F.constantCoeff = 1 ∧ F.subst (X * F⁻¹ ^ 2) = (exp ℚ).subst (X * F) := by
  let H := X * B ^ 2
  have hH0 : H.constantCoeff = 0 := by simp [H]
  have hH : HasSubst H := .of_constantCoeff_zero' hH0
  have hF0 : F.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff, hF, cs]; simp [coeff_exp]
  have hFu : F.constantCoeff ≠ 0 := by simp [hF0]
  let G := X * F⁻¹ ^ 2
  have hG : HasSubst G := .of_constantCoeff_zero' (by simp [G])
  have hi : B * F⁻¹.subst H = 1 := by
    rw [hB, ← subst_mul hH, PowerSeries.mul_inv_cancel F hFu, ← coe_substAlgHom hH, map_one]
  have hGH : G.subst H = X := by
    dsimp [G]; rw [subst_mul hH, subst_X hH, subst_pow hH]
    change (X * B ^ 2) * F⁻¹.subst H ^ 2 = X
    rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one]
  have hHG : H.subst G = X := by
    have hu : IsUnit (H.coeff 1) := by simp [H, hB0]
    let J := H.substInvOfIsUnit hu
    have hj := subst_substInvOfIsUnit_right H hH0 hu
    have hJ : HasSubst J := .substInvOfIsUnit H hu
    have he := congrArg (fun K : ℚ⟦X⟧ => K.subst J) hGH
    rw [subst_comp_subst_apply hH hJ, hj, X_subst, subst_X hJ] at he
    simpa only [he] using hj
  have hBG : B.subst G = F := by rw [hB, subst_comp_subst_apply hH hG, hHG, X_subst]
  refine ⟨hF0, ?_⟩
  have he := congrArg (fun K : ℚ⟦X⟧ => K.subst G) hF
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' (by simp)) hG,
    subst_mul hG, subst_X hG, subst_pow hG, hBG] at he
  rw [he]; congr 1; dsimp [G]
  rw [show X * F⁻¹ ^ 2 * F ^ 3 = X * (F⁻¹ * F) ^ 2 * F by ring,
    PowerSeries.inv_mul_cancel F hFu]; simp

theorem OMA.solution : type_of% @OeisA368630.a_1 := by
  let B : ℚ⟦X⟧ := mk β
  let F : ℚ⟦X⟧ := (exp ℚ).subst (X * B ^ 3)
  have hB : B = F.subst (X * B ^ 2) := by
    ext n; simp only [B, coeff_mk]; rw [β, cs, cs]
    refine sum_congr rfl fun k hk => ?_
    rcases k with _ | k
    · simp [F, cs, coeff_exp]
    · have hlt : ∀ j < n, coeff j (mk fun i => if _h : i < n then β i else 0) = coeff j B :=
        fun j hj => by simp [B, hj]
      rw [ce fun j hj => cp (fun i hi => hlt i (by simp at hk; omega)) 3,
        ← pow_mul, ← pow_mul, cp (fun i hi => hlt i (by simp at hk; omega))]
  have hB0 : B.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff, hB, cs]; simp [F, cs, coeff_exp]
  have hPB : ∀ n, P B n := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [P, hB, cs, mul_sum]
      refine sum_mem fun k hk => ?_
      rcases k with _ | k
      · cases n <;> simp [F, cs, coeff_exp, one_mem, zero_mem]
      · rw [show (n.factorial : ℚ) * (coeff (k + 1) F * coeff (n - (k + 1)) ((B ^ 2) ^ (k + 1))) =
            (n.choose (k + 1) : ℚ) * ((k + 1).factorial * coeff (k + 1) F) *
              ((n - (k + 1)).factorial * coeff (n - (k + 1)) (B ^ (2 * (k + 1)))) by
          rw [fc (show k + 1 ≤ n by simp at hk; omega), ← pow_mul]; ring]
        exact mul_mem (mul_mem ⟨n.choose (k + 1), by simp⟩
          (pe fun j hj => pp (fun i hi => ih i (by simp at hk; omega)) 3))
          (pp (fun i hi => ih i (by simp at hk; omega)) _)
  have hPF : ∀ n, P F n := fun n => pe fun k _ => pp (fun i _ => hPB i) 3
  have hex : ∃ c : ℕ → ℤ, IsGeneratingSequence c := by
    refine ⟨fun n => (hPF n).choose, ?_⟩
    have hFe : egf (fun n => (hPF n).choose) = F := by
      ext n; simp only [egf, coeff_mk]
      have hspec := (hPF n).choose_spec; simp only [Int.coe_castRingHom] at hspec
      rw [hspec, mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]
    rw [IsGeneratingSequence, hFe]
    exact ax hB0 hB rfl
  have hs : IsGeneratingSequence a := Classical.epsilon_spec hex
  have h := congrArg (coeff 1) hs.2
  norm_num [cs, sum_range_succ, coeff_zero_eq_constantCoeff, constantCoeff_inv, hs.1,
    coeff_one, coeff_exp] at h
  exact_mod_cast (show (a 1 : ℚ) = 1 by simpa [egf] using h)
