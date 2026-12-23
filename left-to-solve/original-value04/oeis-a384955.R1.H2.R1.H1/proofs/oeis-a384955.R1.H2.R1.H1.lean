import OMAReductions.R_oeis_a384955_R1_H2_R1

/-!
# Proof of oeis-a384955.R1.H2.R1.H1

Suppose `0 < m`, `5 ∣ m`, `¬ 2 ∣ m`, `S := (Nat.digits 10 m).sum ≥ 25`, `¬ 9 ∣ S`, and
`a m = 10 ^ t * m` where `t = (a m).factorization 2`.

1. Since `5 ∣ m` and `¬ 2 ∣ m`, `m % 10 = 5`, so `Nat.digits 10 m = 5 :: ds'` with `ds'.sum = S - 5`.
2. Legendre at `p = 2, 5` together with `v_5(a m) ≥ t + 1` gives
   `∑_{d ∈ ds'} w(d) + s_5(S) + 11 ≤ 4 * s_2(S)` where `w(d) = 4 * s_2(d) - s_5(d)` and `w(5) = 7`.
3. Since `a m ≡ m ≡ S (mod 9)` and `¬ 9 ∣ S`, we have `¬ 9 ∣ a m`, so `v_3(a m) ≤ 1`.
4. Legendre at `p = 3` gives `∑_{d ∈ ds'} s_3(d) + 1 ≤ s_3(S)`. Since `d ≤ 9 * s_3(d)` for `d < 10`,
   this yields `S + 4 ≤ 9 * s_3(S)`, which forces `S ≤ 80`.
5. Checking `S ∈ [25, 80]` shows only `S = 25` and `S = 53` satisfy both bounds.
6. For both `S = 25` and `S = 53`, we have `s_5(S) + 11 = 4 * s_2(S)`, so `w(d) = 0` for every
   `d ∈ ds'` (i.e., `d ∈ {0, 4, 8}`). For these digits `d ≤ 2 * s_3(d)`, giving:
   - `S = 25`: `20 = ds'.sum ≤ 2 * (s_3(25) - 1) = 8`, contradiction;
   - `S = 53`: `48 = ds'.sum ≤ 2 * (s_3(53) - 1) = 12`, contradiction.
-/

open OMA.S_oeis_a384955

private def wDigit (d : ℕ) : ℕ :=
  4 * (Nat.digits 2 d).sum - (Nat.digits 5 d).sum

private theorem prod_dvd (ds : List ℕ) : (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

private theorem prod_ne (ds : List ℕ) : (ds.map Nat.factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Nat.factorial_ne_zero, ih]

private theorem fact_eq (m : ℕ) :
    (Nat.digits 10 m).sum.factorial = a m * ((Nat.digits 10 m).map Nat.factorial).prod := by
  dsimp only [a]
  exact (Nat.div_mul_cancel (prod_dvd _)).symm

private theorem leg (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p - 1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

private theorem legList (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.map Nat.factorial).prod).factorization p
      + (ds.map fun d => (Nat.digits p d).sum).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (prod_ne ds), Finsupp.add_apply, Nat.mul_add]
    have := leg p hp d
    linarith

private theorem key (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p - 1) * (a m).factorization p + (Nat.digits p (Nat.digits 10 m).sum).sum
      = ((Nat.digits 10 m).map fun d => (Nat.digits p d).sum).sum := by
  have h1 := leg p hp (Nat.digits 10 m).sum
  have h2 := legList p hp (Nat.digits 10 m)
  have ha : a m ≠ 0 := by
    intro h
    have e := fact_eq m
    rw [h, zero_mul] at e
    exact Nat.factorial_ne_zero _ e
  rw [fact_eq, Nat.factorization_mul ha (prod_ne _), Finsupp.add_apply, Nat.mul_add] at h1
  linarith

private theorem weight (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    (ds.map wDigit).sum + (ds.map fun d => (Nat.digits 5 d).sum).sum
      = 4 * (ds.map fun d => (Nat.digits 2 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have c : ∀ x : Fin 10, (Nat.digits 5 x.val).sum ≤ 4 * (Nat.digits 2 x.val).sum := by
      decide
    have hd : (Nat.digits 5 d).sum ≤ 4 * (Nat.digits 2 d).sum := c ⟨d, h d (by simp)⟩
    have hi := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons, wDigit]
    omega

private theorem sum_le_nine_s3 (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    ds.sum ≤ 9 * (ds.map fun d => (Nat.digits 3 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have c : ∀ x : Fin 10, x.val ≤ 9 * (Nat.digits 3 x.val).sum := by
      decide
    have hd : d ≤ 9 * (Nat.digits 3 d).sum := c ⟨d, h d (by simp)⟩
    have hi := ih fun i hi => h i (by simp [hi])
    simp only [List.sum_cons, List.map_cons]
    omega

private theorem sum_le_two_s3_of_weight_zero (ds : List ℕ) (h : ∀ d ∈ ds, d < 10)
    (hw : (ds.map wDigit).sum = 0) :
    ds.sum ≤ 2 * (ds.map fun d => (Nat.digits 3 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons] at hw ⊢
    have hwd : wDigit d = 0 := by omega
    have hws : (ds.map wDigit).sum = 0 := by omega
    have c : ∀ x : Fin 10, wDigit x.val = 0 → x.val ≤ 2 * (Nat.digits 3 x.val).sum := by
      decide
    have hd : d ≤ 2 * (Nat.digits 3 d).sum := c ⟨d, h d (by simp)⟩ hwd
    have hi := ih (fun i hi => h i (by simp [hi])) hws
    omega

private theorem s3_le_two_mul_of_lt_pow : ∀ k n : ℕ, n < 3 ^ k → (Nat.digits 3 n).sum ≤ 2 * k
  | 0, n, h => by
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | k + 1, n, h => by
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
      have hih := s3_le_two_mul_of_lt_pow k (n / 3) (by rw [Nat.pow_succ] at h; omega)
      omega

private theorem s3_upper_base : ∀ n ∈ Finset.Ico 81 243, 9 * (Nat.digits 3 n).sum < n + 4 := by
  intro n hn
  rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
  by_cases h87 : 87 ≤ n
  · have hsum : (Nat.digits 3 n).sum ≤ 10 :=
      s3_le_two_mul_of_lt_pow 5 n (by omega)
    omega
  · interval_cases n <;> decide

private theorem s3_upper (n : ℕ) (hn : 81 ≤ n) : 9 * (Nat.digits 3 n).sum < n + 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 243
    · exact s3_upper_base n (Finset.mem_Ico.mpr ⟨hn, hsmall⟩)
    · have hq_lo : 81 ≤ n / 3 := by omega
      have hq_lt : n / 3 < n := by omega
      have hih := ih (n / 3) hq_lt hq_lo
      have hdig : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
        Nat.digits_def' (by norm_num) (by omega)
      rw [hdig, List.sum_cons]
      omega

private theorem cand_S : ∀ S ∈ Finset.Icc 25 80, ¬ 9 ∣ S →
    S + 4 ≤ 9 * (Nat.digits 3 S).sum →
    (Nat.digits 5 S).sum + 11 ≤ 4 * (Nat.digits 2 S).sum →
    S = 25 ∨ S = 53 := by
  decide

theorem OMA.solution : OMA.R_oeis_a384955_R1_H2_R1.H1 := by
  intro m hm h5 hodd hS h9 heq
  have hm10 : m % 10 = 5 := by omega
  have hdig : Nat.digits 10 m = 5 :: Nat.digits 10 (m / 10) := by
    rw [Nat.digits_def' (by norm_num) hm]
    simp [hm10]
  set ds' := Nat.digits 10 (m / 10) with hds'_def
  set S := (Nat.digits 10 m).sum with hS_def
  have hS_eq : S = 5 + ds'.sum := by
    rw [hS_def, hdig, List.sum_cons]
  have hlt : ∀ d ∈ ds', d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hlt_all : ∀ d ∈ Nat.digits 10 m, d < 10 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have v5 : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
    have h10 : (10 : ℕ).factorization 5 = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.prime_two.factorization, (by norm_num : Nat.Prime 5).factorization]
    have hpos := Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 5) hm.ne' h5
    generalize (a m).factorization 2 = t at heq
    rw [heq, Nat.factorization_mul (by positivity) hm.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, h10]
    simp only [smul_eq_mul, mul_one]
    omega
  have k2 := key 2 Nat.prime_two m
  have k5 := key 5 (by norm_num) m
  have hw := weight (Nat.digits 10 m) hlt_all
  have hw_bound : (ds'.map wDigit).sum + (Nat.digits 5 S).sum + 11 ≤ 4 * (Nat.digits 2 S).sum := by
    have hw5 : wDigit 5 = 7 := by decide
    rw [← hS_def] at k2 k5
    rw [hdig] at hw k2 k5
    simp only [List.map_cons, List.sum_cons, hw5] at hw k2 k5
    omega
  have hv3 : (a m).factorization 3 ≤ 1 := by
    by_contra hbad
    have h2 : 2 ≤ (a m).factorization 3 := by omega
    have ha_ne : a m ≠ 0 := by
      intro h
      have e := fact_eq m
      rw [h, zero_mul] at e
      exact Nat.factorial_ne_zero _ e
    have h9a : 9 ∣ a m := by
      have hdvd : 3 ^ 2 ∣ a m :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3) ha_ne).mpr h2
      simpa using hdvd
    have hmod_pow : 10 ^ (a m).factorization 2 % 9 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have h9m : 9 ∣ m := by
      have hma : a m % 9 = m % 9 := by
        rw [heq, Nat.mul_mod, hmod_pow, one_mul, Nat.mod_mod]
      omega
    have h9S : 9 ∣ S := by
      have hSm : S ≡ m [MOD 9] := by
        have h := Nat.modEq_nine_digits_sum m
        simpa [hS_def] using h.symm
      rw [Nat.ModEq] at hSm
      omega
    exact h9 h9S
  have k3 := key 3 (by norm_num) m
  have hs3_5 : (Nat.digits 3 5).sum = 3 := by decide
  have hs3_bound : (ds'.map fun d => (Nat.digits 3 d).sum).sum + 1 ≤ (Nat.digits 3 S).sum := by
    rw [← hS_def] at k3
    rw [hdig, List.map_cons, List.sum_cons, hs3_5] at k3
    omega
  have hS_s3 : S + 4 ≤ 9 * (Nat.digits 3 S).sum := by
    have := sum_le_nine_s3 ds' hlt
    omega
  have hS_le : S ≤ 80 := by
    by_contra hgt
    have := s3_upper S (by omega)
    omega
  have hcases : S = 25 ∨ S = 53 :=
    cand_S S (Finset.mem_Icc.mpr ⟨hS, hS_le⟩) h9 hS_s3 (by omega)
  rcases hcases with h25 | h53
  · rw [h25] at hw_bound hs3_bound hS_eq
    have hs2 : (Nat.digits 2 25).sum = 3 := by decide
    have hs5 : (Nat.digits 5 25).sum = 1 := by decide
    have hs3 : (Nat.digits 3 25).sum = 5 := by decide
    have hw0 : (ds'.map wDigit).sum = 0 := by omega
    have hbound := sum_le_two_s3_of_weight_zero ds' hlt hw0
    omega
  · rw [h53] at hw_bound hs3_bound hS_eq
    have hs2 : (Nat.digits 2 53).sum = 4 := by decide
    have hs5 : (Nat.digits 5 53).sum = 5 := by decide
    have hs3 : (Nat.digits 3 53).sum = 7 := by decide
    have hw0 : (ds'.map wDigit).sum = 0 := by omega
    have hbound := sum_le_two_s3_of_weight_zero ds' hlt hw0
    omega
