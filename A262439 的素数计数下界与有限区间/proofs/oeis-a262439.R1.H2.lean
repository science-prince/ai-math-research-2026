import OMAReductions.R_oeis_a262439_R1

private def primeCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).card

private def aFn (n : ℕ) : ℕ :=
  primeCount (1 + n * (n + 1) / 2)

-- Component 1: Self-contained Legendre's formula and Chebyshev 30-identity
private lemma nat_div_succ_eq (n q : ℕ) (hq : 0 < q) :
    (n + 1) / q = n / q + if q ∣ n + 1 then 1 else 0 := by
  by_cases h : q ∣ n + 1
  · obtain ⟨k, hk⟩ := h
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    have h1 : (n + 1) / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq]
    have h2 : n / q = k - 1 := by
      have hn : n = q * (k - 1) + (q - 1) := by
        have hqle : q ≤ q * k := Nat.le_mul_of_pos_right q hkpos
        have hsub : q * (k - 1) = q * k - q := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      rw [hn, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
    rw [if_pos ⟨k, hk⟩, h1, h2]; omega
  · rw [if_neg h, add_zero]
    have hmod : (n + 1) % q ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hlt : n % q + 1 < q := by
      have h1 := Nat.mod_lt n hq
      by_contra hge
      have heq : n % q + 1 = q := by omega
      have : (n + 1) % q = 0 := by
        have := Nat.div_add_mod n q
        have : n + 1 = q * (n / q + 1) := by linarith
        rw [this, Nat.mul_mod_right]
      exact hmod this
    have hn : n + 1 = q * (n / q) + (n % q + 1) := by
      have := Nat.div_add_mod n q; omega
    conv_lhs => rw [hn]
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, add_zero]

private lemma factorization_factorial_eq_sum {p n K : ℕ} (hp : p.Prime) (hK : n < p ^ (K + 1)) :
    n.factorial.factorization p = ∑ k ∈ Finset.Ico 1 (K + 1), n / p ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hKn : n < p ^ (K + 1) := Nat.lt_of_succ_lt hK
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih hKn]
    have hstep : ∑ k ∈ Finset.Ico 1 (K + 1), (n + 1) / p ^ k =
        (∑ k ∈ Finset.Ico 1 (K + 1), n / p ^ k) +
        ∑ k ∈ Finset.Ico 1 (K + 1), if p ^ k ∣ n + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => nat_div_succ_eq n (p ^ k) (pow_pos hp.pos k)
    rw [hstep, add_comm]
    congr 1
    set v := (n + 1).factorization p
    have hvle : v ≤ K := by
      have hdvd : p ^ v ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
      have hle : p ^ v ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      have hlt : p ^ v < p ^ (K + 1) := lt_of_le_of_lt hle hK
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      omega
    have hiff : ∀ k ∈ Finset.Ico 1 (K + 1), (p ^ k ∣ n + 1 ↔ k ≤ v) := fun k _ =>
      hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)
    calc v = (Finset.Ico 1 (v + 1)).card := by simp
      _ = ∑ k ∈ Finset.Ico 1 (K + 1), if k ≤ v then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega
      _ = ∑ k ∈ Finset.Ico 1 (K + 1), if p ^ k ∣ n + 1 then 1 else 0 :=
          Finset.sum_congr rfl fun k hk => by simp [hiff k hk]

private lemma cheb30_floor_bounds (m q : ℕ) (hq : 0 < q) :
    15 * m / q + 10 * m / q + 6 * m / q ≤ 30 * m / q + m / q ∧
    30 * m / q + m / q ≤ 15 * m / q + 10 * m / q + 6 * m / q + 1 := by
  set d := m / q
  set r := m % q
  have hm : m = q * d + r := (Nat.div_add_mod m q).symm
  have hr : r < q := Nat.mod_lt m hq
  have hdiv : ∀ c : ℕ, c * m / q = c * d + c * r / q := fun c => by
    have : c * m = q * (c * d) + c * r := by rw [hm]; ring
    rw [this, Nat.mul_add_div hq]
  rw [hdiv 30, hdiv 15, hdiv 10, hdiv 6]
  set a := 30 * r / q
  have ha_lt : a < 30 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  have ha_lo : a * q ≤ 30 * r := by
    rw [Nat.mul_comm a q]; exact Nat.mul_div_le (30 * r) q
  have ha_hi : 30 * r < (a + 1) * q := by
    rw [Nat.mul_comm (a + 1) q]; exact Nat.lt_mul_div_succ (30 * r) hq
  have h15 : 15 * r / q = a / 2 := by
    have h1 : a / 2 * q ≤ 15 * r := by
      have : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
      nlinarith
    have h2 : 15 * r < (a / 2 + 1) * q := by
      have : a < 2 * (a / 2 + 1) := by omega
      nlinarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr h2))
      ((Nat.le_div_iff_mul_le hq).mpr h1)
  have h10 : 10 * r / q = a / 3 := by
    have h1 : a / 3 * q ≤ 10 * r := by
      have : 3 * (a / 3) ≤ a := Nat.mul_div_le a 3
      nlinarith
    have h2 : 10 * r < (a / 3 + 1) * q := by
      have : a < 3 * (a / 3 + 1) := by omega
      nlinarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr h2))
      ((Nat.le_div_iff_mul_le hq).mpr h1)
  have h6 : 6 * r / q = a / 5 := by
    have h1 : a / 5 * q ≤ 6 * r := by
      have : 5 * (a / 5) ≤ a := Nat.mul_div_le a 5
      nlinarith
    have h2 : 6 * r < (a / 5 + 1) * q := by
      have : a < 5 * (a / 5 + 1) := by omega
      nlinarith
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr h2))
      ((Nat.le_div_iff_mul_le hq).mpr h1)
  rw [h15, h10, h6]
  have hfin : ∀ t : Fin 30, t.val / 2 + t.val / 3 + t.val / 5 ≤ t.val ∧
      t.val ≤ t.val / 2 + t.val / 3 + t.val / 5 + 1 := by decide
  have ⟨hl, hu⟩ := hfin ⟨a, ha_lt⟩
  dsimp only at hl hu
  omega

private def chebNum (m : ℕ) : ℕ := (30 * m).factorial * m.factorial
private def chebDen (m : ℕ) : ℕ := (15 * m).factorial * (10 * m).factorial * (6 * m).factorial

private lemma chebDen_dvd_chebNum (m : ℕ) : chebDen m ∣ chebNum m := by
  have hN : chebNum m ≠ 0 := by unfold chebNum; positivity
  have hD : chebDen m ≠ 0 := by unfold chebDen; positivity
  rw [← Nat.factorization_le_iff_dvd hD hN]
  intro p
  by_cases hp : p.Prime
  · set K := Nat.log p (30 * m)
    have hK30 : 30 * m < p ^ (K + 1) := Nat.lt_pow_succ_log_self hp.one_lt (30 * m)
    unfold chebNum chebDen
    simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _), Finsupp.add_apply]
    rw [factorization_factorial_eq_sum (K := K) hp hK30,
      factorization_factorial_eq_sum (K := K) hp (by omega),
      factorization_factorial_eq_sum (K := K) hp (by omega),
      factorization_factorial_eq_sum (K := K) hp (by omega),
      factorization_factorial_eq_sum (K := K) hp (by omega)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (cheb30_floor_bounds m (p ^ k) (pow_pos hp.pos k)).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma cheb_primeCount_bound (m : ℕ) (hm : 1 ≤ m) :
    chebNum m ≤ chebDen m * (30 * m) ^ primeCount (30 * m) := by
  have hN : chebNum m ≠ 0 := by unfold chebNum; positivity
  have hD : chebDen m ≠ 0 := by unfold chebDen; positivity
  have hdvd : chebDen m ∣ chebNum m := chebDen_dvd_chebNum m
  set C := chebNum m / chebDen m
  have hCeq : chebDen m * C = chebNum m := Nat.mul_div_cancel' hdvd
  have hCne : C ≠ 0 := by
    intro h; rw [h, mul_zero] at hCeq; exact hN hCeq.symm
  rw [← hCeq]
  apply Nat.mul_le_mul_left
  have hfac_le : ∀ p, C.factorization p ≤ Nat.log p (30 * m) := fun p => by
    by_cases hp : p.Prime
    · have hsub : C.factorization p = (chebNum m).factorization p - (chebDen m).factorization p := by
        have h1 : (chebNum m).factorization p = (chebDen m).factorization p + C.factorization p := by
          rw [← hCeq, Nat.factorization_mul hD hCne, Finsupp.add_apply]
        omega
      rw [hsub]
      set K := Nat.log p (30 * m)
      have hK30 : 30 * m < p ^ (K + 1) := Nat.lt_pow_succ_log_self hp.one_lt (30 * m)
      unfold chebNum chebDen
      simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
          (Nat.factorial_ne_zero _), Finsupp.add_apply]
      rw [factorization_factorial_eq_sum (K := K) hp hK30,
        factorization_factorial_eq_sum (K := K) hp (by omega),
        factorization_factorial_eq_sum (K := K) hp (by omega),
        factorization_factorial_eq_sum (K := K) hp (by omega),
        factorization_factorial_eq_sum (K := K) hp (by omega)]
      have hsum : (∑ k ∈ Finset.Ico 1 (K + 1), 30 * m / p ^ k) +
          (∑ k ∈ Finset.Ico 1 (K + 1), m / p ^ k) ≤
          (∑ k ∈ Finset.Ico 1 (K + 1), 15 * m / p ^ k) +
          (∑ k ∈ Finset.Ico 1 (K + 1), 10 * m / p ^ k) +
          (∑ k ∈ Finset.Ico 1 (K + 1), 6 * m / p ^ k) + K := by
        have hKeq : ∑ _k ∈ Finset.Ico 1 (K + 1), (1 : ℕ) = K := by simp
        calc (∑ k ∈ Finset.Ico 1 (K + 1), 30 * m / p ^ k) +
              (∑ k ∈ Finset.Ico 1 (K + 1), m / p ^ k)
            = ∑ k ∈ Finset.Ico 1 (K + 1), (30 * m / p ^ k + m / p ^ k) := by
                rw [← Finset.sum_add_distrib]
          _ ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
                (15 * m / p ^ k + 10 * m / p ^ k + 6 * m / p ^ k + 1) :=
                Finset.sum_le_sum fun k _ => (cheb30_floor_bounds m (p ^ k) (pow_pos hp.pos k)).2
          _ = (∑ k ∈ Finset.Ico 1 (K + 1), 15 * m / p ^ k) +
              (∑ k ∈ Finset.Ico 1 (K + 1), 10 * m / p ^ k) +
              (∑ k ∈ Finset.Ico 1 (K + 1), 6 * m / p ^ k) + K := by
                simp only [Finset.sum_add_distrib, hKeq]
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsub_primes : C.primeFactors ⊆ (Finset.range (30 * m + 1)).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < C.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hlog : 0 < Nat.log p (30 * m) := lt_of_lt_of_le hpos (hfac_le p)
    have hple : p ≤ 30 * m := by
      by_contra hgt
      have : Nat.log p (30 * m) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  calc C = ∏ p ∈ C.primeFactors, p ^ C.factorization p :=
        (Nat.prod_factorization_pow_eq_self hCne).symm
    _ ≤ ∏ _p ∈ C.primeFactors, (30 * m) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact (Nat.pow_le_pow_right hprime.pos (hfac_le p)).trans
          (Nat.pow_log_le_self p (by omega))
    _ = (30 * m) ^ C.primeFactors.card := by simp
    _ ≤ (30 * m) ^ primeCount (30 * m) :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub_primes)

-- Component 2: Exponential growth K2 ^ (m - 1) * chebDen m ≤ chebNum m for all m ≥ 1
private def K2 : ℕ := 2 ^ 15 * 3 ^ 8 * 5 ^ 5

private def prodShift (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => prodShift a b * (a + b + 1)

private lemma factorial_add_eq (a b : ℕ) :
    (a + b).factorial = a.factorial * prodShift a b := by
  induction b with
  | zero => simp [prodShift]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, ih, prodShift]
    ring

private lemma cheb_step_ge (m : ℕ) (hm : 2 ≤ m) :
    K2 * prodShift (15 * m) 15 * prodShift (10 * m) 10 * prodShift (6 * m) 6 ≤
    prodShift (30 * m) 30 * (m + 1) := by
  dsimp only [prodShift]
  simp only [one_mul, add_assoc]
  have hK2 : K2 = (2*2*2*2*2*2*2*2*2*2*2*2*2*2*2) * (3*3*3*3*3*3*3*3) * (5*5*5*5*5) := by
    unfold K2; decide
  rw [hK2, show 6 * m + 6 = 2 * 3 * (m + 1) by omega]
  rw [show 30*m+2 = 2*(15*m+1) by omega, show 30*m+4 = 2*(15*m+2) by omega,
      show 30*m+6 = 2*(15*m+3) by omega, show 30*m+8 = 2*(15*m+4) by omega,
      show 30*m+10 = 2*(15*m+5) by omega, show 30*m+12 = 2*(15*m+6) by omega,
      show 30*m+14 = 2*(15*m+7) by omega, show 30*m+16 = 2*(15*m+8) by omega,
      show 30*m+18 = 2*(15*m+9) by omega, show 30*m+20 = 2*(15*m+10) by omega,
      show 30*m+22 = 2*(15*m+11) by omega, show 30*m+24 = 2*(15*m+12) by omega,
      show 30*m+26 = 2*(15*m+13) by omega, show 30*m+28 = 2*(15*m+14) by omega,
      show 30*m+30 = 2*(15*m+15) by omega,
      show 30*m+3 = 3*(10*m+1) by omega, show 30*m+9 = 3*(10*m+3) by omega,
      show 30*m+15 = 3*(10*m+5) by omega, show 30*m+21 = 3*(10*m+7) by omega,
      show 30*m+27 = 3*(10*m+9) by omega,
      show 30*m+5 = 5*(6*m+1) by omega, show 30*m+25 = 5*(6*m+5) by omega]
  set common :=
    (2*(15*m+1))*(2*(15*m+2))*(2*(15*m+3))*(2*(15*m+4))*(2*(15*m+5))*
    (2*(15*m+6))*(2*(15*m+7))*(2*(15*m+8))*(2*(15*m+9))*(2*(15*m+10))*
    (2*(15*m+11))*(2*(15*m+12))*(2*(15*m+13))*(2*(15*m+14))*(2*(15*m+15))*
    (3*(10*m+1))*(3*(10*m+3))*(3*(10*m+5))*(3*(10*m+7))*(3*(10*m+9))*
    (5*(6*m+1))*(5*(6*m+5))*(m+1)
  have h8 : (3*(10*m+2)) * (3*(10*m+4)) * (3*(10*m+6)) * (3*(10*m+8)) *
      (5*(6*m+2)) * (5*(6*m+3)) * (5*(6*m+4)) * (2*(10*m+10)) ≤
      (30*m+7) * (30*m+13) * (30*m+19) * (30*m+29) *
      (30*m+11) * (30*m+17) * (30*m+23) * (30*m+1) := by
    gcongr <;> omega
  have hL : (2*2*2*2*2*2*2*2*2*2*2*2*2*2*2) * (3*3*3*3*3*3*3*3) * (5*5*5*5*5) *
      ((15*m+1)*(15*m+2)*(15*m+3)*(15*m+4)*(15*m+5)*(15*m+6)*(15*m+7)*(15*m+8)*
       (15*m+9)*(15*m+10)*(15*m+11)*(15*m+12)*(15*m+13)*(15*m+14)*(15*m+15)) *
      ((10*m+1)*(10*m+2)*(10*m+3)*(10*m+4)*(10*m+5)*(10*m+6)*(10*m+7)*(10*m+8)*
       (10*m+9)*(10*m+10)) *
      ((6*m+1)*(6*m+2)*(6*m+3)*(6*m+4)*(6*m+5)*(2*3*(m+1))) =
      common * ((3*(10*m+2)) * (3*(10*m+4)) * (3*(10*m+6)) * (3*(10*m+8)) *
        (5*(6*m+2)) * (5*(6*m+3)) * (5*(6*m+4)) * (2*(10*m+10))) := by
    dsimp only [common]; ac_rfl
  have hR : (30*m+1)*(2*(15*m+1))*(3*(10*m+1))*(2*(15*m+2))*(5*(6*m+1))*(2*(15*m+3))*
      (30*m+7)*(2*(15*m+4))*(3*(10*m+3))*(2*(15*m+5))*(30*m+11)*(2*(15*m+6))*(30*m+13)*
      (2*(15*m+7))*(3*(10*m+5))*(2*(15*m+8))*(30*m+17)*(2*(15*m+9))*(30*m+19)*(2*(15*m+10))*
      (3*(10*m+7))*(2*(15*m+11))*(30*m+23)*(2*(15*m+12))*(5*(6*m+5))*(2*(15*m+13))*
      (3*(10*m+9))*(2*(15*m+14))*(30*m+29)*(2*(15*m+15)) * (m + 1) =
      common * ((30*m+7) * (30*m+13) * (30*m+19) * (30*m+29) *
        (30*m+11) * (30*m+17) * (30*m+23) * (30*m+1)) := by
    dsimp only [common]; ac_rfl
  rw [hL, hR]
  exact Nat.mul_le_mul_left common h8

private lemma cheb_step_one :
    K2 * prodShift 15 15 * prodShift 10 10 * prodShift 6 6 ≤ prodShift 30 30 * 2 := by
  decide +kernel

private lemma cheb_growth (m : ℕ) (hm : 1 ≤ m) :
    K2 ^ (m - 1) * chebDen m ≤ chebNum m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [Nat.sub_self, pow_zero, one_mul]
      exact Nat.le_of_dvd (by unfold chebNum; positivity) (chebDen_dvd_chebNum 1)
    · have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have hstep : K2 * prodShift (15 * (m + 1)) 15 * prodShift (10 * (m + 1)) 10 *
          prodShift (6 * (m + 1)) 6 ≤ prodShift (30 * (m + 1)) 30 * (m + 1 + 1) := by
        rcases m with _ | m
        · exact cheb_step_one
        · exact cheb_step_ge (m + 2) (by omega)
      have hN : chebNum (m + 2) = chebNum (m + 1) *
          (prodShift (30 * (m + 1)) 30 * (m + 1 + 1)) := by
        unfold chebNum
        rw [show 30 * (m + 2) = 30 * (m + 1) + 30 by omega, factorial_add_eq,
          show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]
        ring
      have hD : chebDen (m + 2) = chebDen (m + 1) *
          (prodShift (15 * (m + 1)) 15 * prodShift (10 * (m + 1)) 10 *
           prodShift (6 * (m + 1)) 6) := by
        unfold chebDen
        rw [show 15 * (m + 2) = 15 * (m + 1) + 15 by omega, factorial_add_eq,
          show 10 * (m + 2) = 10 * (m + 1) + 10 by omega, factorial_add_eq,
          show 6 * (m + 2) = 6 * (m + 1) + 6 by omega, factorial_add_eq]
        ring
      have hpow : K2 ^ (m + 2 - 1) = K2 ^ (m + 1 - 1) * K2 := by
        rw [show m + 2 - 1 = (m + 1 - 1) + 1 by omega, pow_succ]
      rw [hN, hD, hpow]
      calc K2 ^ (m + 1 - 1) * K2 *
            (chebDen (m + 1) *
              (prodShift (15 * (m + 1)) 15 * prodShift (10 * (m + 1)) 10 *
               prodShift (6 * (m + 1)) 6))
          = (K2 ^ (m + 1 - 1) * chebDen (m + 1)) *
            (K2 * prodShift (15 * (m + 1)) 15 * prodShift (10 * (m + 1)) 10 *
             prodShift (6 * (m + 1)) 6) := by ring
        _ ≤ chebNum (m + 1) * (prodShift (30 * (m + 1)) 30 * (m + 1 + 1)) :=
            Nat.mul_le_mul hih hstep

private lemma cheb_pow_le (m : ℕ) (hm : 1 ≤ m) :
    K2 ^ (m - 1) ≤ (30 * m) ^ primeCount (30 * m) := by
  have h1 := cheb_growth m hm
  have h2 := cheb_primeCount_bound m hm
  have h3 : chebDen m * K2 ^ (m - 1) ≤ chebDen m * (30 * m) ^ primeCount (30 * m) := by
    rw [mul_comm (chebDen m)]; exact h1.trans h2
  exact Nat.le_of_mul_le_mul_left h3 (by unfold chebDen; positivity)

-- Component 3: Fast kernel-checked 6k±1 prime counting for 64 ≤ n < 240
private def noDivFrom (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if x < d * d then true
    else if x % d == 0 then false
    else noDivFrom x fuel (d + 2)

private def isPrimeFast (x : ℕ) : Bool :=
  if x < 2 then false
  else if x == 2 || x == 3 || x == 5 || x == 7 then true
  else if x % 2 == 0 || x % 3 == 0 || x % 5 == 0 || x % 7 == 0 then false
  else noDivFrom x 75 11

private lemma noDivFrom_sound (x : ℕ) : ∀ fuel d,
    noDivFrom x fuel d = true → Odd d →
    ∀ q, d ≤ q → Odd q → q * q ≤ x → ¬ (q ∣ x) := by
  intro fuel
  induction fuel with
  | zero => intro _ h; simp [noDivFrom] at h
  | succ fuel ih =>
    intro d h hd q hdq hq hsq hdvd
    simp only [noDivFrom] at h
    split_ifs at h with hlt hmod
    · nlinarith
    · by_cases heq : q = d
      · subst heq
        have : x % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at hmod
      · obtain ⟨a, ha⟩ := hd
        obtain ⟨b, hb⟩ := hq
        exact ih (d + 2) h ⟨a + 1, by omega⟩ q (by omega) ⟨b, hb⟩ hsq hdvd

private lemma isPrimeFast_sound (x : ℕ) (h : isPrimeFast x = true) : Nat.Prime x := by
  unfold isPrimeFast at h
  by_cases hlt : x < 2
  · simp [hlt] at h
  rw [if_neg hlt] at h
  by_cases hsmall : (x == 2 || x == 3 || x == 5 || x == 7) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hsmall
    rcases hsmall with ((rfl | rfl) | rfl) | rfl <;> decide
  rw [if_neg hsmall] at h
  by_cases hdiv : (x % 2 == 0 || x % 3 == 0 || x % 5 == 0 || x % 7 == 0) = true
  · simp [hdiv] at h
  rw [if_neg hdiv] at h
  have hnd : x % 2 ≠ 0 ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0 ∧ x % 7 ≠ 0 := by
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv
    exact ⟨hdiv.1.1.1, hdiv.1.1.2, hdiv.1.2, hdiv.2⟩
  by_contra hnp
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ x := Nat.minFac_dvd x
  have hsq : p * p ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp2 : p ≠ 2 := fun h2 => hnd.1 (Nat.mod_eq_zero_of_dvd (h2 ▸ hdvd))
  have hp3 : p ≠ 3 := fun h3 => hnd.2.1 (Nat.mod_eq_zero_of_dvd (h3 ▸ hdvd))
  have hp5 : p ≠ 5 := fun h5 => hnd.2.2.1 (Nat.mod_eq_zero_of_dvd (h5 ▸ hdvd))
  have hp7 : p ≠ 7 := fun h7 => hnd.2.2.2 (Nat.mod_eq_zero_of_dvd (h7 ▸ hdvd))
  have hp9 : p ≠ 9 := fun h9 => absurd (h9 ▸ hp) (by decide)
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp11 : 11 ≤ p := by
    obtain ⟨k, hk⟩ := hpodd
    have := hp.two_le
    omega
  exact noDivFrom_sound x 75 11 h ⟨5, rfl⟩ p hp11 hpodd hsq hdvd

private def countPrimes6 : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, j, acc =>
    let a := if isPrimeFast (6 * j + 1) then 1 else 0
    let b := if isPrimeFast (6 * j + 5) then 1 else 0
    countPrimes6 k (j + 1) (acc + a + b)

private def c6 (j : ℕ) : ℕ := ((Finset.range (6 * j)).filter Nat.Prime).card

private lemma c6_step (j : ℕ) :
    c6 j + (if isPrimeFast (6 * j + 1) then 1 else 0) +
      (if isPrimeFast (6 * j + 5) then 1 else 0) ≤ c6 (j + 1) := by
  unfold c6
  set S := (Finset.range (6 * j)).filter Nat.Prime
  set T := (Finset.range (6 * (j + 1))).filter Nat.Prime
  have hST : S ⊆ T := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  set A : Finset ℕ := (if isPrimeFast (6 * j + 1) then {6 * j + 1} else ∅) ∪
    (if isPrimeFast (6 * j + 5) then {6 * j + 5} else ∅)
  have hAT : A ⊆ T := by
    intro y hy
    simp only [A, Finset.mem_union] at hy
    rcases hy with h1 | h5
    · split_ifs at h1 with hp
      · simp only [Finset.mem_singleton] at h1
        subst h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isPrimeFast_sound _ hp⟩
      · simp at h1
    · split_ifs at h5 with hp
      · simp only [Finset.mem_singleton] at h5
        subst h5
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isPrimeFast_sound _ hp⟩
      · simp at h5
  have hdisj : Disjoint S A := by
    rw [Finset.disjoint_left]
    intro y hyS hyA
    have hylt : y < 6 * j := Finset.mem_range.mp (Finset.mem_filter.mp hyS).1
    simp only [A, Finset.mem_union] at hyA
    rcases hyA with h1 | h5
    · split_ifs at h1 <;> simp at h1; omega
    · split_ifs at h5 <;> simp at h5; omega
  have hcardA : A.card = (if isPrimeFast (6 * j + 1) then 1 else 0) +
      (if isPrimeFast (6 * j + 5) then 1 else 0) := by
    dsimp only [A]
    split_ifs <;> simp [Finset.card_pair (by omega : 6 * j + 1 ≠ 6 * j + 5)]
  have hle := Finset.card_le_card (Finset.union_subset hST hAT)
  rw [Finset.card_union_of_disjoint hdisj, hcardA] at hle
  omega

private lemma countPrimes6_le : ∀ k j acc,
    c6 j + (countPrimes6 k j acc - acc) ≤ c6 (j + k) ∧ acc ≤ countPrimes6 k j acc := by
  intro k
  induction k with
  | zero => intro j acc; simp [countPrimes6]
  | succ k ih =>
    intro j acc
    simp only [countPrimes6]
    set a := if isPrimeFast (6 * j + 1) then 1 else 0
    set b := if isPrimeFast (6 * j + 5) then 1 else 0
    have ⟨h1, h2⟩ := ih (j + 1) (acc + a + b)
    have hstep := c6_step j
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hjk] at h1
    omega

private lemma c6_add_block {k j val : ℕ} (j' : ℕ) (hj : j + k = j')
    (h : countPrimes6 k j 0 = val) :
    c6 j + val ≤ c6 j' := by
  have := (countPrimes6_le k j 0).1
  rw [hj, h, Nat.sub_zero] at this
  exact this

private lemma b0 : countPrimes6 346 0 0 = 310 := by decide +kernel
private lemma b1 : countPrimes6 56 346 0 = 46 := by decide +kernel
private lemma b2 : countPrimes6 60 402 0 = 45 := by decide +kernel
private lemma b3 : countPrimes6 64 462 0 = 43 := by decide +kernel
private lemma b4 : countPrimes6 55 526 0 = 41 := by decide +kernel
private lemma b5 : countPrimes6 57 581 0 = 44 := by decide +kernel
private lemma b6 : countPrimes6 138 638 0 = 98 := by decide +kernel
private lemma b7 : countPrimes6 151 776 0 = 104 := by decide +kernel
private lemma b8 : countPrimes6 165 927 0 = 113 := by decide +kernel
private lemma b9 : countPrimes6 158 1092 0 = 104 := by decide +kernel
private lemma b10 : countPrimes6 169 1250 0 = 111 := by decide +kernel
private lemma b11 : countPrimes6 345 1419 0 = 229 := by decide +kernel
private lemma b12 : countPrimes6 382 1764 0 = 242 := by decide +kernel
private lemma b13 : countPrimes6 420 2146 0 = 267 := by decide +kernel
private lemma b14 : countPrimes6 458 2566 0 = 281 := by decide +kernel
private lemma b15a : countPrimes6 423 3024 0 = 249 := by decide +kernel
private lemma b15b : countPrimes6 423 3447 0 = 262 := by decide +kernel

private lemma c6_le_aFn {J n : ℕ} (hJ : 12 * J ≤ 2 + n * (n + 1)) :
    c6 J ≤ aFn n := by
  have hdiv : 6 * J ≤ 1 + n * (n + 1) / 2 := by
    have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
    have := Nat.mul_div_cancel' heven
    omega
  unfold c6 aFn primeCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

private lemma small_step {n J P : ℕ} (nlo nhi k : ℕ)
    (hlo : nlo ≤ n) (hhi : n ≤ nhi) (hPc : P ≤ c6 J)
    (hJlo : 12 * J ≤ 2 + nlo * (nlo + 1)) (h2k : 2 ^ k ≤ P)
    (hhi_ok : 100 * nhi * (nhi + 7) ≤ 207 * P * k) :
    100 * n * (n + 7) ≤ 207 * aFn n * Nat.log 2 (aFn n) := by
  have hJn : 12 * J ≤ 2 + n * (n + 1) := by
    have : nlo * (nlo + 1) ≤ n * (n + 1) := Nat.mul_le_mul hlo (by omega)
    omega
  have hPa : P ≤ aFn n := hPc.trans (c6_le_aFn hJn)
  have hka : k ≤ Nat.log 2 (aFn n) := Nat.le_log_of_pow_le (by decide) (h2k.trans hPa)
  have hineq : 100 * n * (n + 7) ≤ 100 * nhi * (nhi + 7) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 100 hhi) (by omega)
  have hmul : 207 * P * k ≤ 207 * aFn n * Nat.log 2 (aFn n) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 207 hPa) hka
  exact (hineq.trans hhi_ok).trans hmul

private lemma small_range (n : ℕ) (h64 : 64 ≤ n) (h240 : n < 240) :
    100 * n * (n + 7) ≤ 207 * aFn n * Nat.log 2 (aFn n) := by
  have hc0 : 310 ≤ c6 346 := by have := c6_add_block 346 rfl b0; omega
  have hc1 : 356 ≤ c6 402 := by have := c6_add_block 402 rfl b1; omega
  have hc2 : 401 ≤ c6 462 := by have := c6_add_block 462 rfl b2; omega
  have hc3 : 444 ≤ c6 526 := by have := c6_add_block 526 rfl b3; omega
  have hc4 : 485 ≤ c6 581 := by have := c6_add_block 581 rfl b4; omega
  have hc5 : 529 ≤ c6 638 := by have := c6_add_block 638 rfl b5; omega
  have hc6 : 627 ≤ c6 776 := by have := c6_add_block 776 rfl b6; omega
  have hc7 : 731 ≤ c6 927 := by have := c6_add_block 927 rfl b7; omega
  have hc8 : 844 ≤ c6 1092 := by have := c6_add_block 1092 rfl b8; omega
  have hc9 : 948 ≤ c6 1250 := by have := c6_add_block 1250 rfl b9; omega
  have hc10 : 1059 ≤ c6 1419 := by have := c6_add_block 1419 rfl b10; omega
  have hc11 : 1288 ≤ c6 1764 := by have := c6_add_block 1764 rfl b11; omega
  have hc12 : 1530 ≤ c6 2146 := by have := c6_add_block 2146 rfl b12; omega
  have hc13 : 1797 ≤ c6 2566 := by have := c6_add_block 2566 rfl b13; omega
  have hc14 : 2078 ≤ c6 3024 := by have := c6_add_block 3024 rfl b14; omega
  have hc15a : 2327 ≤ c6 3447 := by have := c6_add_block 3447 rfl b15a; omega
  have hc15 : 2589 ≤ c6 3870 := by have := c6_add_block 3870 rfl b15b; omega
  by_cases h1 : n ≤ 68
  · exact small_step 64 68 8 h64 h1 hc0 (by decide) (by decide) (by decide)
  by_cases h2 : n ≤ 73
  · exact small_step 69 73 8 (by omega) h2 hc1 (by decide) (by decide) (by decide)
  by_cases h3 : n ≤ 78
  · exact small_step 74 78 8 (by omega) h3 hc2 (by decide) (by decide) (by decide)
  by_cases h4 : n ≤ 82
  · exact small_step 79 82 8 (by omega) h4 hc3 (by decide) (by decide) (by decide)
  by_cases h5 : n ≤ 86
  · exact small_step 83 86 8 (by omega) h5 hc4 (by decide) (by decide) (by decide)
  by_cases h6 : n ≤ 95
  · exact small_step 87 95 9 (by omega) h6 hc5 (by decide) (by decide) (by decide)
  by_cases h7 : n ≤ 104
  · exact small_step 96 104 9 (by omega) h7 hc6 (by decide) (by decide) (by decide)
  by_cases h8 : n ≤ 113
  · exact small_step 105 113 9 (by omega) h8 hc7 (by decide) (by decide) (by decide)
  by_cases h9 : n ≤ 121
  · exact small_step 114 121 9 (by omega) h9 hc8 (by decide) (by decide) (by decide)
  by_cases h10 : n ≤ 129
  · exact small_step 122 129 9 (by omega) h10 hc9 (by decide) (by decide) (by decide)
  by_cases h11 : n ≤ 144
  · exact small_step 130 144 10 (by omega) h11 hc10 (by decide) (by decide) (by decide)
  by_cases h12 : n ≤ 159
  · exact small_step 145 159 10 (by omega) h12 hc11 (by decide) (by decide) (by decide)
  by_cases h13 : n ≤ 174
  · exact small_step 160 174 10 (by omega) h13 hc12 (by decide) (by decide) (by decide)
  by_cases h14 : n ≤ 189
  · exact small_step 175 189 10 (by omega) h14 hc13 (by decide) (by decide) (by decide)
  by_cases h15 : n ≤ 214
  · exact small_step 190 214 11 (by omega) h15 hc14 (by decide) (by decide) (by decide)
  exact small_step 215 239 11 (by omega) (by omega) hc15 (by decide) (by decide) (by decide)

-- Component 4: Abstract real-number step (instantiated with Real.log in submission)
private lemma real_step_abstract (log : ℝ → ℝ)
    (hlog_iff : ∀ {x y : ℝ}, 0 < x → 0 < y → (log x ≤ log y ↔ x ≤ y))
    (hlog_pow : ∀ (x : ℝ) (k : ℕ), log (x ^ k) = (k : ℝ) * log x)
    (hlog_mul : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → log (x * y) = log x + log y)
    (hlog_div : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → log (x / y) = log x - log y)
    (hlog_sub : ∀ {x : ℝ}, 0 < x → log x ≤ x - 1)
    (hlog2_gt : (0.6931471803 : ℝ) < log 2)
    (hlog2_lt : log 2 < (0.6931471808 : ℝ))
    (n : ℕ) (h64 : 64 ≤ n) :
    (n + 1 : ℝ) / 3 + 2 ≤ (aFn n : ℝ) * log (aFn n) / (n : ℝ) := by
  have hlog_mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → log x ≤ log y := fun hx hxy =>
    (hlog_iff hx (hx.trans_le hxy)).mpr hxy
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hsmall : n < 240
  · have hnat := small_range n h64 hsmall
    have ha_pos : 0 < aFn n := by
      by_contra h0
      have : aFn n = 0 := by omega
      rw [this] at hnat
      simp at hnat
      omega
    have hpow2 : (2 : ℝ) ^ Nat.log 2 (aFn n) ≤ (aFn n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_a : (Nat.log 2 (aFn n) : ℝ) * (69 / 100 : ℝ) ≤ log (aFn n) := by
      have h1 : log ((2 : ℝ) ^ Nat.log 2 (aFn n)) ≤ log (aFn n) :=
        hlog_mono (by positivity) hpow2
      rw [hlog_pow] at h1
      have h2 : (69 / 100 : ℝ) ≤ log 2 := by linarith
      exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1
    have hnatR : (100 : ℝ) * n * (n + 7) ≤ 207 * (aFn n : ℝ) * (Nat.log 2 (aFn n) : ℝ) := by
      exact_mod_cast hnat
    rw [le_div_iff₀ hn_pos]
    have haR : (0 : ℝ) ≤ (aFn n : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog_a haR
    linarith
  · have h240 : 240 ≤ n := by omega
    set x := 1 + n * (n + 1) / 2
    set m := x / 30
    have hx_ge : 28921 ≤ x := by
      dsimp [x]
      have : 240 * 241 ≤ n * (n + 1) := Nat.mul_le_mul h240 (by omega)
      omega
    have hm_ge : 964 ≤ m := by dsimp [m]; omega
    have h30m_le_x : 30 * m ≤ x := Nat.mul_div_le x 30
    have hx_lt_30m : x < 30 * m + 30 := by
      have := Nat.lt_mul_div_succ x (by decide : 0 < 30); omega
    have ha_ge : primeCount (30 * m) ≤ aFn n := by
      unfold aFn primeCount
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    -- Step 1: log K2 ≥ 27.22 from 2^3928 ≤ K2^100
    have hlogK2 : (27.22 : ℝ) ≤ log (K2 : ℝ) := by
      have hnat : (2 : ℕ) ^ 3928 ≤ K2 ^ 100 := by unfold K2; decide +kernel
      have hreal : (2 : ℝ) ^ 3928 ≤ (K2 : ℝ) ^ 100 := by exact_mod_cast hnat
      have h1 := hlog_mono (by positivity) hreal
      rw [hlog_pow, hlog_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    -- Step 2: u := log (30 * m) ≥ 10.22 from 2^59 ≤ (30 * m)^4
    set u := log ((30 * m : ℕ) : ℝ)
    have h30m_pos : (0 : ℝ) < ((30 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 30 * m by omega)
    have hu_ge : (10.22 : ℝ) ≤ u := by
      have hnat : (2 : ℕ) ^ 59 ≤ (30 * m) ^ 4 := by
        have h1 : 28920 ≤ 30 * m := by omega
        have h2 : 28920 ^ 2 ≤ (30 * m) ^ 2 := by nlinarith
        have h3 : (28920 ^ 2) ^ 2 ≤ ((30 * m) ^ 2) ^ 2 := by nlinarith
        have h4 : (2 : ℕ) ^ 59 ≤ (28920 ^ 2) ^ 2 := by decide
        have h5 : ((30 * m) ^ 2) ^ 2 = (30 * m) ^ 4 := by ring
        omega
      have hreal : (2 : ℝ) ^ 59 ≤ ((30 * m : ℕ) : ℝ) ^ 4 := by exact_mod_cast hnat
      have h1 := hlog_mono (by positivity) hreal
      rw [hlog_pow, hlog_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    -- Step 3: pi(30*m) * u ≥ (m - 1) * 27.22
    have hpi_u : ((m - 1 : ℕ) : ℝ) * 27.22 ≤ (primeCount (30 * m) : ℝ) * u := by
      have hpow : ((K2 : ℝ) ^ (m - 1)) ≤ ((30 * m : ℕ) : ℝ) ^ primeCount (30 * m) := by
        exact_mod_cast cheb_pow_le m (by omega)
      have h1 := hlog_mono (by unfold K2; positivity) hpow
      rw [hlog_pow, hlog_pow] at h1
      exact (mul_le_mul_of_nonneg_left hlogK2 (Nat.cast_nonneg _)).trans h1
    -- Step 4: Let L = ((m - 1) : ℝ) * 27.22 / u ≤ aFn n
    set L : ℝ := ((m - 1 : ℕ) : ℝ) * 27.22 / u
    have hu_pos : 0 < u := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hL_pos : 0 < L := by positivity
    have hL_le_a : L ≤ (aFn n : ℝ) := by
      have hL_le_pi : L ≤ (primeCount (30 * m) : ℝ) := (div_le_iff₀ hu_pos).mpr hpi_u
      exact hL_le_pi.trans (by exact_mod_cast ha_ge)
    -- Step 5: log L ≥ 0.757 * u
    have hlog31 : log (31 : ℝ) ≤ 3.44 := by
      have hnat : (31 : ℕ) ^ 22 ≤ 2 ^ 109 := by decide
      have hreal : (31 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 109 := by exact_mod_cast hnat
      have h1 := hlog_mono (by positivity) hreal
      rw [hlog_pow, hlog_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    have hlog27 : (3.29 : ℝ) ≤ log (27.22 : ℝ) := by
      have h1 := hlog_mono (by positivity) (show (2 : ℝ) ^ 19 ≤ (27.22 : ℝ) ^ 4 by norm_num)
      rw [hlog_pow, hlog_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    have hlog10 : log (10 : ℝ) ≤ 2.311 := by
      have h1 := hlog_mono (by positivity) (show (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 by norm_num)
      rw [hlog_pow, hlog_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    have hlog_u : log u ≤ 1.311 + 0.1 * u := by
      have h1 : log (u / 10) ≤ u / 10 - 1 := hlog_sub (by linarith)
      rw [hlog_div hu_pos.ne' (by norm_num)] at h1
      linarith
    have hlog_m1 : u - 3.44 ≤ log ((m - 1 : ℕ) : ℝ) := by
      have hratio : ((30 * m : ℕ) : ℝ) ≤ 31 * ((m - 1 : ℕ) : ℝ) := by
        have hnat : 30 * m ≤ 31 * (m - 1) := by omega
        exact_mod_cast hnat
      have h1 := hlog_mono h30m_pos hratio
      rw [hlog_mul (by norm_num) hm1_pos.ne'] at h1
      linarith
    have hlog_L : (0.757 : ℝ) * u ≤ log L := by
      have hL_eq : log L = log ((m - 1 : ℕ) : ℝ) + log (27.22 : ℝ) - log u := by
        dsimp [L]
        rw [hlog_div (mul_ne_zero hm1_pos.ne' (by norm_num)) hu_pos.ne',
          hlog_mul hm1_pos.ne' (by norm_num)]
      rw [hL_eq]
      linarith
    -- Step 6: aFn n * log (aFn n) ≥ L * log L ≥ 0.757 * 27.22 * (m - 1) ≥ n * (n + 7) / 3
    have hlog_a : (0.757 : ℝ) * u ≤ log (aFn n) :=
      hlog_L.trans (hlog_mono hL_pos hL_le_a)
    have hprod : (0.757 : ℝ) * 27.22 * ((m - 1 : ℕ) : ℝ) ≤ (aFn n : ℝ) * log (aFn n) := by
      have h1 : L * ((0.757 : ℝ) * u) ≤ (aFn n : ℝ) * log (aFn n) :=
        mul_le_mul hL_le_a hlog_a (by positivity) (Nat.cast_nonneg _)
      have h2 : L * ((0.757 : ℝ) * u) = (0.757 : ℝ) * 27.22 * ((m - 1 : ℕ) : ℝ) := by
        dsimp [L]
        rw [mul_comm (0.757 : ℝ) u, ← mul_assoc, div_mul_cancel₀ _ hu_pos.ne']
        ring
      linarith
    have hm1_lb : (n : ℝ) * (n : ℝ) + (n : ℝ) - 116 ≤ 60 * ((m - 1 : ℕ) : ℝ) := by
      have hnat : n * n + n ≤ 60 * (m - 1) + 116 := by
        have h1 : 2 * x = n * (n + 1) + 2 := by
          dsimp [x]
          have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
          have := Nat.mul_div_cancel' heven
          omega
        have : n * n + n = n * (n + 1) := by ring
        omega
      have hreal : (n : ℝ) * (n : ℝ) + (n : ℝ) ≤ 60 * ((m - 1 : ℕ) : ℝ) + 116 := by
        exact_mod_cast hnat
      linarith
    rw [le_div_iff₀ hn_pos]
    have hnR : (240 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h240
    nlinarith

private lemma aFn_eq_a (n : ℕ) : aFn n = OMA.S_oeis_a262439.a n := by
  unfold aFn primeCount OMA.S_oeis_a262439.a Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]

theorem OMA.solution : OMA.R_oeis_a262439_R1.H2 := by
  intro n h64
  rw [← aFn_eq_a n]
  exact real_step_abstract Real.log
    (fun hx hy => Real.log_le_log_iff hx hy)
    Real.log_pow
    (fun hx hy => Real.log_mul hx hy)
    (fun hx hy => Real.log_div hx hy)
    (fun hx => Real.log_le_sub_one_of_pos hx)
    Real.log_two_gt_d9
    Real.log_two_lt_d9
    n h64
