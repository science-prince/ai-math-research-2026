import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Ring.Nat

namespace LTS214319

def P (n : ℕ) : ℕ := 7 ^ n
def S (n : ℕ) : ℕ := 2 ^ n
def D (n : ℕ) : ℕ := 4 ^ n
def r (n : ℕ) : ℕ := P n % D n
def q (n : ℕ) : ℕ := P n / D n
def Bad (n : ℕ) : Prop := 7 ^ n / 2 ^ n % 2 ^ n = 0

private theorem P_add (n h : ℕ) : P (n+h) = P n * P h := pow_add 7 n h
private theorem S_add (n h : ℕ) : S (n+h) = S n * S h := pow_add 2 n h
private theorem D_add (n h : ℕ) : D (n+h) = D n * D h := pow_add 4 n h
private theorem S_pos (n : ℕ) : 0 < S n := Nat.pow_pos (by decide)
private theorem D_pos (n : ℕ) : 0 < D n := Nat.pow_pos (by decide)
private theorem P_pos (n : ℕ) : 0 < P n := Nat.pow_pos (by decide)

private theorem D_pair (n : ℕ) : D n = S n * S n := by
  exact mul_pow (2 : ℕ) 2 n

theorem original_zero_iff (n : ℕ) : Bad n ↔ r n < S n := by
  change P n / S n % S n = 0 ↔ r n < S n
  rw [← Nat.mod_mul_right_div_self, ← D_pair]
  exact ⟨Nat.lt_of_div_eq_zero (S_pos n), Nat.div_eq_of_lt⟩

private theorem Split (n : ℕ) : P n = D n * q n + r n := by
  exact (Nat.mod_add_div (P n) (D n)).symm.trans (Nat.add_comm _ _)

private theorem Shift (n h : ℕ) :
    P (n+h) = D n * (P h * q n) + P h * r n := by
  calc
    P (n+h) = P n * P h := P_add n h
    _ = (D n * q n + r n) * P h := congrArg (· * P h) (Split n)
    _ = D n * (P h * q n) + P h * r n := by rw [Nat.add_mul]; ac_rfl

private theorem bound_round (n : ℕ) : S n ≤ D n :=
  Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 4) n

private theorem ge3_into_D {n : ℕ} (hn : 3 ≤ n) :
    P 1 * S n ≤ D n := by
  rw [D_pair]
  have hz : (8 : ℕ) ≤ S n := Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) hn
  exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : P 1 ≤ 8) hz)

private theorem near_into_D {n h : ℕ} (hh : h ≤ n) :
    S (n+h) ≤ D n := by
  rw [S_add, D_pair]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) hh)

private theorem shift_mod (n h : ℕ) :
    r (n+h) % D n = (P h * r n) % D n := by
  change (P (n+h) % D (n+h)) % D n = _
  have hd : D n ∣ D (n+h) := ⟨D h, D_add n h⟩
  rw [Nat.mod_mod_of_dvd _ hd]
  rw [Shift n h]
  exact Nat.mul_add_mod _ _ _

private theorem residues_imply_divisor {n h : ℕ}
    (he : r (n+h) = P h * r n) : D h ∣ q n := by
  have e₁ := Split (n+h)
  have e₂ := Shift n h
  rw [he, D_add] at e₁
  have eq := Nat.add_right_cancel (e₁.symm.trans e₂)
  have eq' : D h * q (n+h) = P h * q n :=
    Nat.mul_left_cancel (D_pos n) (by simpa [Nat.mul_assoc] using eq)
  have hco : Nat.Coprime (D h) (P h) :=
    ((show Nat.Coprime 4 7 by decide).pow_left h).pow_right h
  exact hco.dvd_of_dvd_mul_left ⟨q (n+h), eq'.symm⟩

private theorem divisor_implies_residues {n h : ℕ}
    (hd : D h ∣ q n) (hr : P h * r n < S (n+h)) :
    r (n+h) = P h * r n := by
  obtain ⟨m, hm⟩ := hd
  have he : P (n+h) = D (n+h) * (P h * m) + P h * r n := by
    rw [Shift, hm, D_add]
    ac_rfl
  change P (n+h) % D (n+h) = P h * r n
  rw [he, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hr (bound_round _))

private theorem limit_down {n h j : ℕ} (hj : j ≤ h)
    (hsmall : P h * r n < S (n+h)) :
    P j * r n < S (n+j) := by
  by_contra hlarge
  have hlarge' : S (n+j) ≤ P j * r n := Nat.le_of_not_gt hlarge
  let d := h-j
  have hsum : j+d=h := Nat.add_sub_of_le hj
  have hd : S d ≤ P d := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 7) d
  have hchecked : S (n+j+d) ≤ P (j+d) * r n := by
    rw [S_add, P_add]
    have hm := Nat.mul_le_mul hlarge' hd
    exact hm.trans_eq (by ac_rfl)
  rw [Nat.add_assoc, hsum] at hchecked
  exact Nat.not_le_of_gt hsmall hchecked

private theorem terminal_conditions {n h : ℕ}
    (hdiv : D h ∣ q n) (hsmall : P h * r n < S (n+h)) :
    ∀ j ≤ h, Bad (n+j) := by
  intro j hj
  have hdj : D j ∣ D h := Nat.pow_dvd_pow 4 hj
  have hjdiv : D j ∣ q n := dvd_trans hdj hdiv
  have hjsmall := limit_down hj hsmall
  exact (original_zero_iff _).2 ((divisor_implies_residues hjdiv hjsmall).symm ▸ hjsmall)

private theorem adjacent_residue {n : ℕ} (hn : 3 ≤ n)
    (b₀ : Bad n) (b₁ : Bad (n+1)) :
    r (n+1) = P 1 * r n := by
  have hleft := lt_of_lt_of_le ((original_zero_iff _).1 b₁)
      (near_into_D (n := n) (h := 1) (by omega))
  have hright := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left ((original_zero_iff _).1 b₀) (P_pos 1))
      (ge3_into_D hn)
  simpa [Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] using shift_mod n 1

private theorem run_residue (n : ℕ) (hn : 3 ≤ n) (h : ℕ)
    (hb : ∀ j ≤ h, Bad (n+j)) : r (n+h) = P h * r n := by
  induction h with
  | zero => simp [P]
  | succ h ih =>
      have hb' : ∀ j ≤ h, Bad (n+j) :=
        fun j hj => hb j (Nat.le_trans hj (Nat.le_succ h))
      have he := adjacent_residue (n := n+h) (by omega)
        (hb h (Nat.le_succ h)) (hb (h+1) (Nat.le_refl _))
      rw [ih hb'] at he
      change r ((n+h)+1) = P (h+1) * r n
      rw [he, P_add]
      ac_rfl

/-- A complete consecutive failing interval has an exact size and quotient criterion. -/
theorem exact_bad_interval (n h : ℕ) (hn : 3 ≤ n) :
    (∀ j ≤ h, Bad (n+j)) ↔ D h ∣ q n ∧ P h * r n < S (n+h) := by
  constructor
  · intro hb
    have he := run_residue n hn h hb
    exact ⟨residues_imply_divisor he,
      he ▸ (original_zero_iff _).1 (hb h (Nat.le_refl _))⟩
  · exact fun hpair => terminal_conditions hpair.1 hpair.2

/-- Either a pair of failures is in a single run, or the scaled starting
remainder must have crossed an entire old modulus plus the endpoint remainder. -/
theorem sharply_separated (n h : ℕ) (hh : h ≤ n) (hb : Bad (n+h)) :
    (∀ j ≤ h, Bad (n+j)) ∨ D n + r (n+h) ≤ P h * r n := by
  have hleft := lt_of_lt_of_le ((original_zero_iff _).1 hb) (near_into_D hh)
  have hmod : (P h * r n) % D n = r (n+h) :=
    (shift_mod n h).symm.trans (Nat.mod_eq_of_lt hleft)
  have hdecomp := Nat.mod_add_div (P h * r n) (D n)
  rw [hmod] at hdecomp
  by_cases hzero : P h * r n / D n = 0
  · rw [hzero, Nat.mul_zero, Nat.add_zero] at hdecomp
    have hsmall := (original_zero_iff _).1 hb
    rw [hdecomp] at hsmall
    exact Or.inl (terminal_conditions (residues_imply_divisor hdecomp) hsmall)
  · have hone : 1 ≤ P h * r n / D n := Nat.pos_of_ne_zero hzero
    have hle := Nat.mul_le_mul_left (D n) hone
    rw [Nat.mul_one] at hle
    exact Or.inr (by omega)

private theorem r_pos {n : ℕ} (hn : 0 < n) : 0 < r n := by
  by_contra hnpos
  have hzero : r n = 0 := Nat.eq_zero_of_not_pos hnpos
  have hd : D n ∣ P n := Nat.dvd_of_mod_eq_zero hzero
  have hc : Nat.Coprime (D n) (P n) :=
    ((show Nat.Coprime 4 7 by decide).pow_left n).pow_right n
  have hone : D n ∣ 1 :=
    hc.dvd_of_dvd_mul_left (by simpa using hd)
  have hs : 1 < D n := Nat.pow_lt_pow_right (by decide : 1 < (4:ℕ)) hn
  exact Nat.not_le_of_gt hs (Nat.le_of_dvd (by decide) hone)

/-- If a run includes n through n+h, its span h is less than 5n/9. -/
theorem bad_interval_span (n h : ℕ) (hn : 3 ≤ n)
    (hb : ∀ j ≤ h, Bad (n+j)) : 9*h < 5*n := by
  have hs := ((exact_bad_interval n h hn).1 hb).2
  have hr : 0 < r n := r_pos (by omega)
  have hp := lt_of_le_of_lt (Nat.le_mul_of_pos_right (P h) hr) hs
  have h5 := Nat.pow_lt_pow_left hp (by decide : 5 ≠ 0)
  have hlow : (2:ℕ)^(14*h) ≤ (P h)^5 := calc
    (2:ℕ)^(14*h) = (2^14)^h := pow_mul _ _ _
    _ ≤ (7^5)^h := Nat.pow_le_pow_left (by decide) h
    _ = (P h)^5 := by rw [← pow_mul, Nat.mul_comm 5 h, pow_mul]; rfl
  have hu : (S (n+h))^5 = (2:ℕ)^((n+h)*5) := (pow_mul _ _ _).symm
  rw [hu] at h5
  by_contra hnlt
  have hexp : (n+h)*5 ≤ 14*h := by omega
  have hupper : (2:ℕ)^((n+h)*5) ≤ 2^(14*h) :=
    Nat.pow_le_pow_right (by decide) hexp
  exact Nat.not_le_of_gt h5 (hupper.trans hlow)

def auditWindow : ℕ → ℕ → Bool
  | 0, a => decide (7 ^ a / 2 ^ a % 2 ^ a ≠ 0)
  | k+1, a => auditWindow k a && auditWindow k (a + 2^k)

theorem auditWindow_correct (k a : ℕ) (h : auditWindow k a = true) :
    ∀ n, a ≤ n → n < a+2^k → 7 ^ n / 2 ^ n % 2 ^ n ≠ 0 := by
  induction k generalizing a with
  | zero =>
      intro n hn₁ hn₂
      have he : n = a := by
        change n < a+1 at hn₂
        omega
      subst n
      exact of_decide_eq_true h
  | succ k ih =>
      intro n hn₁ hn₂
      simp only [auditWindow, Bool.and_eq_true] at h
      by_cases ht : n < a+2^k
      · exact ih a h.1 n hn₁ ht
      · have hhi : n < a+2^k + 2^k := by rw [pow_succ, Nat.mul_two] at hn₂; omega
        exact ih (a+2^k) h.2 n (by omega) hhi

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 17000 in
theorem verified_short_prefix (n : ℕ) (hn : 3 ≤ n) (hb : n ≤ 16386) :
    7 ^ n / 2 ^ n % 2 ^ n ≠ 0 := by
  exact auditWindow_correct 14 3 (by decide) n hn (by omega)

end LTS214319
