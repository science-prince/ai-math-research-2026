import OMAStatements.S_mse_214319

-- Credit: @science-prince
/-!
# A short-vector obstruction for the binary middle block of 7^n

These are two sufficient estimates, not asserted facts. Both concern primitive
rational approximants to (49/64)^m in a Dirichlet box. They need only one hit
each in a short interval, not necessarily at the same index.

An earliest exceptional n has primitive quotient at 7. Put M = floor(n/3).
Throughout [M-floor(M/128),M], *every* primitive approximant in the box would
then have denominator exactly 7^(n-2m). In particular all those denominators
would drop by a factor 49 at each step, and their square classes would agree.
The determinant calculation is integral; neither estimates nor finite tests
of the two hypotheses are used as premises of the arithmetic lemmas.
-/

namespace OMA.R_mse_214319_R2

def H1 : Prop :=
  ∀ M : Nat, 128 ≤ M → ∃ m u v : Nat, M - M/128 ≤ m ∧ m ≤ M ∧
    0 < u ∧ u ≤ 2^(3*m - m/21) ∧ Nat.Coprime u v ∧
    49^m*u ≤ 64^m*v + 2^(3*m + m/21) ∧ 64^m*v ≤ 49^m*u + 2^(3*m + m/21) ∧
    (7^m ∣ u → ∀ w : Nat, u ≠ w^2)

def H2 : Prop :=
  ∀ M : Nat, 128 ≤ M → ∃ m u v : Nat, M - M/128 ≤ m ∧ m ≤ M ∧
    0 < u ∧ u ≤ 2^(3*m - m/21) ∧ Nat.Coprime u v ∧
    49^m*u ≤ 64^m*v + 2^(3*m + m/21) ∧ 64^m*v ≤ 49^m*u + 2^(3*m + m/21) ∧
    (7^m ∣ u → ∀ w : Nat, u ≠ 7*w^2)

/-- A small determinant forces equality of primitive denominators. -/
theorem forceDenom {A B q P R E u v : Nat}
    (anchor : A*q = B*P + R) (hq : Nat.Coprime q P) (hu : Nat.Coprime u v)
    (upper : A*u ≤ B*v + E) (lower : B*v ≤ A*u + E) (gap : R*u + E*q < B) :
    u = q := by
  have t := Nat.mul_le_mul_right q upper
  have s := Nat.mul_le_mul_right q lower
  rw [Nat.add_mul, Nat.mul_right_comm A, anchor, Nat.add_mul,
      Nat.mul_assoc B, Nat.mul_assoc B] at s t
  have d : P*u = v*q := by
    have l : P*u ≤ v*q := by
      apply Nat.le_of_not_lt
      intro h
      have z := Nat.mul_le_mul_left B (show v*q + 1 ≤ P*u from h)
      rw [Nat.mul_add, Nat.mul_one] at z
      omega
    have r : v*q ≤ P*u := by
      apply Nat.le_of_not_lt
      intro h
      have z := Nat.mul_le_mul_left B (show P*u + 1 ≤ v*q from h)
      rw [Nat.mul_add, Nat.mul_one] at z
      omega
    exact Nat.le_antisymm l r
  apply Nat.dvd_antisymm
  · apply hu.dvd_of_dvd_mul_left
    rw [← d]
    exact Nat.dvd_mul_left _ _
  · apply hq.dvd_of_dvd_mul_left
    rw [d]
    exact Nat.dvd_mul_left _ _

theorem scaled {m l : Nat} (hm : 21*l ≤ m) : 7^m * 14^l ≤ 8^m := by
  have h := Nat.pow_le_pow_left (by decide : 7^21 * 14 ≤ 8^21) l
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have c := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 7 ≤ 8) (m - 21*l))
  rw [Nat.mul_right_comm _ (14^l), ← Nat.pow_add, ← Nat.pow_add,
      Nat.add_sub_of_le hm] at c
  exact c

theorem tiny {m k l : Nat} (hm : 21*l ≤ m) (hk : k < l) :
    2*(2^(3*m+l)*7^(m+k)) ≤ 64^m := by
  have h : 2 * 7^k ≤ 7^l := by
    have z := Nat.pow_le_pow_right (by decide : 0 < 7) (show k+1 ≤ l from hk)
    rw [Nat.pow_succ] at z
    omega
  have i : (7^m * (2 * 7^k)) * 2^l ≤ 8^m := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact scaled hm
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_add]
  have s : 64^m = 8^m * 8^m := by rw [← Nat.mul_pow]
  rw [s]
  have t := Nat.mul_le_mul_left (8^m) i
  change 2*(8^m * 2^l * (7^m * 7^k)) ≤ _
  exact Nat.le_trans (by grind only) t

theorem determinantBound {n m k R u : Nat} (hn : n = 3*m+k) (hk : k < m/21)
    (hr : R < 2^n) (hu : u ≤ 2^(3*m - m/21)) :
    R*u + 2^(3*m + m/21)*7^(m+k) < 64^m := by
  have t := tiny (m:=m) (l:=m/21) (k:=k) (by omega) hk
  have z : 2 * (R*u) < 64^m := by
    have s : R*u < 2^n * 2^(3*m - m/21) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hu)
        (Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (by decide)))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left s (by decide : 0 < 2))
    rw [← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ,
        show 64^m = 2^(6*m) by rw [Nat.pow_mul]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem badIff (n : Nat) : (7^n / 2^n) % 2^n = 0 ↔ 7^n % 4^n < 2^n := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mul_pow, Nat.div_eq_zero_iff]
  change (_ = 0 ∨ 7^n % 4^n < 2^n) ↔ _
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem low :
    ∀ n : Nat, n < 384 → 3 ≤ n → (7^n / 2^n) % 2^n ≠ 0 := by
  decide +kernel

/-- If 7 divided the quotient, the previous exponent would fail too. -/
theorem primitiveQuotient {n : Nat}
    (prev : (7^n / 2^n) % 2^n ≠ 0)
    (bad : 7^(n+1) % 4^(n+1) < 2^(n+1)) :
    Nat.Coprime 7 (7^(n+1) / 4^(n+1)) := by
  let Q := 7^(n+1) / 4^(n+1)
  have nd : ¬ 7 ∣ Q := by
    rintro ⟨u,hu⟩
    have e : 7^(n+1) % 4^(n+1) + 4^(n+1)*Q = 7^(n+1) :=
      Nat.mod_add_div _ _
    conv at e =>
      lhs
      rhs
      rw [hu, Nat.pow_succ, Nat.mul_left_comm (4^n*4), Nat.mul_assoc (4^n)]
    conv at e =>
      rhs
      rw [Nat.pow_succ, Nat.mul_comm (7^n) 7]
    have d : 4^n * (4*u) ≤ 7^n := Nat.le_of_mul_le_mul_left
      (show 7*(4^n*(4*u)) ≤ 7*7^n by omega) (by decide)
    have t : 7^n - 4^n*(4*u) < 2^n := by
      rw [Nat.pow_succ (2:Nat)] at bad
      omega
    have y : 7^n = (7^n - 4^n*(4*u)) + 4^n*(4*u) := (Nat.sub_add_cancel d).symm
    apply prev
    rw [badIff, y, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_left (by decide : 2≤4) _))]
    exact t
  have g : Nat.gcd 7 Q ∣ 7 := Nat.gcd_dvd_left ..
  have f : ∀ i : Nat, i < 8 → i ∣ 7 → i = 1 ∨ i = 7 := by decide +kernel
  rcases f _ (by have := Nat.le_of_dvd (by decide : 0<7) g; omega) g with h|h
  · exact h
  · have d : Nat.gcd 7 Q ∣ Q := Nat.gcd_dvd_right ..
    rw [h] at d
    exact False.elim (nd d)

/-- Rigidity holds simultaneously on a whole interval. -/
theorem band {n m u v : Nat} (hn : 384 ≤ n)
    (bad : 7^n % 4^n < 2^n) (hp : Nat.Coprime 7 (7^n / 4^n))
    (lo : n/3 - n/3/128 ≤ m) (hi : m ≤ n/3)
    (hu : u ≤ 2^(3*m - m/21)) (cop : Nat.Coprime u v)
    (s : 49^m*u ≤ 64^m*v + 2^(3*m + m/21))
    (t : 64^m*v ≤ 49^m*u + 2^(3*m + m/21)) :
    u = 7^(n - 2*m) := by
  let k := n - 3*m
  have nk : n = 3*m + k := by unfold k; omega
  have hk : k < m/21 := by unfold k; omega
  have ex : n - 2*m = m + k := by omega
  rw [ex]
  apply forceDenom (A:=49^m) (B:=64^m) (P:=4^k*(7^n / 4^n))
    (R:=7^n % 4^n) _ _ cop s t (determinantBound nk hk bad hu)
  · rw [show 49^m = 7^(2*m) by rw [Nat.pow_mul], ← Nat.pow_add,
      show 2*m+(m+k)=n by omega, ← Nat.mul_assoc,
      show 64^m = 4^(3*m) by rw [Nat.pow_mul], ← Nat.pow_add, ← nk, Nat.add_comm]
    exact (Nat.mod_add_div _ _).symm
  · apply Nat.Coprime.pow_left
    exact Nat.coprime_mul_iff_right.mpr
      ⟨Nat.Coprime.pow_right _ (by decide : Nat.Coprime 7 4), hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_mse_214319.main := by
  intro h₁ h₂ n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn bad
    by_cases small : n < 384
    · exact low n small hn bad
    have large : 384 ≤ n := by omega
    have hp : Nat.Coprime 7 (7^n / 4^n) := by
      cases n with
      | zero => omega
      | succ n => exact primitiveQuotient (ih n (by omega) (by omega)) ((badIff _).mp bad)
    have h := (badIff _).mp bad
    have hM : 128 ≤ n/3 := by omega
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with even|odd
    · obtain ⟨m,u,v,lo,hi,_,hu,cop,s,t,last⟩ := h₁ _ hM
      have d := band large h hp lo hi hu cop s t
      have div : 7^m ∣ u := by rw [d]; exact Nat.pow_dvd_pow _ (by omega)
      apply last div (7^(n/2 - m))
      rw [d, ← Nat.pow_mul, show n - 2*m = (n/2 - m)*2 by omega]
    · obtain ⟨m,u,v,lo,hi,_,hu,cop,s,t,last⟩ := h₂ _ hM
      have d := band large h hp lo hi hu cop s t
      have div : 7^m ∣ u := by rw [d]; exact Nat.pow_dvd_pow _ (by omega)
      apply last div (7^(n/2 - m))
      rw [d, ← Nat.pow_mul, ← Nat.pow_succ', show n - 2*m = (n/2 - m)*2 + 1 by omega]

end OMA.R_mse_214319_R2
