import OMAReductions.R_mo_134257_R1_H1_R1

-- Credit: @science-prince
-- Step mo-134257.R1.H1.R1.H1 of the reduction in PR #187120.
-- We prove more than the order-three implication: that branch is impossible.
-- We use only supports 3, 4, 5, 6, 7 and 8. No primality assumption on
-- the cyclotomic values and no multiplicity matching are needed.

namespace Cyclo47

def F3 (x : ℕ) := x ^ 2 + x + 1
def F4 (x : ℕ) := x ^ 2 + 1
def F5 (x : ℕ) := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
def F6 (x : ℕ) := x ^ 2 - x + 1
def F7 (x : ℕ) := x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1
def strip (p n : ℕ) := n / n.gcd p

theorem strip_mul (p n : ℕ) : n.gcd p * strip p n = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left n p)

theorem strip_pos (p : ℕ) {n : ℕ} (hn : 0 < n) : 0 < strip p n := by
  have h := strip_mul p n
  by_cases z : strip p n = 0
  · rw [z, Nat.mul_zero] at h; omega
  · omega

theorem strip_dvd (p n : ℕ) : strip p n ∣ n :=
  ⟨_, (strip_mul p n).symm.trans (Nat.mul_comm _ _)⟩

theorem strip_unit {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : strip p n = n := by
  have u := (hp.coprime_iff_not_dvd.mpr h).symm
  unfold strip
  rw [Nat.coprime_iff_gcd_eq_one.mp u, Nat.div_one]

theorem strip_exc {p n : ℕ} (h : ¬ p * p ∣ n) : ¬ p ∣ strip p n := by
  intro d
  have u := Nat.dvd_trans d (strip_dvd p n)
  have e := strip_mul p n
  rw [Nat.gcd_eq_right u] at e
  exact h (e ▸ Nat.mul_dvd_mul (Nat.dvd_refl p) d : p*p ∣ n)

theorem small (x m : ℕ) : x ≡ x % m [MOD m] := (Nat.mod_mod x m).symm

theorem mod3 {x y m : ℕ} (h : x ≡ y [MOD m]) : F3 x ≡ F3 y [MOD m] :=
  ((h.pow 2).add h).add_right 1

theorem mod4 {x y m : ℕ} (h : x ≡ y [MOD m]) : F4 x ≡ F4 y [MOD m] :=
  (h.pow 2).add_right 1

theorem mod5 {x y m : ℕ} (h : x ≡ y [MOD m]) : F5 x ≡ F5 y [MOD m] :=
  ((((h.pow 4).add (h.pow 3)).add (h.pow 2)).add h).add_right 1

theorem mod6 {x y m : ℕ} (h : x ≡ y [MOD m]) : F6 x ≡ F6 y [MOD m] := by
  have e : F6 x + x = F4 x := by
    have := Nat.le_self_pow (n:=2) (by decide) x; unfold F4 F6; omega
  have f : F6 y + y = F4 y := by
    have := Nat.le_self_pow (n:=2) (by decide) y; unfold F4 F6; omega
  have g := mod4 h
  rw [←e, ←f] at g
  exact h.add_right_cancel g

theorem mod7 {x y m : ℕ} (h : x ≡ y [MOD m]) : F7 x ≡ F7 y [MOD m] :=
  ((((((h.pow 6).add (h.pow 5)).add (h.pow 4)).add (h.pow 3)).add (h.pow 2)).add h).add_right 1

theorem nz3 (x : ℕ) : ¬ 3 ∣ strip 3 (F3 x) := by
  apply strip_exc
  rw [(mod3 (small x 9)).dvd_iff (Nat.dvd_refl 9)]
  exact (by decide +kernel : ∀ i : Fin 9, ¬ 9 ∣ F3 i.val) ⟨x % 9, Nat.mod_lt _ (by decide)⟩

theorem nz5 (x : ℕ) : ¬ 5 ∣ strip 5 (F5 x) := by
  apply strip_exc
  rw [(mod5 (small x 25)).dvd_iff (Nat.dvd_refl 25)]
  exact (by decide +kernel : ∀ i : Fin 25, ¬ 25 ∣ F5 i.val) ⟨x % 25, Nat.mod_lt _ (by decide)⟩

theorem nz6 (x : ℕ) : ¬ 3 ∣ strip 3 (F6 x) := by
  apply strip_exc
  rw [(mod6 (small x 9)).dvd_iff (Nat.dvd_refl 9)]
  exact (by decide +kernel : ∀ i : Fin 9, ¬ 9 ∣ F6 i.val) ⟨x % 9, Nat.mod_lt _ (by decide)⟩

theorem nz7 (x : ℕ) : ¬ 7 ∣ strip 7 (F7 x) := by
  apply strip_exc
  rw [(mod7 (small x 49)).dvd_iff (Nat.dvd_refl 49)]
  exact (by decide +kernel : ∀ i : Fin 49, ¬ 49 ∣ F7 i.val) ⟨x % 49, Nat.mod_lt _ (by decide)⟩

def B5 (q : ℕ) := q ^ 3 + 2 * q ^ 2 + 3 * q + 4
def B7 (q : ℕ) := q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 4 * q ^ 2 + 5 * q + 6

theorem cancel_strip {q p k B A : ℕ} (hp : p.Prime) (hB : ¬ p*p ∣ B)
    (h : p ^ k ∣ strip p A - 1) (ha : p ∣ A) (e : A-p = (q-1)*B) :
    p ^ k ∣ q-1 := by
  have v := strip_mul p A
  rw [Nat.gcd_eq_right ha] at v
  have d : p*(p^k) ∣ (q-1)*B := by
    rw [←e, ←v]
    have u := Nat.mul_dvd_mul (Nat.dvd_refl p) h
    rw [Nat.mul_sub, Nat.mul_one] at u
    exact u
  by_cases w : p ∣ B
  · obtain ⟨c,rfl⟩ := w
    have hc := mt (Nat.mul_dvd_mul_iff_left hp.pos).mpr hB
    rw [Nat.mul_left_comm, Nat.mul_dvd_mul_iff_left hp.pos] at d
    exact ((hp.coprime_iff_not_dvd.mpr hc).pow_left k).dvd_of_dvd_mul_right d
  · exact ((hp.coprime_iff_not_dvd.mpr w).pow_left k).dvd_of_dvd_mul_right
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)

theorem cancel_base {p q k n A : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    (h : p ^ k ∣ A-1) (e : (q-1)*(A-1) = q*(q^n-1)) :
    p ^ k ∣ q^n-1 := by
  apply ((hp.coprime_iff_not_dvd.mpr hq).pow_left k).dvd_of_dvd_mul_left
  rw [← e]
  exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)

theorem take3 {q k : ℕ} (hq : ¬ 3 ∣ q)
    (u : 3 ^ k ∣ strip 3 (F3 q)-1) (v : 3 ^ k ∣ strip 3 (F6 q)-1) :
    3 ^ k ∣ q^2-1 := by
  have w := Nat.le_self_pow (n:=2) (by decide) q
  by_cases d : 3 ∣ F3 q
  · have t : ¬ 3 ∣ F6 q := by
      rw [(mod3 (small q 3)).dvd_iff (Nat.dvd_refl 3)] at d
      rw [(mod6 (small q 3)).dvd_iff (Nat.dvd_refl 3)]
      exact (by decide +kernel : ∀ i : Fin 3, 3 ∣ F3 i.val → ¬3 ∣ F6 i.val)
         ⟨q%3, Nat.mod_lt _ (by decide)⟩ d
    rw [strip_unit (by decide : Nat.Prime 3) t] at v
    have z : 3 ^ k ∣ q-1 := by
      apply (((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hq).pow_left k).dvd_of_dvd_mul_left
      unfold F6 at v
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_two]
      rw [Nat.add_sub_cancel] at v
      exact v
    have e : q^2-1 = (q-1)*(q+1) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, ← Nat.pow_two]; omega
    rw [e]
    exact Nat.dvd_trans z (Nat.dvd_mul_right _ _)
  · rw [strip_unit (by decide : Nat.Prime 3) d] at u
    apply cancel_base (by decide : Nat.Prime 3) hq u
    unfold F3
    rw [Nat.add_sub_cancel, Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
    have z : q*(q^2+q) = q*q^2+q^2 := by grind only
    rw [z]; omega

theorem take5 {q k : ℕ} (hq : ¬ 5 ∣ q)
    (u : 5 ^ k ∣ strip 5 (F5 q)-1) :
    5 ^ k ∣ q^4-1 := by
  by_cases d : 5 ∣ F5 q
  · have t : ¬ 5*5 ∣ B5 q := by
      have h := small q 25
      have j : B5 q ≡ B5 (q%25) [MOD 25] := (((h.pow 3).add ((h.pow 2).mul_left 2)).add (h.mul_left 3)).add_right 4
      rw [(mod5 h).dvd_iff (by decide : 5 ∣ 25)] at d
      rw [j.dvd_iff (Nat.dvd_refl 25)]
      exact (by decide +kernel : ∀ i : Fin 25, 5 ∣ F5 i.val → ¬25 ∣ B5 i.val)
        ⟨q%25, Nat.mod_lt _ (by decide)⟩ d
    have e : F5 q-5 = (q-1)*B5 q := by
      rw [Nat.sub_mul, Nat.one_mul]
      have w : q*B5 q+5 = F5 q+B5 q := by unfold F5 B5; grind only
      omega
    have z := cancel_strip (by decide : Nat.Prime 5) t u d e
    have v : q^4-1 = (q-1)*(q^3+q^2+q+1) := by
      rw [Nat.sub_mul, Nat.one_mul]
      have w : q*(q^3+q^2+q+1) = q^4+(q^3+q^2+q) := by grind only
      omega
    rw [v]
    exact Nat.dvd_trans z (Nat.dvd_mul_right _ _)
  · rw [strip_unit (by decide : Nat.Prime 5) d] at u
    apply cancel_base (by decide : Nat.Prime 5) hq u
    unfold F5
    rw [Nat.add_sub_cancel, Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
    have z : q*(q^4+q^3+q^2+q) = q*q^4+(q^4+q^3+q^2) := by grind only
    rw [z]; omega

theorem take7 {q k : ℕ} (hq : ¬ 7 ∣ q)
    (u : 7 ^ k ∣ strip 7 (F7 q)-1) :
    7 ^ k ∣ q^6-1 := by
  by_cases d : 7 ∣ F7 q
  · have t : ¬ 7*7 ∣ B7 q := by
      have h := small q 49
      have j : B7 q ≡ B7 (q%49) [MOD 49] := (((((h.pow 5).add ((h.pow 4).mul_left 2)).add ((h.pow 3).mul_left 3)).add ((h.pow 2).mul_left 4)).add (h.mul_left 5)).add_right 6
      rw [(mod7 h).dvd_iff (by decide : 7 ∣ 49)] at d
      rw [j.dvd_iff (Nat.dvd_refl 49)]
      exact (by decide +kernel : ∀ i : Fin 49, 7 ∣ F7 i.val → ¬49 ∣ B7 i.val)
        ⟨q%49, Nat.mod_lt _ (by decide)⟩ d
    have e : F7 q-7 = (q-1)*B7 q := by
      rw [Nat.sub_mul, Nat.one_mul]
      have w : q*B7 q+7 = F7 q+B7 q := by unfold F7 B7; grind only
      omega
    have z := cancel_strip (by decide : Nat.Prime 7) t u d e
    have v : q^6-1 = (q-1)*(q^5+q^4+q^3+q^2+q+1) := by
      rw [Nat.sub_mul, Nat.one_mul]
      have w : q*(q^5+q^4+q^3+q^2+q+1) = q^6+(q^5+q^4+q^3+q^2+q) := by grind only
      omega
    rw [v]
    exact Nat.dvd_trans z (Nat.dvd_mul_right _ _)
  · rw [strip_unit (by decide : Nat.Prime 7) d] at u
    apply cancel_base (by decide : Nat.Prime 7) hq u
    unfold F7
    rw [Nat.add_sub_cancel, Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
    have z : q*(q^6+q^5+q^4+q^3+q^2+q) = q*q^6+(q^6+q^5+q^4+q^3+q^2) := by grind only
    rw [z]; omega

theorem support {P : ℕ → Prop} (one : P 1)
    (mul : ∀ a b, P a → P b → P (a*b)) {n : ℕ} (hn : 0 < n)
    (hp : ∀ s : ℕ, s.Prime → s ∣ n → P s) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n = 1
    · rw [e]; exact one
    obtain ⟨s,hs,w⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨k,hk⟩ := w
    have z := hs.one_lt
    have pos : 0 < k := by
      by_cases f : k = 0
      · rw [f,Nat.mul_zero] at hk; omega
      · omega
    have lt : k < n := by
      rw [hk]
      have a := Nat.mul_lt_mul_of_pos_right z pos
      rw [Nat.one_mul] at a; exact a
    have b := ih k lt pos (fun t ht u => hp t ht (by rw [hk];exact Nat.dvd_trans u (Nat.dvd_mul_left _ _)))
    have a := hp s hs ⟨k,hk⟩
    rw [hk]
    exact mul s k a b

def Shares (n m : ℕ) := ∀ s : ℕ, s.Prime → s ∣ n → s ∣ m

-- Exact period-characterization bridge: use only the multiplicative monoid of
-- ZMod until Fermat's theorem is needed. No unit coercion is implicit.
theorem orderBridge (s r k : ℕ) :
    orderOf (r : ZMod s) ∣ k ↔ r^k ≡ 1 [MOD s] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff,
      Nat.cast_pow, Nat.cast_one]

theorem period47 {s r a : ℕ} (hs : s.Prime) (e : r^a ≡ 1 [MOD s]) (ha : 0<a) :
    ∃ d, d ∣ s-1 ∧ ∀ k, d ∣ k ↔ r^k ≡ 1 [MOD s] := by
  letI : Fact s.Prime := ⟨hs⟩
  have hr : (r : ZMod s) ≠ 0 := by
    intro h
    have y := (orderBridge s r a).mpr e
    rw [orderOf_dvd_iff_pow_eq_one,h,zero_pow (Nat.ne_of_gt ha)] at y
    exact zero_ne_one y
  exact ⟨orderOf (r : ZMod s),
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr),orderBridge s r⟩

theorem shares {x y : ℕ} (hx : 0 < x) (h : x.primeFactors = y.primeFactors) : Shares x y := by
  intro s hs d
  have w := hs.mem_primeFactors d (Nat.ne_of_gt hx)
  rw [h] at w
  exact Nat.dvd_of_mem_primeFactors w

theorem step {p M d k : ℕ} (hp : p.Prime) (h : p^k ∣ M)
    (yes : d ∣ M*p) (no : ¬ d ∣ M) : p^(k+1) ∣ d := by
  obtain ⟨c,hc⟩ := yes
  have v : ¬ p ∣ c := by
    rintro ⟨u,rfl⟩
    apply no
    refine ⟨u, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
    rw [hc, Nat.mul_assoc, Nat.mul_comm p]
  apply ((hp.coprime_iff_not_dvd.mpr v).pow_left (k+1)).dvd_of_dvd_mul_right
  rw [←hc,Nat.pow_succ]
  exact Nat.mul_dvd_mul h (Nat.dvd_refl _)

theorem sweep {x r p u k : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hu : p^k ∣ u)
    (lift : ∀ s : ℕ, s.Prime → s ∣ x →
      r^(u*p) ≡ 1 [MOD s] ∧ ¬ r^u ≡ 1 [MOD s]) :
    p^(k+1) ∣ x-1 := by
  suffices h : x ≡ 1 [MOD p^(k+1)] from h.symm.dvd'
  apply support (P := fun t => t ≡ 1 [MOD p^(k+1)]) rfl _ hx
  · intro s hs w
    have f := lift s hs w
    obtain ⟨d,dd,H⟩ := period47 hs f.1 (by
      by_cases z : u = 0
      · have j := f.2;rw [z,Nat.pow_zero] at j; exact False.elim (j rfl)
      · exact Nat.mul_pos (Nat.pos_of_ne_zero z) hp.pos)
    have a := step hp hu ((H _).mpr f.1) (fun h => f.2 ((H _).mp h))
    exact ((Nat.modEq_iff_dvd' (Nat.le_of_lt hs.one_lt)).mpr (Nat.dvd_trans a dd)).symm
  · intro a b ha hb
    have g := ha.mul hb
    rw [Nat.one_mul] at g
    exact g

theorem diffEq {s y n : ℕ} (h : s ∣ y^n-1) (hy : 0 < y) : y^n ≡ 1 [MOD s] :=
  ((Nat.modEq_iff_dvd' (Nat.pow_pos hy)).mpr h).symm

theorem prime_avoid {s p A : ℕ} (hs : s.Prime) (hp : p.Prime)
    (w : s ∣ A) (no : ¬p ∣ A) : ¬s ∣ p := by
  intro d
  have e := (Nat.dvd_prime hp).mp d
  exact no ((e.resolve_left hs.ne_one) ▸ w)

theorem raise3 {q r b k : ℕ} (hr : 0 < r) (hk : 3^k ∣ b)
    (sh : Shares (strip 3 (F3 q)) (strip 3 (F3 (r^b)))) :
    3^(k+1) ∣ strip 3 (F3 q)-1 := by
  apply sweep (r:=r) (by decide : Nat.Prime 3) (strip_pos _ (Nat.succ_pos _)) hk
  intro s hs w
  have t := sh s hs w
  have m := Nat.dvd_trans t (strip_dvd _ _)
  constructor
  · rw [Nat.pow_mul]
    apply diffEq _ (Nat.pow_pos hr)
    have e (x : ℕ) : x^3-1 = (x-1)*F3 x := by
      rw [Nat.sub_mul,Nat.one_mul]
      have h : x*(F3 x)+1 = x^3+F3 x := by unfold F3;grind only
      omega
    rw [e]
    exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
  · intro h
    exact prime_avoid hs (by decide : Nat.Prime 3) t (nz3 _) (((mod3 h).dvd_iff (Nat.dvd_refl s)).mp m)

theorem raise5 {q r b k : ℕ} (hr : 0 < r) (hk : 5^k ∣ b)
    (sh : Shares (strip 5 (F5 q)) (strip 5 (F5 (r^b)))) :
    5^(k+1) ∣ strip 5 (F5 q)-1 := by
  apply sweep (r:=r) (by decide : Nat.Prime 5) (strip_pos _ (Nat.succ_pos _)) hk
  intro s hs w
  have t := sh s hs w
  have m := Nat.dvd_trans t (strip_dvd _ _)
  constructor
  · rw [Nat.pow_mul]
    apply diffEq _ (Nat.pow_pos hr)
    have e (x : ℕ) : x^5-1 = (x-1)*F5 x := by
      rw [Nat.sub_mul,Nat.one_mul]
      have h : x*(F5 x)+1 = x^5+F5 x := by unfold F5;grind only
      omega
    rw [e]
    exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
  · intro h
    exact prime_avoid hs (by decide : Nat.Prime 5) t (nz5 _) (((mod5 h).dvd_iff (Nat.dvd_refl s)).mp m)

theorem raise7 {q r b k : ℕ} (hr : 0 < r) (hk : 7^k ∣ b)
    (sh : Shares (strip 7 (F7 q)) (strip 7 (F7 (r^b)))) :
    7^(k+1) ∣ strip 7 (F7 q)-1 := by
  apply sweep (r:=r) (by decide : Nat.Prime 7) (strip_pos _ (Nat.succ_pos _)) hk
  intro s hs w
  have t := sh s hs w
  have m := Nat.dvd_trans t (strip_dvd _ _)
  constructor
  · rw [Nat.pow_mul]
    apply diffEq _ (Nat.pow_pos hr)
    have e (x : ℕ) : x^7-1 = (x-1)*F7 x := by
      rw [Nat.sub_mul,Nat.one_mul]
      have h : x*(F7 x)+1 = x^7+F7 x := by unfold F7;grind only
      omega
    rw [e]
    exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
  · intro h
    exact prime_avoid hs (by decide : Nat.Prime 7) t (nz7 _) (((mod7 h).dvd_iff (Nat.dvd_refl s)).mp m)

theorem raise6 {q r b k : ℕ} (hr : 0 < r) (hk : 3^k ∣ b)
    (sh : Shares (strip 3 (F6 q)) (strip 3 (F6 (r^b)))) :
    3^(k+1) ∣ strip 3 (F6 q)-1 := by
  have h2 := Nat.dvd_trans hk (Nat.dvd_mul_right b 2)
  apply sweep (r:=r) (by decide : Nat.Prime 3) (strip_pos _ (Nat.succ_pos _)) h2
  intro s hs w
  have t := sh s hs w
  have m := Nat.dvd_trans t (strip_dvd _ _)
  constructor
  · rw [Nat.mul_assoc, Nat.pow_mul]
    apply diffEq _ (Nat.pow_pos hr)
    have e (x : ℕ) : x^(2*3)-1 = (x^3-1)*(x+1)*F6 x := by
      have h := Nat.le_self_pow (n:=2) (by decide) x
      have f : (x+1)*F6 x = x^3+1 := by
        have v : F6 x + x = x^2+1 := by unfold F6; omega
        have g : (x+1)*F6 x + (x+1)*x = (x+1)*(x^2+1) := by
          rw [←Nat.mul_add,v]
        have t : (x+1)*(x^2+1) = x^3+1+(x+1)*x := by grind only
        omega
      rw [Nat.mul_assoc, f,Nat.sub_mul,Nat.one_mul]
      have j : x^3*(x^3+1) = x^(2*3)+x^3 := by grind only
      omega
    rw [e]
    exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
  · intro h
    rw [Nat.pow_mul] at h
    have u : F6 (r^b)+r^b = (r^b)^2+1 := by
      have w := Nat.le_self_pow (n:=2) (by decide) (r^b); unfold F6;omega
    have z : F6 (r^b) ≡ 0 [MOD s] := by
      exact (Nat.mod_eq_zero_of_dvd m).trans (Nat.zero_mod s).symm
    have g := h.add_right 1
    rw [←u, ← Nat.zero_add (1+1)] at g
    have j := z.add_left_cancel g
    exact prime_avoid hs (by decide : Nat.Prime 3) t (nz6 _) (((mod6 j).dvd_iff (Nat.dvd_refl s)).mp m)

theorem half4 {x : ℕ} (h : x%2=1) : 2 ∣ F4 x := by
  rw [(mod4 (small x 2)).dvd_iff (Nat.dvd_refl 2),h]
  decide

theorem odd4 {x : ℕ} (hx : x%2=1) : ¬2 ∣ (F4 x)/2 := by
  intro h
  have v := Nat.mul_dvd_mul (Nat.dvd_refl 2) h
  rw [Nat.mul_div_cancel' (half4 hx)] at v
  rw [(mod4 (small x 4)).dvd_iff (Nat.dvd_refl 4)] at v
  exact (by decide +kernel : ∀ i : Fin 4, ¬4∣ F4 i.val) ⟨x%4,Nat.mod_lt _ (by decide)⟩ v

theorem raise4 {q r b k : ℕ} (hq : q%2=1) (hr : r%2=1) (hk : 2^k ∣ b)
    (sh : Shares ((F4 q)/2) ((F4 (r^b))/2)) :
    2^(k+3) ∣ q^2-1 := by
  have hy : (r^b)%2=1 := by rw [Nat.pow_mod,hr,Nat.one_pow]
  have z := Nat.mul_div_cancel' (half4 hq)
  have v := Nat.mul_div_cancel' (half4 hy)
  have h2 : 2^(k+1) ∣ b*2 := by
    rw [Nat.pow_succ]; exact Nat.mul_dvd_mul hk (Nat.dvd_refl _)
  have W : 2^((k+1)+1) ∣ (F4 q)/2 - 1 := by
    have x : 0 < F4 q / 2 := by unfold F4 at *;omega
    apply sweep (r:=r) (by decide : Nat.Prime 2) x h2
    intro s hs w
    have t := sh s hs w
    have m : s ∣ F4 (r^b) := by rw [←v];exact Nat.dvd_trans t (Nat.dvd_mul_left _ _)
    constructor
    · rw [Nat.mul_assoc,Nat.pow_mul]
      apply diffEq _ (Nat.pow_pos (show 0 < r by omega))
      have e (x : ℕ) : x^(2*2)-1 = (x^2-1)*F4 x := by
        rw [Nat.sub_mul,Nat.one_mul]
        have h : x^2*F4 x+1 = x^(2*2)+F4 x := by unfold F4;grind only
        omega
      rw [e]
      exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
    · intro h
      rw [Nat.pow_mul] at h
      have d : s ∣ 2 := ((h.add_right 1).dvd_iff (Nat.dvd_refl s)).mp m
      exact prime_avoid hs (by decide : Nat.Prime 2) t (odd4 hy) d
  rw [Nat.pow_succ]
  have e : q^2-1 = (F4 q/2-1)*2 := by
    rw [Nat.sub_mul,Nat.one_mul];unfold F4 at *;omega
  rw [e]
  exact Nat.mul_dvd_mul W (Nat.dvd_refl _)

-- The small-order obstruction uses only the fourth and eighth supports.
-- In particular it excludes order three outright.
theorem clamped {q r A : ℕ} (hr : 1 < r) (hq : r < q) (h : r ∣ q-1)
    (d : q ∣ A) (u : r ∣ A-1) (pos : 0 < A) (top : A < (r+1)^2) :
    q = A := by
  obtain ⟨k,z⟩ := d
  have v : 0 < k := by
    by_cases t : k=0
    · rw [t,Nat.mul_zero] at z;omega
    · omega
  have a : 1 ≡ q [MOD r] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr h
  have b : A ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' pos).mpr u).symm
  rw [z] at b
  have m := (a.mul_right k).trans b
  rw [Nat.one_mul] at m
  have w := m.symm.dvd'
  have k' : k ≤ r := by
    by_cases e : r<k
    · have p : (r+1)^2 ≤ q*k := by rw [Nat.pow_two];exact Nat.mul_le_mul hq e
      omega
    · omega
  have j := Nat.eq_zero_of_dvd_of_lt w (by omega)
  rw [show k=1 by omega,Nat.mul_one] at z
  exact z.symm

theorem even_block {q r b : ℕ} (hr : 1 < r) (hr2 : r%2=1)
    (sh : Shares (F4 q / 2) (F4 (r^b) / 2)) (f : F4 r ∣ F4 q) (e : Even b) :
    False := by
  have pos : F4 r/2 ≠ 1 := by
    have : 2*2 ≤ r*r := Nat.mul_le_mul hr hr
    unfold F4
    rw [Nat.pow_two];omega
  obtain ⟨s,hs,w⟩ := Nat.exists_prime_and_dvd pos
  have t : ¬ s ∣ 2 := prime_avoid hs (by decide : Nat.Prime 2) w (odd4 hr2)
  have z : s ∣ F4 r := Nat.dvd_trans w (Nat.div_dvd_of_dvd (half4 hr2))
  have a : s ∣ F4 q/2 := by
    obtain ⟨k,hk⟩ := f
    have h : 2 ∣ F4 q := Nat.dvd_trans (half4 hr2) ⟨k,hk⟩
    have d := Nat.dvd_trans z (show F4 r ∣ F4 q from ⟨k,hk⟩)
    rw [←Nat.mul_div_cancel' h] at d
    exact (hs.coprime_iff_not_dvd.mpr t).dvd_of_dvd_mul_left d
  have hy : (r^b)%2=1 := by rw [Nat.pow_mod,hr2,Nat.one_pow]
  have y := Nat.dvd_trans (sh s hs a) (Nat.div_dvd_of_dvd (half4 hy))
  have d : s ∣ (r^2)^2-1 := by
    have g : (r^2)^2-1 = F4 r*(r^2-1) := by
      unfold F4;rw [Nat.mul_sub,Nat.mul_one]
      have j : (r^2+1)*r^2 = (r^2)^2+r^2 := by grind only
      omega
    rw [g];exact Nat.dvd_trans z (Nat.dvd_mul_right _ _)
  obtain ⟨k,u⟩ := e
  have v := (diffEq d (Nat.pow_pos (by omega))).pow k
  rw [←Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 (2*k), Nat.one_pow] at v
  unfold F4 at y
  rw [u, ←Nat.two_mul] at y
  apply t
  rw [←Nat.pow_mul] at y
  exact ((v.add_right 1).dvd_iff (Nat.dvd_refl s)).mp y

theorem odd_lift {x b : ℕ} (hx : 0 < x) (hb : Odd b) : x+1 ∣ x^b+1 := by
  obtain ⟨k,h⟩ := hb
  have d : x+1 ∣ x^2-1 := by
    have v : x^2-1 = (x-1)*(x+1) := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two];omega
    rw [v];exact Nat.dvd_mul_left _ _
  have w := (((diffEq d hx).pow k).mul_right x).add_right 1
  rw [←Nat.pow_mul,←Nat.pow_succ,Nat.one_pow,Nat.one_mul] at w
  rw [h]
  exact (w.dvd_iff (Nat.dvd_refl _)).mpr (Nat.dvd_refl _)

set_option maxHeartbeats 600000 in
theorem eight_identity (r : ℕ) :
    (3*r^3+4)*(F3 r ^ 4+1) =
    (3*r)*(F3 r ^ 4+1) +
    (3*r^7+12*r^6+27*r^5+40*r^4+40*r^3+28*r^2+10*r)*(r^4+1) + 8 := by
  unfold F3
  grind only

theorem odd_block {r b : ℕ} (hr : 1 < r) (hr2 : r%2=1)
    (sh : Shares (((r^b)^4+1)/2) ((F3 r ^ 4+1)/2))
    (e : Odd b) : False := by
  have h2 : r^2%2=1 := by rw [Nat.pow_mod,hr2,Nat.one_pow]
  have f : (r^2)^2 = r^4 := (Nat.pow_mul r 2 2).symm
  have a : 2 ∣ r^4+1 := by rw [← f];exact half4 h2
  have u : (r^4+1)/2 ≠ 1 := by
    have g := Nat.pow_le_pow_right (Nat.lt_trans (by decide : 0<1) hr) (by decide : 2 ≤ 4)
    have v : 2*2 ≤ r*r := Nat.mul_le_mul hr hr
    rw [Nat.pow_two] at g;omega
  obtain ⟨s,hs,w⟩ := Nat.exists_prime_and_dvd u
  have t : ¬ s ∣ 2 := by
    rw [← f] at w
    exact prime_avoid hs (by decide : Nat.Prime 2) w (odd4 h2)
  have d := Nat.dvd_trans w (Nat.div_dvd_of_dvd a)
  have y : r^4+1 ∣ (r^b)^4+1 := by
    rw [←Nat.pow_mul,Nat.mul_comm b,Nat.pow_mul]
    exact odd_lift (Nat.pow_pos (by omega)) e
  have k := Nat.dvd_trans d y
  rw [← Nat.mul_div_cancel' (Nat.dvd_trans a y)] at k
  have l := sh s hs ((hs.coprime_iff_not_dvd.mpr t).dvd_of_dvd_mul_left k)
  have g : F3 r%2=1 := by
    have h := mod3 (small r 2)
    rw [hr2] at h
    exact h
  have j : 2 ∣ F3 r ^ 4+1 := by
    rw [(show F3 r ^ 4 = ((F3 r)^2)^2 from Nat.pow_mul _ 2 2)]
    exact half4 (x:=(F3 r)^2) (by rw [Nat.pow_mod,g,Nat.one_pow])
  have m := Nat.dvd_trans l (Nat.div_dvd_of_dvd j)
  have z := Nat.dvd_trans m (Nat.dvd_mul_left _ (3*r^3+4))
  rw [eight_identity r] at z
  have n := (Nat.dvd_add_iff_right (Nat.dvd_add (Nat.dvd_trans m (Nat.dvd_mul_left _ _))
             (Nat.dvd_trans d (Nat.dvd_mul_left _ _)))).mpr z
  exact t (hs.dvd_of_dvd_pow (show s ∣ 2^3 from n))

set_option maxHeartbeats 1200000 in
theorem minOrder {q r b d : ℕ} (hq : q.Prime) (hr : 1 < r) (hr2 : r%2=1)
    (hq2 : q%2=1) (rlt : r < q) (h : r ∣ q-1)
    (db : d ∣ b) (hb : 2 ≤ b)
    (H : ∀ k, d ∣ k ↔ r^k ≡ 1 [MOD q])
    (sh4 : Shares (F4 q/2) (F4 (r^b)/2))
    (sh8 : Shares (((r^b)^4+1)/2) ((q^4+1)/2)) :
    5 ≤ d ∧ d ≠ 6 := by
  have a : r+1 < q := by omega
  have n : ¬ q ∣ r+1 := Nat.not_dvd_of_pos_of_lt (by omega) a
  have m : ¬ q ∣ r-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have pos : 0 < r := by omega
  have two : ¬ d ∣ 2 := by
    intro j
    have w := ((H _).mp j).symm.dvd'
    have z : r^2-1 = (r-1)*(r+1) := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two];omega
    rw [z] at w
    exact n ((hq.coprime_iff_not_dvd.mpr m).dvd_of_dvd_mul_left w)
  have low : 3 ≤ d := by
    by_cases t : d=0
    · rw [t] at db
      have g := Nat.eq_zero_of_zero_dvd db; omega
    · by_cases f : d=1 ∨ d=2
      · rcases f with f|f <;> rw [f] at two <;> exact False.elim (two (by decide))
      · omega
  have cap : F3 r < (r+1)^2 := by
    have g : (r+1)^2 = F3 r+r := by unfold F3; grind only
    omega
  have top4 : F4 r < (r+1)^2 := by unfold F4;unfold F3 at cap;omega
  have top6 : F6 r < (r+1)^2 := by unfold F6;unfold F3 at cap;omega
  have three : d ≠ 3 := by
    intro t
    have w := ((H 3).mp (by rw [t] <;> exact Nat.dvd_refl _)).symm.dvd'
    have z : r^3-1 = (r-1)*F3 r := by
      rw [Nat.sub_mul,Nat.one_mul]
      have k : r*F3 r+1 = r^3+F3 r := by unfold F3;grind only
      omega
    rw [z] at w
    have v : r ∣ F3 r-1 := by
      unfold F3
      rw [Nat.add_sub_cancel, Nat.pow_two]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
    have f := clamped hr rlt h ((hq.coprime_iff_not_dvd.mpr m).dvd_of_dvd_mul_left w)
      v (Nat.succ_pos _) cap
    by_cases i : b%2=0
    · apply even_block hr hr2 sh4 _ (show Even b from ⟨b/2, by omega⟩)
      rw [f];exact ⟨F4 (r+1),by unfold F3 F4;grind only⟩
    · rw [f] at sh8
      exact odd_block hr hr2 sh8 ⟨b/2,by omega⟩
  have four : d ≠ 4 := by
    intro t
    have w := ((H 4).mp (by rw [t] <;> exact Nat.dvd_refl _)).symm.dvd'
    have z : r^4-1 = (r^2-1)*F4 r := by
      rw [Nat.sub_mul,Nat.one_mul]
      have k : r^2*F4 r+1 = r^4+F4 r := by unfold F4;grind only
      omega
    rw [z] at w
    have u : ¬ q ∣ r^2-1 := fun k => two ((H _).mpr (diffEq k pos))
    have v : r ∣ F4 r-1 := by
      unfold F4;rw [Nat.add_sub_cancel,Nat.pow_two];exact Nat.dvd_mul_right _ _
    have f := clamped hr rlt h ((hq.coprime_iff_not_dvd.mpr u).dvd_of_dvd_mul_left w)
      v (Nat.succ_pos _) top4
    have j := mod4 (small r 2)
    rw [hr2] at j
    have k : F4 r % 2 = 0 := j
    omega
  refine ⟨by omega, ?_⟩
  intro t
  have w := ((H 6).mp (by rw [t] <;> exact Nat.dvd_refl _)).symm.dvd'
  have z : r^6-1 = (r^3-1)*(r+1)*F6 r := by
    have f : (r+1)*F6 r = r^3+1 := by
      have v : F6 r + r = r^2+1 := by
        have j := Nat.le_self_pow (n:=2) (by decide) r;unfold F6;omega
      have g : (r+1)*F6 r + (r+1)*r = (r+1)*(r^2+1) := by rw [←Nat.mul_add,v]
      have k : (r+1)*(r^2+1) = r^3+1+(r+1)*r := by grind only
      omega
    rw [Nat.mul_assoc, f,Nat.sub_mul,Nat.one_mul]
    have j : r^3*(r^3+1) = r^6+r^3 := by grind only
    omega
  rw [z] at w
  have u : ¬ q ∣ r^3-1 := by
    intro v
    have k := (H 3).mpr (diffEq v pos)
    rw [t] at k;exact (by decide : ¬6∣3) k
  have v : r ∣ F6 r-1 := by
    unfold F6;rw [Nat.add_sub_cancel,Nat.pow_two]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
  have c := (hq.coprime_iff_not_dvd.mpr u).mul_right (hq.coprime_iff_not_dvd.mpr n)
  have f := clamped hr rlt h (c.dvd_of_dvd_mul_left w) v (Nat.succ_pos _) top6
  obtain ⟨j,hj⟩ := db
  apply even_block hr hr2 sh4 _ (show Even b from ⟨3*j,by rw [hj,t];omega⟩)
  rw [f]
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
  rw [hi]
  have y : F6 (1+i) = F3 i := by
    have k : (1+i)^2 = (i^2+i)+(1+i) := by grind only
    unfold F6 F3;rw [k,Nat.add_sub_cancel]
  rw [y]
  exact ⟨F4 i,by unfold F4 F3;grind only⟩

-- Quadratic reciprocity selects the two mod-three cases. The descent is
-- multiplicative, so equality of prime supports, not of valuations, suffices.
def SqAt (p a : ℕ) := ∃ k : ℕ, a ≡ k*k [MOD p]

theorem sqMul {p a b : ℕ} (ha : SqAt p a) (hb : SqAt p b) : SqAt p (a*b) := by
  obtain ⟨u,e⟩ := ha
  obtain ⟨v,f⟩ := hb
  exact ⟨u*v,by rw [show u*v*(u*v) = u*u*(v*v) by grind only]; exact e.mul f⟩

theorem sqCongr {p a b : ℕ} (h : a ≡ b [MOD p]) (ha : SqAt p a) : SqAt p b := by
  obtain ⟨u,e⟩ := ha
  exact ⟨u,h.symm.trans e⟩

theorem plus_six (q : ℕ) : q^3+1 = (q+1)*F6 q := by
  have v : F6 q + q = q^2+1 := by
    have j := Nat.le_self_pow (n:=2) (by decide) q;unfold F6;omega
  have g : (q+1)*F6 q + (q+1)*q = (q+1)*(q^2+1) := by rw [←Nat.mul_add,v]
  have k : (q+1)*(q^2+1) = q^3+1+(q+1)*q := by grind only
  omega

theorem simple3 {s q : ℕ} (hq : 0 < q) (h : s ∣ F3 q) : SqAt s q := by
  have z : q^3-1 = (q-1)*F3 q := by
    rw [Nat.sub_mul,Nat.one_mul]
    have k : q*F3 q+1 = q^3+F3 q := by unfold F3;grind only
    omega
  have w := Nat.dvd_trans h (Nat.dvd_mul_left _ (q-1))
  rw [←z] at w
  have e := (diffEq w hq).mul_right q
  rw [Nat.one_mul, show q^3*q = q^2*q^2 by grind only] at e
  exact ⟨q^2,e.symm⟩

theorem odd_poly (q : ℕ) : (¬ 2 ∣ F3 q) ∧ (¬ 2 ∣ F6 q) := by
  rw [(mod3 (small q 2)).dvd_iff (Nat.dvd_refl 2),
      (mod6 (small q 2)).dvd_iff (Nat.dvd_refl 2)]
  exact (by decide +kernel : ∀ i : Fin 2, (¬2∣F3 i.val) ∧ (¬2∣F6 i.val))
    ⟨q%2,Nat.mod_lt _ (by decide)⟩

theorem large {p q : ℕ} (hq : q.Prime) (hp : 1 < p) (lt : p < q) : ¬p ∣ q := by
  intro h
  have := (Nat.dvd_prime hq).mp h;omega

theorem last5 {q y : ℕ} (hq : ¬5∣q) (hq2 : q%2=1)
    (sh : Shares (F4 q/2) (F4 y/2)) (hy : y%5=4) :
    q%5=1 ∨ q%5=4 := by
  have nd : ¬ 5 ∣ F4 q := by
    intro d
    rw [← Nat.mul_div_cancel' (half4 hq2)] at d
    have w := sh 5 (by decide)
      ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left d)
    have v := Nat.mul_dvd_mul (Nat.dvd_refl 2) w
    have odd : F4 y%2=0 ∨ F4 y%2=1 := by omega
    have h := mod4 (small y 5)
    rw [hy] at h
    have j : F4 y % 5 = 2 := h
    omega
  rw [(mod4 (small q 5)).dvd_iff (Nat.dvd_refl 5)] at nd
  have h : ∀ i : Fin 5, i.val≠0 → ¬5∣F4 i.val → i.val=1 ∨ i.val=4 := by decide +kernel
  exact h ⟨q%5,Nat.mod_lt _ (by decide)⟩ (fun z => hq (Nat.dvd_of_mod_eq_zero z)) nd

set_option maxHeartbeats 700000 in
theorem last3
    (one : ∀ p s : ℕ, p.Prime → s.Prime → p%4=1 → s≠2 → (SqAt p s ↔ SqAt s p))
    (three : ∀ p s : ℕ, p.Prime → s.Prime → p%4=3 → s%4=3 → p≠s →
       (SqAt p s ↔ ¬SqAt s p))
    (sign6 : ∀ s q : ℕ, s.Prime → s ∣ F6 q → (SqAt s q ↔ s%4≠3))
    {q y : ℕ} (hq : q.Prime) (big : 23 ≤ q) (hy : y ≡ 1 [MOD q])
    (sh3 : Shares (strip 3 (F3 y)) (strip 3 (F3 q)))
    (sh6 : Shares (strip 3 (F6 y)) (strip 3 (F6 q))) :
    (q%8=1 ∧ y%3 ≠ 1 → q%3=1) ∧ (q%8=7 ∧ y%3=2 → q%3=2) := by
  have nd := large hq (by decide : 1<3) (by omega)
  have nz : q%3≠0 := fun d => nd (Nat.dvd_of_mod_eq_zero d)
  have s1 : SqAt q 1 := ⟨1,rfl⟩
  constructor
  · rintro ⟨h,t⟩
    have z : SqAt q (strip 3 (F3 y)) := by
      apply support s1 (fun _ _ => sqMul) (strip_pos _ (Nat.succ_pos _))
      intro s hs w
      have d := Nat.dvd_trans (sh3 s hs w) (strip_dvd _ _)
      have v : s ≠ 2 := by rintro rfl;exact (odd_poly q).1 d
      exact (one q s hq hs (by omega) v).mpr (simple3 (by omega) d)
    have j : ¬ 3 ∣ F3 y := by
      rw [(mod3 (small y 3)).dvd_iff (Nat.dvd_refl 3)]
      exact (by decide +kernel : ∀ i : Fin 3, i.val≠1 → ¬3∣F3 i.val)
        ⟨y%3,Nat.mod_lt _ (by decide)⟩ t
    rw [strip_unit (by decide : Nat.Prime 3) j] at z
    have v : SqAt q 3 := sqCongr (mod3 hy) z
    obtain ⟨k,g⟩ := (one q 3 hq (by decide) (by omega) (by decide)).mp v
    have f := (small k 3).mul (small k 3)
    have u : q%3 = (k%3*(k%3))%3 := g.trans f
    have B := (by decide +kernel : ∀ i : Fin 3, (i.val*i.val)%3 ≠ 2)
      ⟨k%3,Nat.mod_lt _ (by decide)⟩
    change (k%3*(k%3))%3 ≠ 2 at B
    omega
  · rintro ⟨h,t⟩
    have z : SqAt q (strip 3 (F6 y)) := by
      apply support s1 (fun _ _ => sqMul) (strip_pos _ (Nat.succ_pos _))
      intro s hs w
      have d := Nat.dvd_trans (sh6 s hs w) (strip_dvd _ _)
      have v : s ≠ 2 := by rintro rfl;exact (odd_poly q).2 d
      have a : ¬2 ∣ s := fun j => (show ¬(2=1 ∨ 2=s) by omega) ((Nat.dvd_prime hs).mp j)
      have e : s%2≠0 := fun j => a (Nat.dvd_of_mod_eq_zero j)
      by_cases u : s%4=1
      · exact (one s q hs hq u (by omega)).mp ((sign6 s q hs d).mpr (by omega))
      · have k : q≠s := by
          intro j;rw [←j] at d
          have f := ((mod6 (small q q)).dvd_iff (Nat.dvd_refl q)).mp d
          rw [Nat.mod_self] at f
          exact Nat.not_dvd_of_pos_of_lt (by decide : 0<1) (by omega : 1<q) f
        exact (three q s hq hs (by omega) (by omega) k).mpr
          (fun g => (sign6 s q hs d).mp g (by omega))
    have j : 3 ∣ F6 y := by
      rw [(mod6 (small y 3)).dvd_iff (Nat.dvd_refl 3),t]
      decide
    have W := strip_mul 3 (F6 y)
    rw [Nat.gcd_eq_right j] at W
    have v := (mod6 hy).mul_left 3
    rw [←W,← Nat.mul_assoc,show F6 1=1 by decide,Nat.mul_one] at v
    have g : SqAt q 3 := sqCongr v (sqMul (show SqAt q (3*3) from ⟨3,rfl⟩) z)
    have m := (three q 3 hq (by decide) (by omega) (by decide) (by omega)).mp g
    by_cases p : q%3=1
    · exact False.elim (m ⟨1,p⟩)
    · omega

theorem sqBridge {p : ℕ} [Fact p.Prime] (x : ℕ) : SqAt p x ↔ IsSquare (x : ZMod p) := by
  constructor
  · rintro ⟨u,h⟩
    have w := (ZMod.natCast_eq_natCast_iff x (u*u) p).mpr h
    rw [Nat.cast_mul] at w
    exact ⟨(u : ZMod p),w⟩
  · rintro ⟨u,h⟩
    refine ⟨u.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    exact h

theorem oneRec (p s : ℕ) (hp : p.Prime) (hs : s.Prime) (a : p%4=1) (b : s≠2) :
    SqAt p s ↔ SqAt s p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact s.Prime := ⟨hs⟩
  rw [sqBridge,sqBridge]
  exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one a b

theorem threeRec (p s : ℕ) (hp : p.Prime) (hs : s.Prime) (a : p%4=3)
    (b : s%4=3) (c : p≠s) : SqAt p s ↔ ¬SqAt s p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact s.Prime := ⟨hs⟩
  rw [sqBridge,sqBridge]
  exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three a b c

theorem signRec (s q : ℕ) (hs : s.Prime) (h : s ∣ F6 q) : SqAt s q ↔ s%4≠3 := by
  letI : Fact s.Prime := ⟨hs⟩
  have z : s ∣ q^3+1 := by
    rw [plus_six];exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)
  have j := (ZMod.natCast_eq_zero_iff _ _).mpr z
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at j
  have t : (q : ZMod s)^3 = -1 := eq_neg_of_add_eq_zero_left j
  rw [sqBridge, ← ZMod.exists_sq_eq_neg_one_iff]
  constructor
  · intro u
    rw [← t]
    exact IsSquare.pow 3 u
  · intro u
    have w := u.mul (IsSquare.sq ((q : ZMod s)^2))
    rw [←pow_mul, show 2*2 = 3+1 by decide, pow_succ,t] at w
    simpa only [neg_one_mul, neg_neg] using w

theorem order_and_bound {q r b d : ℕ} (hq : q.Prime) (e : r^b ≡ 1 [MOD q])
    (hb : 2 ≤ b) (H : ∀ k, d ∣ k ↔ r^k ≡ 1 [MOD q]) :
    d ∣ Nat.gcd b (q-1) := by
  obtain ⟨w,p,f⟩ := period47 hq e (by omega)
  exact Nat.dvd_gcd ((H _).mpr e) ((H _).mpr ((f _).mp p))

theorem notSix {d b : ℕ} (hd : 5 ≤ d) (h6 : d ≠ 6) (v : d ∣ b) : b ≠ 6 := by
  intro e
  obtain ⟨k,hk⟩ := v
  by_cases t : 2 ≤ k
  · have m := Nat.mul_le_mul hd t;omega
  · have w : k=0 ∨ k=1 := by omega
    rcases w with w|w <;> rw [w] at hk
    · rw [Nat.mul_zero] at hk;omega
    · rw [Nat.mul_one] at hk;omega

end Cyclo47

open Cyclo47

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_mo_134257_R1_H1_R1.H1 := by
  intro q r b hq hr hrOdd big hb hqr _hsize hy h8 _heven
  intro c u3 u4 u5 u6 u7 u8 _u10
  change (strip 3 (F3 q)).primeFactors = (strip 3 (F3 (r^b))).primeFactors at u3
  change (F4 q/2).primeFactors = (F4 (r^b)/2).primeFactors at u4
  change (strip 5 (F5 q)).primeFactors = (strip 5 (F5 (r^b))).primeFactors at u5
  change (strip 3 (F6 q)).primeFactors = (strip 3 (F6 (r^b))).primeFactors at u6
  change (strip 7 (F7 q)).primeFactors = (strip 7 (F7 (r^b))).primeFactors at u7
  change ((q^4+1)/2).primeFactors = (((r^b)^4+1)/2).primeFactors at u8
  have r2 : r%2=1 := by obtain ⟨k,t⟩ := hrOdd;omega
  have q2 : q%2=1 := by omega
  have rlt := Nat.le_of_dvd (show 0 < q-1 by omega) hqr
  have v : r^b ≡ 1 [MOD q] := diffEq hy hr.pos
  have a : 0 < F4 q/2 := by
    have m := Nat.le_self_pow (n:=2) (by decide) q;unfold F4;omega
  have t : 0 < ((r^b)^4+1)/2 := by
    have m := Nat.le_self_pow (n:=4) (by decide) (r^b)
    have l := Nat.pow_pos (n:=b) hr.pos;omega
  have n3 := large hq (by decide : 1<3) (by omega)
  have n5 := large hq (by decide : 1<5) (by omega)
  have n7 := large hq (by decide : 1<7) (by omega)
  have sh4 := shares a u4
  have z3 := last3 oneRec threeRec signRec hq big v
    (shares (strip_pos _ (Nat.succ_pos _)) u3.symm)
    (shares (strip_pos _ (Nat.succ_pos _)) u6.symm)
  have D := order_and_bound hq v hb (orderBridge q r)
  have db := Nat.dvd_trans D (Nat.gcd_dvd_left _ _)
  have z := minOrder hq hr.one_lt r2 q2 (by omega) hqr db hb (orderBridge q r)
    sh4 (shares t u8.symm)
  have low := z.1
  refine ⟨raise4 q2 r2 pow_padicValNat_dvd sh4, ?_, ?_, ?_, D, by omega, by omega, z.2,
    (fun x => False.elim (by omega)), Nat.le_trans low (Nat.le_of_dvd (by omega) db),
    notSix low z.2 db, z3.1, last5 n5 q2 sh4, z3.2⟩
  · exact take3 n3
      (raise3 hr.pos pow_padicValNat_dvd (shares (strip_pos _ (Nat.succ_pos _)) u3))
      (raise6 hr.pos pow_padicValNat_dvd (shares (strip_pos _ (Nat.succ_pos _)) u6))
  · exact take5 n5
      (raise5 hr.pos pow_padicValNat_dvd (shares (strip_pos _ (Nat.succ_pos _)) u5))
  · exact take7 n7
      (raise7 hr.pos pow_padicValNat_dvd (shares (strip_pos _ (Nat.succ_pos _)) u7))
