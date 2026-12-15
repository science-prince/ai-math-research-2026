import OMAReductions.R_mo_134257_R1_H2_R1

-- Credit: @science-prince
-- Step mo-134257.R1.H2.R1.H1 of the reduction in PR #187120.
-- Only supports 3,4,5,6,7,8 are needed. We reuse our elementary lifting
-- argument for the companion prime-base branch, then gain one additional
-- dyadic bit via reciprocity. No dependency on a sibling proof file.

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

theorem plus_six (q : ℕ) : q^3+1 = (q+1)*F6 q := by
  have v : F6 q + q = q^2+1 := by
    have j := Nat.le_self_pow (n:=2) (by decide) q;unfold F6;omega
  have g : (q+1)*F6 q + (q+1)*q = (q+1)*(q^2+1) := by rw [←Nat.mul_add,v]
  have k : (q+1)*(q^2+1) = q^3+1+(q+1)*q := by grind only
  omega

theorem odd_poly (q : ℕ) : (¬ 2 ∣ F3 q) ∧ (¬ 2 ∣ F6 q) := by
  rw [(mod3 (small q 2)).dvd_iff (Nat.dvd_refl 2),
      (mod6 (small q 2)).dvd_iff (Nat.dvd_refl 2)]
  exact (by decide +kernel : ∀ i : Fin 2, (¬2∣F3 i.val) ∧ (¬2∣F6 i.val))
    ⟨q%2,Nat.mod_lt _ (by decide)⟩

def F8 (x : ℕ) := x^4+1

def bare (m x : ℕ) := match m with
  | 3 => F3 x
  | 4 => F4 x
  | 5 => F5 x
  | 6 => F6 x
  | 7 => F7 x
  | 8 => F8 x
  | _ => x

def coeff (p m x : ℕ) := match m with
  | 3 => strip 3 (F3 x)
  | 4 => F4 x/2
  | 5 => strip 5 (F5 x)
  | 6 => strip 3 (F6 x)
  | 7 => strip 7 (F7 x)
  | 8 => F8 x/2
  | _ => p

def tests (m s x : ℕ) := if m=1 then x%s = 1%s else bare m x%s=0

def Filters (p x y : ℕ) :=
  ∀ m s, 1 ≤ m → m ≤ 8 → m ≠ 2 → s.Prime → s∣coeff p m x → tests m s y

theorem filters {p x y : ℕ} (hy : y ≡ 1 [MOD p]) (hy2 : y%2=1)
    (t3 : Shares (strip 3 (F3 x)) (strip 3 (F3 y)))
    (t4 : Shares (F4 x/2) (F4 y/2))
    (t5 : Shares (strip 5 (F5 x)) (strip 5 (F5 y)))
    (t6 : Shares (strip 3 (F6 x)) (strip 3 (F6 y)))
    (t7 : Shares (strip 7 (F7 x)) (strip 7 (F7 y)))
    (t8 : Shares (F8 x/2) (F8 y/2)) : Filters p x y := by
  intro m s l u w hs d
  have O : m=1 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases O with E|E|E|E|E|E|E <;> subst m
  · change s ∣ p at d
    change y%s=1%s
    rw [←Nat.mod_mod_of_dvd y d,←Nat.mod_mod_of_dvd 1 d]
    exact congrArg (·%s) hy
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t3 s hs d) (strip_dvd _ _))
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t4 s hs d) (Nat.div_dvd_of_dvd (half4 hy2)))
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t5 s hs d) (strip_dvd _ _))
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t6 s hs d) (strip_dvd _ _))
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t7 s hs d) (strip_dvd _ _))
  · have z : 2 ∣ F8 y := by
      unfold F8
      rw [show y^4=(y^2)^2 from Nat.pow_mul y 2 2]
      exact half4 (x:=y^2) (by rw [Nat.pow_mod,hy2,Nat.one_pow])
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (t8 s hs d) (Nat.div_dvd_of_dvd z))

theorem cycle {r d s : ℕ} (h : r^d % s = 1%s) (b : ℕ) :
    r^b ≡ r^(b%d) [MOD s] := by
  have u : r^d ≡ 1 [MOD s] := h
  have v := (u.pow (b/d)).mul_left (r^(b%d))
  rw [←Nat.pow_mul, ←Nat.pow_add, Nat.mod_add_div, Nat.one_pow, Nat.mul_one] at v
  exact v

theorem transport {m s x y : ℕ} (l : 1 ≤ m) (u : m ≤ 8) (w : m ≠ 2)
    (t : tests m s x) (h : x ≡ y [MOD s]) : tests m s y := by
  have O : m=1 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases O with E|E|E|E|E|E|E <;> subst m
  · exact Eq.trans (Eq.symm (show x%s=y%s from h)) t
  · exact Eq.trans (Eq.symm (show F3 x%s=F3 y%s from mod3 h)) t
  · exact Eq.trans (Eq.symm (show F4 x%s=F4 y%s from mod4 h)) t
  · exact Eq.trans (Eq.symm (show F5 x%s=F5 y%s from mod5 h)) t
  · exact Eq.trans (Eq.symm (show F6 x%s=F6 y%s from mod6 h)) t
  · exact Eq.trans (Eq.symm (show F7 x%s=F7 y%s from mod7 h)) t
  · exact Eq.trans (Eq.symm (show F8 x%s=F8 y%s from (h.pow 4).add_right 1)) t

def trial (p x r m s n t d : ℕ) : Bool := by
  letI _inst : ∀ (j k y : ℕ), Decidable (tests j k y) :=
    fun j k y => by unfold tests; split <;> infer_instance
  exact decide (1 ≤ m ∧ m ≤ 8 ∧ m ≠ 2 ∧ s.Prime ∧ s ∣ coeff p m x ∧
    1 ≤ n ∧ n ≤ 8 ∧ n ≠ 2 ∧ t.Prime ∧ t ∣ coeff p n x ∧
    0 < d ∧ r^d % s = 1 % s ∧ r^d % t = 1 % t ∧
    ∀ i : Fin d, ¬ (tests m s (r^i.val) ∧ tests n t (r^i.val)))

theorem forbid {p x r b : ℕ} (f : Filters p x (r^b)) (m s n t d : ℕ)
    (check : trial p x r m s n t d = true) : False := by
  letI _inst : ∀ (j k y : ℕ), Decidable (tests j k y) :=
    fun j k y => by unfold tests; split <;> infer_instance
  unfold trial at check
  obtain ⟨a1,a2,a3,a4,a5,b1,b2,b3,b4,b5,hd,u,v,k⟩ := of_decide_eq_true check
  exact k ⟨b%d,Nat.mod_lt b hd⟩
    ⟨transport a1 a2 a3 (f m s a1 a2 a3 a4 a5) (cycle u b),
      transport b1 b2 b3 (f n t b1 b2 b3 b4 b5) (cycle v b)⟩

-- When x < 47², primality and the parity restrictions leave a small list.
-- Each row is obstructed by one or two compatible-period tests. The periods
-- do not need to be minimal; the kernel checks them and every residue class.
set_option maxHeartbeats 1500000 in
theorem shortList (p : Fin 47) (a : Fin 8) (hp : p.val.Prime) (odd : p.val%2=1)
    (ha : 2 ≤ a.val) (lo : 25 ≤ p.val^a.val) (hi : p.val^a.val < 2209)
    (res : p.val^a.val%8=1 ∨ p.val^a.val%8=7) :
    (p.val=3 ∧ p.val^a.val=81) ∨
    (p.val=3 ∧ p.val^a.val=729) ∨
    (p.val=5 ∧ p.val^a.val=25) ∨
    (p.val=5 ∧ p.val^a.val=625) ∨
    (p.val=7 ∧ p.val^a.val=49) ∨
    (p.val=7 ∧ p.val^a.val=343) ∨
    (p.val=11 ∧ p.val^a.val=121) ∨
    (p.val=13 ∧ p.val^a.val=169) ∨
    (p.val=17 ∧ p.val^a.val=289) ∨
    (p.val=19 ∧ p.val^a.val=361) ∨
    (p.val=23 ∧ p.val^a.val=529) ∨
    (p.val=29 ∧ p.val^a.val=841) ∨
    (p.val=31 ∧ p.val^a.val=961) ∨
    (p.val=37 ∧ p.val^a.val=1369) ∨
    (p.val=41 ∧ p.val^a.val=1681) ∨
    (p.val=43 ∧ p.val^a.val=1849) := by
  revert p a
  decide +kernel

theorem block81 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣81-1) (f : Filters 3 81 (r^b)) : False := by
  rw [show 81-1 = 2*(2*(2*(2*(5)))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 5)] at h
  have a := hr.one_lt
  have t : r=5 := by omega
  subst r
  exact forbid f 3 13 3 13 4 (by decide +kernel)

theorem block729 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣729-1) (f : Filters 3 729 (r^b)) : False := by
  rw [show 729-1 = 2*(2*(2*(7*(13)))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 7), Nat.dvd_prime (by decide : Nat.Prime 13)] at h
  have a := hr.one_lt
  have t : r=7 ∨ r=13 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 7 43 7 43 6 (by decide +kernel)
  · exact forbid f 8 17 8 17 4 (by decide +kernel)

theorem block25 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣25-1) (f : Filters 5 25 (r^b)) : False := by
  rw [show 25-1 = 2*(2*(2*(3))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3)] at h
  have a := hr.one_lt
  have t : r=3 := by omega
  subst r
  exact forbid f 1 5 8 17 16 (by decide +kernel)

theorem block625 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣625-1) (f : Filters 5 625 (r^b)) : False := by
  rw [show 625-1 = 2*(2*(2*(2*(3*(13))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 13)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=13 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 5 41 5 41 8 (by decide +kernel)
  · exact forbid f 3 7 3 7 2 (by decide +kernel)

theorem block49 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣49-1) (f : Filters 7 49 (r^b)) : False := by
  rw [show 49-1 = 2*(2*(2*(2*(3)))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3)] at h
  have a := hr.one_lt
  have t : r=3 := by omega
  subst r
  exact forbid f 6 13 6 13 3 (by decide +kernel)

theorem block343 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣343-1) (f : Filters 7 343 (r^b)) : False := by
  rw [show 343-1 = 2*(3*(3*(19))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 19)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=19 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 4 13 4 13 3 (by decide +kernel)
  · exact forbid f 4 5 4 5 2 (by decide +kernel)

theorem block121 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣121-1) (f : Filters 11 121 (r^b)) : False := by
  rw [show 121-1 = 2*(2*(2*(3*(5)))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=5 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 6 13 6 13 3 (by decide +kernel)
  · exact forbid f 6 13 6 13 4 (by decide +kernel)

theorem block169 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣169-1) (f : Filters 13 169 (r^b)) : False := by
  rw [show 169-1 = 2*(2*(2*(3*(7)))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 7)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=7 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 3 61 3 61 10 (by decide +kernel)
  · exact forbid f 3 157 3 157 52 (by decide +kernel)

theorem block289 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣289-1) (f : Filters 17 289 (r^b)) : False := by
  rw [show 289-1 = 2*(2*(2*(2*(2*(3*(3)))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3)] at h
  have a := hr.one_lt
  have t : r=3 := by omega
  subst r
  exact forbid f 3 307 3 307 34 (by decide +kernel)

theorem block361 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣361-1) (f : Filters 19 361 (r^b)) : False := by
  rw [show 361-1 = 2*(2*(2*(3*(3*(5))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=5 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 6 13 6 13 3 (by decide +kernel)
  · exact forbid f 6 13 6 13 4 (by decide +kernel)

theorem block529 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣529-1) (f : Filters 23 529 (r^b)) : False := by
  rw [show 529-1 = 2*(2*(2*(2*(3*(11))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 11)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=11 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 5 41 5 41 8 (by decide +kernel)
  · exact forbid f 3 13 6 37 12 (by decide +kernel)

theorem block841 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣841-1) (f : Filters 29 841 (r^b)) : False := by
  rw [show 841-1 = 2*(2*(2*(3*(5*(7))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=5 ∨ r=7 := by omega
  rcases t with t|t|t <;> subst r
  · exact forbid f 6 61 6 61 10 (by decide +kernel)
  · exact forbid f 3 13 3 13 4 (by decide +kernel)
  · exact forbid f 6 37 6 37 9 (by decide +kernel)

theorem block961 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣961-1) (f : Filters 31 961 (r^b)) : False := by
  rw [show 961-1 = 2*(2*(2*(2*(2*(2*(3*(5))))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=5 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 5 41 5 41 8 (by decide +kernel)
  · exact forbid f 1 31 3 7 6 (by decide +kernel)

theorem block1369 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣1369-1) (f : Filters 37 1369 (r^b)) : False := by
  rw [show 1369-1 = 2*(2*(2*(3*(3*(19))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 19)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=19 := by omega
  rcases t with t|t <;> subst r
  · exact forbid f 6 13 6 13 3 (by decide +kernel)
  · exact forbid f 3 7 8 17 24 (by decide +kernel)

theorem block1681 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣1681-1) (f : Filters 41 1681 (r^b)) : False := by
  rw [show 1681-1 = 2*(2*(2*(2*(3*(5*(7)))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=5 ∨ r=7 := by omega
  rcases t with t|t|t <;> subst r
  · exact forbid f 6 13 6 13 3 (by decide +kernel)
  · exact forbid f 6 13 6 13 4 (by decide +kernel)
  · exact forbid f 7 43 7 43 6 (by decide +kernel)

theorem block1849 {r b : ℕ} (hr : r.Prime) (o : r%2=1)
    (h : r∣1849-1) (f : Filters 43 1849 (r^b)) : False := by
  rw [show 1849-1 = 2*(2*(2*(3*(7*(11))))) by decide] at h
  simp only [hr.dvd_mul, Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 7), Nat.dvd_prime (by decide : Nat.Prime 11)] at h
  have a := hr.one_lt
  have t : r=3 ∨ r=7 ∨ r=11 := by omega
  rcases t with t|t|t <;> subst r
  · exact forbid f 1 43 3 13 42 (by decide +kernel)
  · exact forbid f 1 43 3 13 12 (by decide +kernel)
  · exact forbid f 4 17 4 193 64 (by decide +kernel)

set_option maxHeartbeats 1500000 in
theorem bigBase {p a r b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : p%2=1) (orr : r%2=1) (ha : 2 ≤ a)
    (lo : 25 ≤ p^a) (res : p^a%8=1 ∨ p^a%8=7)
    (d : r∣p^a-1) (f : Filters p (p^a) (r^b)) : 2209 ≤ p^a := by
  by_cases h : 2209 ≤ p^a
  · exact h
  have p1 := hp.one_lt
  have p47 : p < 47 := by
    by_cases e : 47 ≤ p
    · exact False.elim (h (Nat.le_trans (Nat.pow_le_pow_left e 2)
        (Nat.pow_le_pow_right hp.pos ha)))
    · omega
  have a8 : a < 8 := by
    by_cases e : 8 ≤ a
    · have k := Nat.le_trans (Nat.pow_le_pow_left (by omega : 3 ≤ p) 8)
        (Nat.pow_le_pow_right hp.pos e)
      exact False.elim (h (Nat.le_trans (by decide : 2209 ≤ 3^8) k))
    · omega
  have z := shortList ⟨p,p47⟩ ⟨a,a8⟩ hp op ha lo (by exact Nat.lt_of_not_ge h) res
  change (p=3 ∧ p^a=81) ∨
    (p=3 ∧ p^a=729) ∨
    (p=5 ∧ p^a=25) ∨
    (p=5 ∧ p^a=625) ∨
    (p=7 ∧ p^a=49) ∨
    (p=7 ∧ p^a=343) ∨
    (p=11 ∧ p^a=121) ∨
    (p=13 ∧ p^a=169) ∨
    (p=17 ∧ p^a=289) ∨
    (p=19 ∧ p^a=361) ∨
    (p=23 ∧ p^a=529) ∨
    (p=29 ∧ p^a=841) ∨
    (p=31 ∧ p^a=961) ∨
    (p=37 ∧ p^a=1369) ∨
    (p=41 ∧ p^a=1681) ∨
    (p=43 ∧ p^a=1849) at z
  apply False.elim
  rcases z with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · rw [v] at d f;rw [u] at f;exact block81 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block729 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block25 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block625 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block49 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block343 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block121 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block169 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block289 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block361 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block529 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block841 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block961 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block1369 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block1681 hr orr d f
  · rw [v] at d f;rw [u] at f;exact block1849 hr orr d f

theorem tri_even {k b s r : ℕ} (hr : 0 < r) (hs : s.Prime)
    (hk : 2^k ∣ b) (nk : ¬2^(k+1)∣b)
    (w : s ∣ F4 (r^b)) (t : ¬ s ∣ 2) :
    s%4=1 ∧ ¬ s ∣ r ∧ 2^(k+2)∣s-1 ∧
      (r^(s/2) ≡ 1 [MOD s] ↔ 2^(k+3)∣s-1) := by
  have br : ¬ s ∣ r := by
    intro c
    have h : s ∣ (r^b)^2 := by
      have y : b≠0 := by rintro rfl;exact nk (Nat.dvd_zero _)
      have j := Nat.dvd_trans c (Nat.dvd_of_mod_eq_zero
        (show r^b%r=0 by rw [Nat.pow_mod,Nat.mod_self,Nat.zero_pow (Nat.pos_of_ne_zero y),Nat.zero_mod]))
      rw [Nat.pow_two];exact Nat.dvd_trans j (Nat.dvd_mul_left _ _)
    exact hs.ne_one ((Nat.dvd_one.mp ((Nat.dvd_add_iff_right h).mpr w)))
  have pos : 0 < b := by
    by_cases z : b=0
    · rw [z] at nk;exact False.elim (nk (Nat.dvd_zero _))
    · omega
  have h : r^(b*2*2) ≡ 1 [MOD s] := by
    rw [Nat.pow_mul, Nat.pow_mul]
    have y := Nat.pow_pos (n:=b) hr
    apply diffEq _ (Nat.pow_pos y)
    have e (x : ℕ) : (x^2)^2-1 = (x^2-1)*F4 x := by
      rw [Nat.sub_mul,Nat.one_mul]
      have j : x^2*F4 x+1 = (x^2)^2+F4 x := by unfold F4;grind only
      omega
    rw [e]
    exact Nat.dvd_trans w (Nat.dvd_mul_left _ _)
  have n : ¬r^(b*2) ≡ 1 [MOD s] := by
    intro a
    rw [Nat.pow_mul] at a
    exact t (((a.add_right 1).dvd_iff (Nat.dvd_refl s)).mp w)
  obtain ⟨d,dd,H⟩ := period47 hs h (by omega)
  have dh := (H _).mpr h
  have a : 2^(k+1)∣b*2 := by
    rw [Nat.pow_succ];exact Nat.mul_dvd_mul hk (Nat.dvd_refl _)
  have m := step (by decide : Nat.Prime 2) a dh (fun e => n ((H _).mp e))
  have c := Nat.dvd_trans m dd
  have l := hs.one_lt
  have z : 4 ∣ s-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2≤k+2)) c
  refine ⟨by omega,br,c,?_⟩
  rw [←H]
  constructor
  · intro g
    rw [show s-1=s/2*2 by omega,Nat.pow_succ]
    exact Nat.mul_dvd_mul (Nat.dvd_trans m g) (Nat.dvd_refl _)
  · intro g
    obtain ⟨v,e⟩ := dd
    have two : 2 ∣ v := by
      by_cases u : 2 ∣ v
      · exact u
      · rw [e] at g
        have f := ((((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr u).pow_left
          (k+3))).dvd_of_dvd_mul_right g
        have bad := Nat.dvd_trans f dh
        rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_right (by decide : 0<2),
            Nat.pow_succ,Nat.mul_dvd_mul_iff_right (by decide : 0<2)] at bad
        exact False.elim (nk bad)
    obtain ⟨j,f⟩ := two
    rw [f, Nat.mul_left_comm] at e
    exact ⟨j,by omega⟩

def SignPair (M : ℕ) (χ : ℕ → Int) (n : ℕ) :=
  (n ≡ 1 [MOD M*2] ∧ χ n = 1) ∨ (n ≡ M+1 [MOD M*2] ∧ χ n = -1)

theorem sign_mul {M : ℕ} (even : 2∣M) {χ : ℕ → Int}
    (mul : ∀ u v, χ (u*v) = χ u*χ v) (u v : ℕ)
    (a : SignPair M χ u) (b : SignPair M χ v) : SignPair M χ (u*v) := by
  rcases a with ⟨h,p⟩|⟨h,p⟩ <;> rcases b with ⟨g,q⟩|⟨g,q⟩
  · exact Or.inl ⟨by simpa only [Nat.one_mul] using h.mul g,by rw [mul,p,q] <;> decide⟩
  · exact Or.inr ⟨by simpa only [Nat.one_mul] using h.mul g,by rw [mul,p,q] <;> decide⟩
  · exact Or.inr ⟨by simpa only [Nat.mul_one] using h.mul g,by rw [mul,p,q] <;> decide⟩
  · refine Or.inl ⟨(h.mul g).trans ?_,by rw [mul,p,q] <;> decide⟩
    have f : (M+1)*(M+1)-1 = M*M+M*2 := by
      rw [show (M+1)*(M+1)=M*M+M*2+1 by grind only,Nat.add_sub_cancel]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).mpr
    rw [f]
    exact Nat.dvd_add (Nat.mul_dvd_mul (Nat.dvd_refl _) even) (Nat.dvd_refl _)

theorem sign_place {M s : ℕ} {χ : ℕ → Int}
    (s1 : 1 < s) (h : M ∣ s-1) (q : χ s=1 ∨ χ s= -1)
    (v : χ s=1 ↔ M*2 ∣ s-1) : SignPair M χ s := by
  rcases q with q|q
  · exact Or.inl ⟨((Nat.modEq_iff_dvd' (Nat.le_of_lt s1)).mpr (v.mp q)).symm,q⟩
  · refine Or.inr ⟨?_,q⟩
    have m := Nat.le_of_dvd (show 0 < s-1 by omega) h
    obtain ⟨c,z⟩ := h
    have off : ¬2∣c := fun t => (by
      have u := v.mpr (by rw [z];exact Nat.mul_dvd_mul (Nat.dvd_refl _) t)
      omega)
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega : M+1 ≤ s)).mpr
    rw [show s-(M+1)=s-1-M by omega, z, ← Nat.mul_sub_one]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (by omega)

set_option maxHeartbeats 700000 in
theorem extra_bit {r x b k : ℕ} (hr : r.Prime) (hr2 : r%2=1)
    (hx : 1<x) (hx2 : x%2=1) (rx : r∣x-1) (hk : 2^k ∣ b) (nk : ¬2^(k+1)∣b)
    (sh : Shares (F4 x/2) (F4 (r^b)/2))
    (χ : ℕ → Int) (mul : ∀ u v, χ (u*v) = χ u*χ v)
    (one : ∀ n, n ≡ 1 [MOD r] → χ n = 1)
    (recip : ∀ s : ℕ, s.Prime → s%4=1 → ¬ s∣r →
      (χ s=1 ∨ χ s= -1) ∧ (χ s=1 ↔ r^(s/2) ≡ 1 [MOD s])) :
    2^(k+4) ∣ x^2-1 := by
  have hy : (r^b)%2=1 := by rw [Nat.pow_mod,hr2,Nat.one_pow]
  have z := Nat.mul_div_cancel' (half4 hx2)
  have v := Nat.mul_div_cancel' (half4 hy)
  have a : 0 < F4 x / 2 := by unfold F4 at *;omega
  have P : SignPair (2^(k+2)) χ (F4 x/2) := by
    refine support (P:=SignPair _ χ) (Or.inl ⟨rfl,one 1 rfl⟩)
      (sign_mul (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k+2)) mul) a ?_
    intro s hs w
    have t := sh s hs w
    have g := prime_avoid hs (by decide : Nat.Prime 2) t (odd4 hy)
    have d := Nat.dvd_trans t (Nat.div_dvd_of_dvd (half4 hy))
    obtain ⟨s4,sr,E,e⟩ := tri_even hr.pos hs hk nk d g
    obtain ⟨q,f⟩ := recip s hs s4 sr
    exact sign_place hs.one_lt E q (f.trans e)
  have t : F4 x/2 ≡ 1 [MOD r] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' a).mpr
    have c : ¬ r∣2 := (fun h => by have j := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
                                   have := hr.one_lt;omega)
    apply (hr.coprime_iff_not_dvd.mpr c).dvd_of_dvd_mul_left
    rw [Nat.mul_sub,Nat.mul_one,z]
    have j : x ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' (Nat.le_of_lt hx)).mpr rx).symm
    exact (mod4 j).symm.dvd'
  have p : F4 x/2 ≡ 1 [MOD 2^(k+2)*2] := by
    rcases P with a|a
    · exact a.1
    · have k1 := one _ t
      have k2 := a.2
      omega
  have e : x^2-1 = (F4 x/2-1)*2 := by
    rw [Nat.sub_mul,Nat.one_mul];unfold F4 at *;omega
  rw [e,Nat.pow_succ,Nat.pow_succ]
  exact Nat.mul_dvd_mul p.symm.dvd' (Nat.dvd_refl _)

theorem two_growth {p : ℕ} (hp : p%8=3 ∨ p%8=5) (k a : ℕ) :
    2^(k+4) ∣ (p^a)^2-1 → 2^(k+1) ∣ a := by
  have h2 : p%2=1 := by omega
  have h : p^2%16=9 := by
    have z := (small p 16).pow 2
    have v : ∀ i : Fin 16, i.val%8=3 ∨ i.val%8=5 → i.val^2%16=9 := by decide +kernel
    exact Eq.trans (show p^2%16=(p%16)^2%16 from z)
      (v ⟨p%16,Nat.mod_lt _ (by decide)⟩ (by change p%16%8=3 ∨ p%16%8=5; omega))
  have pos : 0<p := by omega
  have f (a : ℕ) (d : 16∣(p^a)^2-1) : 2 ∣ a := by
    by_cases t : 2 ∣ a
    · exact t
    · have g : p^2 ≡ 9 [MOD 16] := h
      have z := ((g.pow 2).trans (by rfl : 9^2 ≡ 1 [MOD 16])).pow (a/2)
      have w := z.mul g
      rw [← Nat.pow_mul,← Nat.pow_succ,show (2*(a/2)).succ=a by omega,←Nat.pow_mul,
          Nat.mul_comm 2 a,Nat.pow_mul,Nat.one_pow,Nat.one_mul] at w
      have v : 9 ≡ 1 [MOD 16] := w.symm.trans (diffEq d (Nat.pow_pos pos))
      exact False.elim ((by decide : ¬ 9%16=1%16) v)
  induction k generalizing a with
  | zero => exact f a
  | succ k ih =>
    intro d
    obtain ⟨b,rfl⟩ := f a (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4≤k+1+4)) d)
    have h' : p^b%2=1 := by
      rw [Nat.pow_mod,h2,Nat.one_pow]
    have j := Nat.mul_div_cancel' (half4 h')
    have v := odd4 h'
    have e (x : ℕ) : (x^2)^2-1 = (x^2-1)*F4 x := by
      rw [Nat.sub_mul,Nat.one_mul]
      have t : x^2*F4 x+1 = (x^2)^2+F4 x := by unfold F4;grind only
      omega
    rw [Nat.mul_comm 2 b,Nat.pow_mul,e,←j,Nat.mul_left_comm] at d
    rw [show 2^(k+1+4)=2*2^(k+4) by
      rw [Nat.pow_succ, Nat.mul_comm], Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at d
    have cut := (((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr v).pow_left
      (k+4)).dvd_of_dvd_mul_right d
    rw [Nat.pow_succ,Nat.mul_comm 2 b]
    exact Nat.mul_dvd_mul (ih b cut) (Nat.dvd_refl _)

theorem force24 {p y a : ℕ} (hp : p%2=1) (ha : Even a)
    (res : y%8=1 ∨ y%8=7)
    (sh : Shares (strip 3 (F6 y)) (strip 3 (F6 (p^a)))) :
    y%24=1 ∨ y%24=9 ∨ y%24=23 := by
  have A : strip 3 (F6 y) ≡ 1 [MOD 4] := by
    apply support (P:=fun z => z ≡ 1 [MOD 4]) rfl _ (strip_pos _ (Nat.succ_pos _))
    · intro s hs w
      have d := Nat.dvd_trans (sh s hs w) (strip_dvd _ _)
      have ns : ¬ s∣2 := by
        intro t
        have u := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp t).resolve_left hs.ne_one
        rw [u] at d;exact (odd_poly _).2 d
      have m : s ∣ (p^a)^3+1 := by rw [plus_six];exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
      have n : ¬p^(a*3) ≡ 1 [MOD s] := by
        rw [Nat.pow_mul]
        intro h
        exact ns (((h.add_right 1).dvd_iff (Nat.dvd_refl s)).mp m)
      have v : p^(a*3*2) ≡ 1 [MOD s] := by
        rw [Nat.pow_mul, Nat.pow_mul]
        apply diffEq _ (Nat.pow_pos (Nat.pow_pos (by omega : 0 < p)))
        have z (x : ℕ) : x^2-1=(x-1)*(x+1) := by
          rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two];omega
        rw [z]
        exact Nat.dvd_trans m (Nat.dvd_mul_left _ _)
      have pos : 0 < a := by
        by_cases t : a=0
        · rw [t] at n;exact False.elim (n (by rw [Nat.zero_mul,Nat.pow_zero] <;> rfl))
        · omega
      obtain ⟨d0,k,H⟩ := period47 hs v (by omega)
      have b2 : 2^1∣a*3 := by obtain ⟨j,u⟩ := ha;omega
      have four := step (by decide : Nat.Prime 2) b2 ((H _).mpr v) (fun t=>n ((H _).mp t))
      exact ((Nat.modEq_iff_dvd' (Nat.le_of_lt hs.one_lt)).mpr (Nat.dvd_trans four k)).symm
    · intro u v l h;have t := l.mul h;rw [Nat.one_mul] at t;exact t
  have B := mod6 (small y 24)
  have c : F6 y%24=F6 (y%24)%24 := B
  by_cases d : 3∣F6 y
  · have u := strip_mul 3 (F6 y)
    rw [Nat.gcd_eq_right d] at u
    have w : F6 y%12=3 := by
      have t : strip 3 (F6 y)%4=1 := A;omega
    have z : ∀ i : Fin 24, i.val%8=1 ∨ i.val%8=7 → F6 i.val%12=3 →
        i.val=1 ∨ i.val=9 ∨ i.val=23 := by decide +kernel
    exact z ⟨y%24,Nat.mod_lt _ (by decide)⟩ (by change y%24%8=1 ∨ y%24%8=7;omega)
      (by change F6 (y%24)%12=3;omega)
  · rw [strip_unit (by decide : Nat.Prime 3) d] at A
    have w : F6 y%4=1 := A
    have z : ∀ i : Fin 24, i.val%8=1 ∨ i.val%8=7 → F6 i.val%4=1 → ¬3∣F6 i.val →
        i.val=1 ∨ i.val=9 ∨ i.val=23 := by decide +kernel
    exact z ⟨y%24,Nat.mod_lt _ (by decide)⟩ (by change y%24%8=1 ∨ y%24%8=7;omega)
      (by change F6 (y%24)%4=1;omega) (by rw [B.dvd_iff (by decide : 3∣24)] at d;exact d)

theorem pm_one {p r : ℕ} (hr : r.Prime) (d : r∣p^2-1) :
    r∣p-1 ∨ r∣p+1 := by
  have w : p^2-1=(p-1)*(p+1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two];omega
  exact hr.dvd_mul.mp (w ▸ d : r ∣ (p-1)*(p+1))

theorem below {p r : ℕ} (h : 1 < p) (hr : r.Prime) (op : p%2=1)
    (orr : r%2=1) (d : r∣p^2-1) : r<p := by
  rcases pm_one hr d with u|u
  · have w := Nat.le_of_dvd (by omega : 0 < p-1) u;omega
  · have w := Nat.le_of_dvd (by omega : 0 < p+1) u
    have v : r≠p := by
      intro e
      rw [e] at u
      have t := (Nat.dvd_add_iff_right (Nat.dvd_refl p)).mpr u
      have m := Nat.dvd_one.mp t;omega
    omega

theorem clamp2 {p r A : ℕ} (hr : r.Prime) (op : p%2=1) (orr : r%2=1)
    (hp : 47 ≤ p) (d : r∣p^2-1) (z : p ∣ A) (v : r ∣ A-1)
    (u : 0<A) (t : A ≤ F3 r) : p=A := by
  have lr := hr.one_lt
  have lt := below (by omega : 1<p) hr op orr d
  have top : A < (r+1)^2 := by
    have f : (r+1)^2 = F3 r+r := by unfold F3; grind only
    omega
  rcases pm_one hr d with m|m
  · exact clamped lr lt m z v u top
  · have pp : 2*r≤p+1 := by
      obtain ⟨j,g⟩ := m
      have b : 2≤j := by
        by_cases e : j=0 ∨ j=1
        · rcases e with e|e <;> rw [e] at g
          · rw [Nat.mul_zero] at g;omega
          · rw [Nat.mul_one] at g;omega
        · omega
      rw [g,Nat.mul_comm 2 r];exact Nat.mul_le_mul_left _ b
    obtain ⟨k,hk⟩ := z
    have w := Nat.dvd_trans m (Nat.dvd_mul_right _ k)
    have j := Nat.dvd_sub w v
    rw [Nat.add_mul,Nat.one_mul,←hk,show A+k-(A-1)=k+1 by omega] at j
    have l := Nat.le_of_dvd (Nat.succ_pos _) j
    have g := Nat.mul_le_mul_left p (show r-1 ≤ k by omega)
    rw [←hk,Nat.mul_sub,Nat.mul_one] at g
    unfold F3 at t
    by_cases L : 5 ≤ r
    · have B := Nat.mul_le_mul pp (Nat.le_refl (r-1))
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.one_mul] at B
      have h1 : 2*r*r = 2*(r^2) := by grind only
      have h2 : 5*r ≤ r^2 := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ L
      have h3 : p ≤ p*r := by
        have k1 := Nat.mul_le_mul_left p (Nat.le_of_lt lr)
        rw [Nat.mul_one] at k1;exact k1
      omega
    · have g3 : r=3 := by omega
      rw [g3] at t
      have k1 : p ≤ A := by rw [hk];exact Nat.le_of_dvd (by omega) (Nat.dvd_mul_right _ _)
      omega

theorem transferred {x p y : ℕ} (h : 1 < x) (o : x%2=1)
    (sh : Shares (F4 y/2) (F4 (p^2)/2)) (hp : p%2=1)
    (f : F4 x ∣ F4 y) :
    ∃ s : ℕ, s.Prime ∧ ¬s∣2 ∧ s∣F4 x ∧ s∣p^4+1 := by
  have pos : F4 x/2 ≠ 1 := by
    have : 2*2 ≤ x*x := Nat.mul_le_mul h h
    unfold F4; rw [Nat.pow_two];omega
  obtain ⟨s,hs,w⟩ := Nat.exists_prime_and_dvd pos
  have t : ¬ s ∣ 2 := prime_avoid hs (by decide : Nat.Prime 2) w (odd4 o)
  have z : s ∣ F4 x := Nat.dvd_trans w (Nat.div_dvd_of_dvd (half4 o))
  have a : s ∣ F4 y/2 := by
    have m := Nat.dvd_trans z f
    rw [← Nat.mul_div_cancel' (Nat.dvd_trans (half4 o) f)] at m
    exact (hs.coprime_iff_not_dvd.mpr t).dvd_of_dvd_mul_left m
  have v : p^2%2=1 := by rw [Nat.pow_mod,hp,Nat.one_pow]
  have m := Nat.dvd_trans (sh s hs a) (Nat.div_dvd_of_dvd (half4 v))
  rw [show p^4=(p^2)^2 from Nat.pow_mul p 2 2]
  exact ⟨s,hs,t,z,m⟩

theorem blockOdd3 {p r b : ℕ} (hr : 1<r) (op : p%2=1) (orr : r%2=1)
    (sh : Shares (F4 (r^b)/2) (F4 (p^2)/2)) (odd : Odd b) (v : p=F3 r) :
    False := by
  have d : F4 r ∣ F4 (r^b) := by
    unfold F4;rw [←Nat.pow_mul,Nat.mul_comm b,Nat.pow_mul]
    exact odd_lift (Nat.pow_pos (by omega)) odd
  obtain ⟨s,_,t,w,m⟩ := transferred hr orr sh op d
  rw [v] at m
  have f : F3 r ^ 4+1 = F4 r*(r^6+4*r^5+9*r^4+12*r^3+10*r^2+4*r)+2 := by
    unfold F3 F4;grind only
  rw [f] at m
  exact t ((Nat.dvd_add_iff_right (Nat.dvd_trans w (Nat.dvd_mul_right _ _))).mpr m)

set_option maxHeartbeats 600000 in
theorem eight_identity6 (r : ℕ) (h : 1<r) :
    (3*r+4)*(F6 r ^ 4+1) + (3*r^7+27*r^5+40*r^3+10*r)*(r^4+1) =
    (3*r^3)*(F6 r ^ 4+1) + (12*r^6+40*r^4+28*r^2)*(r^4+1) + 8 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
  rw [hi]
  have y : F6 (1+i) = F3 i := by
    have k : (1+i)^2 = (i^2+i)+(1+i) := by grind only
    unfold F6 F3;rw [k,Nat.add_sub_cancel]
  rw [y]
  unfold F3
  grind only

theorem blockSix {p r : ℕ} (hr : 1<r) (op : p%2=1) (orr : r%2=1)
    (sh : Shares (F4 (r^6)/2) (F4 (p^2)/2)) (v : p=F3 r ∨ p=F6 r) :
    False := by
  have d : F4 (r^2) ∣ F4 (r^6) := by
    have f : (r^6)^2 = ((r^2)^2)^3 := by grind only
    unfold F4;rw [f]
    exact odd_lift (Nat.pow_pos (Nat.pow_pos (by omega))) ⟨1,rfl⟩
  have a : 1 < r^2 := Nat.lt_of_lt_of_le hr (Nat.le_self_pow (by decide : 2≠0) _)
  have o : r^2%2=1 := by rw [Nat.pow_mod,orr,Nat.one_pow]
  obtain ⟨s,hs,t,w,m⟩ := transferred a o sh op d
  unfold F4 at w
  rw [←Nat.pow_mul] at w
  change s ∣ r^4+1 at w
  have j : s ∣ 8 := by
    rcases v with v|v <;> rw [v] at m
    · have z := Nat.dvd_trans m (Nat.dvd_mul_left _ (3*r^3+4))
      rw [eight_identity r] at z
      exact (Nat.dvd_add_iff_right (Nat.dvd_add (Nat.dvd_trans m (Nat.dvd_mul_left _ _))
        (Nat.dvd_trans w (Nat.dvd_mul_left _ _)))).mpr z
    · have z := Nat.dvd_add (Nat.dvd_trans m (Nat.dvd_mul_left _ (3*r+4)))
        (Nat.dvd_trans w (Nat.dvd_mul_left _ (3*r^7+27*r^5+40*r^3+10*r)))
      rw [eight_identity6 r hr] at z
      exact (Nat.dvd_add_iff_right (Nat.dvd_add (Nat.dvd_trans m (Nat.dvd_mul_left _ _))
        (Nat.dvd_trans w (Nat.dvd_mul_left _ _)))).mpr z
  exact t (hs.dvd_of_dvd_pow (show s ∣ 2^3 from j))

set_option maxHeartbeats 1400000 in
theorem orderCase {p r b d : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : p%2=1) (orr : r%2=1) (big : 47 ≤ p) (h : r ∣ p^2-1)
    (db : d ∣ b) (hb : 2 ≤ b)
    (H : ∀ k, d ∣ k ↔ r^k ≡ 1 [MOD p])
    (sh : Shares (F4 (r^b)/2) (F4 (p^2)/2)) :
    r < p ∧ 3 ≤ d ∧ 5 ≤ b ∧ b ≠ 6 ∧ (Odd b → 5 ≤ d) := by
  have rlt := below hp.one_lt hr op orr h
  have lowr := hr.one_lt
  have a : r+1 < p := by omega
  have n : ¬ p ∣ r+1 := Nat.not_dvd_of_pos_of_lt (by omega) a
  have m : ¬ p ∣ r-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have pos : 0 < r := by omega
  have two : ¬ d ∣ 2 := by
    intro j
    have w := ((H _).mp j).symm.dvd'
    have z : r^2-1 = (r-1)*(r+1) := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two];omega
    rw [z] at w
    exact n ((hp.coprime_iff_not_dvd.mpr m).dvd_of_dvd_mul_left w)
  have low : 3 ≤ d := by
    by_cases t : d=0
    · rw [t] at db
      have g := Nat.eq_zero_of_zero_dvd db; omega
    · by_cases f : d=1 ∨ d=2
      · rcases f with f|f <;> rw [f] at two <;> exact False.elim (two (by decide))
      · omega
  have top4 : F4 r ≤ F3 r := by unfold F4 F3;omega
  have top6 : F6 r ≤ F3 r := by unfold F6 F3;omega
  have three : d = 3 → p=F3 r := by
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
    exact clamp2 hr op orr big h ((hp.coprime_iff_not_dvd.mpr m).dvd_of_dvd_mul_left w)
      v (Nat.succ_pos _) (Nat.le_refl _)
  have four : d ≠ 4 := by
    intro t
    have w := ((H 4).mp (by rw [t] <;> exact Nat.dvd_refl _)).symm.dvd'
    have z : r^4-1 = (r^2-1)*F4 r := by
      rw [Nat.sub_mul,Nat.one_mul]
      have k : r^2*F4 r+1 = r^4+F4 r := by unfold F4;grind only
      omega
    rw [z] at w
    have u : ¬ p ∣ r^2-1 := fun k => two ((H _).mpr (diffEq k pos))
    have v : r ∣ F4 r-1 := by
      unfold F4;rw [Nat.add_sub_cancel,Nat.pow_two];exact Nat.dvd_mul_right _ _
    have f := clamp2 hr op orr big h ((hp.coprime_iff_not_dvd.mpr u).dvd_of_dvd_mul_left w)
      v (Nat.succ_pos _) top4
    have j := mod4 (small r 2)
    rw [orr] at j
    have k : F4 r % 2 = 0 := j
    omega
  have six : d=6 → p=F6 r := by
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
    have u : ¬ p ∣ r^3-1 := by
      intro v
      have k := (H 3).mpr (diffEq v pos)
      rw [t] at k;exact (by decide : ¬6∣3) k
    have v : r ∣ F6 r-1 := by
      unfold F6;rw [Nat.add_sub_cancel,Nat.pow_two]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
    have c := (hp.coprime_iff_not_dvd.mpr u).mul_right (hp.coprime_iff_not_dvd.mpr n)
    exact clamp2 hr op orr big h (c.dvd_of_dvd_mul_left w) v (Nat.succ_pos _) top6

  have O : Odd b → 5 ≤ d := by
    intro t
    have n3 : d≠3 := fun e => blockOdd3 lowr op orr sh t (three e)
    omega
  have lb := Nat.le_of_dvd (show 0 < b by omega) db
  have B3 : b≠3 := fun e => by have k := O ⟨1,e⟩;omega
  have B4 : b≠4 := by
    intro e
    have v : d=3 := by omega
    rw [v,e] at db;exact (by decide : ¬3∣4) db
  refine ⟨rlt, low, by omega, ?_, O⟩
  intro e
  rw [e] at sh db
  have v : d=3 ∨ d=6 := by
    by_cases k : d=5
    · rw [k] at db;exact False.elim ((by decide : ¬5∣6) db)
    · omega
  exact blockSix lowr op orr sh (v.imp three six)

theorem odd_exponent {p r a : ℕ} (hr : r.Prime) (hp : p%2=1)
    (orr : r%2=1) (d : r∣p^a-1) (lt : p^a < r^2) (ha : 2 ≤ a)
    (p1 : 1<p) : Odd a := by
  by_cases e : a%2=0
  · have w : a = a/2*2 := by omega
    have j : p^a=(p^(a/2))^2 := by
      rw [←Nat.pow_mul,←w]
    rw [j] at d lt
    have h : 1 < p^(a/2) :=
      Nat.lt_of_lt_of_le p1 (Nat.le_self_pow (by omega : a/2≠0) _)
    have f : p^(a/2)%2=1 := by rw [Nat.pow_mod,hp,Nat.one_pow]
    have c := below h hr f orr d
    exact False.elim (Nat.not_le_of_lt lt (Nat.pow_le_pow_left (Nat.le_of_lt c) 2))
  · exact ⟨a/2,by omega⟩

theorem reciprocity47 : ∀ (r : ℕ), r.Prime → r%2=1 →
    ∃ χ : ℕ → Int, (∀ u v, χ (u*v) = χ u*χ v) ∧
      (∀ n, n ≡ 1 [MOD r] → χ n = 1) ∧
      (∀ s : ℕ, s.Prime → s%4=1 → ¬s∣r →
        (χ s=1 ∨ χ s= -1) ∧ (χ s=1 ↔ r^(s/2) ≡ 1 [MOD s])) := by
  intro r hr odd
  letI : Fact r.Prime := ⟨hr⟩
  refine ⟨fun n => legendreSym r n, ?_, ?_, ?_⟩
  · intro u v
    dsimp only
    rw [Nat.cast_mul,legendreSym.mul]
  · intro n h
    have z := (ZMod.natCast_eq_natCast_iff n 1 r).mpr h
    rw [Nat.cast_one] at z
    have nz : (n : ZMod r) ≠ 0 := by rw [z];exact one_ne_zero
    exact (legendreSym.eq_one_iff' r nz).mpr (by rw [z];exact IsSquare.one)
  · intro s hs a nd
    letI : Fact s.Prime := ⟨hs⟩
    have nz : (r : ZMod s) ≠ 0 := fun h => nd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have ni : ((r : Int) : ZMod s) ≠ 0 := by rw [Int.cast_natCast];exact nz
    have eq := legendreSym.quadratic_reciprocity_one_mod_four a (by omega : r ≠ 2)
    dsimp only
    rw [eq]
    refine ⟨legendreSym.eq_one_or_neg_one s ni, ?_⟩
    rw [legendreSym.eq_one_iff' s nz, ZMod.euler_criterion s nz,
        ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]

theorem exact_two {n : ℕ} (hn : n≠0) : ¬2^(padicValNat 2 n+1)∣n := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact pow_succ_padicValNat_not_dvd hn

theorem other_prime {p d a : ℕ} (hp : p.Prime) (hd : d.Prime) (nd : p ≠ d) :
    ¬ d ∣ p^a := by
  intro w
  have z := ((Nat.dvd_prime hp).mp (hd.dvd_of_dvd_pow w)).resolve_left hd.ne_one
  exact nd z.symm

theorem square_size {p : ℕ} (h : 2209 ≤ p^2) : 47 ≤ p := by
  by_cases e : 47 ≤ p
  · exact e
  · have w := Nat.pow_le_pow_left (by omega : p≤46) 2
    omega

end Cyclo47

open Cyclo47

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_mo_134257_R1_H2_R1.H1 := by
  intro p a r b hp hr po ro ha hb lo rx lt py X Y
  intro c u3 u4 u5 u6 u7 u8 _u10
  change (strip 3 (F3 (p^a))).primeFactors = (strip 3 (F3 (r^b))).primeFactors at u3
  change (F4 (p^a)/2).primeFactors = (F4 (r^b)/2).primeFactors at u4
  change (strip 5 (F5 (p^a))).primeFactors = (strip 5 (F5 (r^b))).primeFactors at u5
  change (strip 3 (F6 (p^a))).primeFactors = (strip 3 (F6 (r^b))).primeFactors at u6
  change (strip 7 (F7 (p^a))).primeFactors = (strip 7 (F7 (r^b))).primeFactors at u7
  change (F8 (p^a)/2).primeFactors = (F8 (r^b)/2).primeFactors at u8
  have op : p%2=1 := by obtain ⟨k,h⟩ := po;omega
  have orr : r%2=1 := by obtain ⟨k,h⟩ := ro;omega
  have ox : p^a%2=1 := by omega
  have oy : r^b%2=1 := by omega
  have pos4 (x : ℕ) (h : 1<x) : 0 < F4 x/2 := by
    have m := Nat.le_self_pow (n:=2) (by decide) x;unfold F4;omega
  have pos8 : 0 < F8 (p^a)/2 := by
    have m := Nat.le_self_pow (n:=4) (by decide) (p^a);unfold F8;omega
  have t3 := shares (strip_pos _ (Nat.succ_pos _)) u3
  have t4 := shares (pos4 _ (by omega : 1<p^a)) u4
  have t5 := shares (strip_pos _ (Nat.succ_pos _)) u5
  have t6 := shares (strip_pos _ (Nat.succ_pos _)) u6
  have t7 := shares (strip_pos _ (Nat.succ_pos _)) u7
  have t8 := shares pos8 u8
  have v3 := shares (strip_pos _ (Nat.succ_pos _)) u3.symm
  have v4 := shares (pos4 _ (by omega : 1<r^b)) u4.symm
  have v5 := shares (strip_pos _ (Nat.succ_pos _)) u5.symm
  have v6 := shares (strip_pos _ (Nat.succ_pos _)) u6.symm
  have v7 := shares (strip_pos _ (Nat.succ_pos _)) u7.symm
  have x : p^a ≡ 1 [MOD r] := diffEq rx hp.pos
  have y : r^b ≡ 1 [MOD p] := diffEq py hr.pos
  have big := bigBase hp hr op orr ha lo X rx (filters y oy t3 t4 t5 t6 t7 t8)
  obtain ⟨R,Rm,R1,Rc⟩ := reciprocity47 r hr orr
  obtain ⟨P,Pm,P1,Pc⟩ := reciprocity47 p hp op
  have A := extra_bit hr orr (by omega : 1<p^a) ox rx pow_padicValNat_dvd
    (exact_two (by omega : b ≠ 0)) t4 R Rm R1 Rc
  have B := extra_bit hp op (by omega : 1<r^b) oy py pow_padicValNat_dvd
    (exact_two (by omega : a ≠ 0)) v4 P Pm P1 Pc
  refine ⟨A,B,?_,fun e => force24 op e Y v6,fun e => force24 orr e X t6,
      ?_,?_,?_,?_,?_,?_,?_,?_,big⟩
  · rintro ⟨i,j⟩
    by_cases d : padicValNat 2 a ≤ padicValNat 2 b
    · have f := Nat.dvd_trans (Nat.pow_dvd_pow 2
        (by omega : padicValNat 2 a + 4 ≤ padicValNat 2 b + 4)) A
      exact exact_two (by omega : a ≠ 0) (two_growth i _ a f)
    · have f := Nat.dvd_trans (Nat.pow_dvd_pow 2
        (by omega : padicValNat 2 b + 4 ≤ padicValNat 2 a + 4)) B
      exact exact_two (by omega : b ≠ 0) (two_growth j _ b f)
  · intro i;exact take3 (other_prime hp (by decide : Nat.Prime 3) i)
      (raise3 hr.pos pow_padicValNat_dvd t3) (raise6 hr.pos pow_padicValNat_dvd t6)
  · intro i;exact take3 (other_prime hr (by decide : Nat.Prime 3) i)
      (raise3 hp.pos pow_padicValNat_dvd v3) (raise6 hp.pos pow_padicValNat_dvd v6)
  · intro i;exact take5 (other_prime hp (by decide : Nat.Prime 5) i)
      (raise5 hr.pos pow_padicValNat_dvd t5)
  · intro i;exact take5 (other_prime hr (by decide : Nat.Prime 5) i)
      (raise5 hp.pos pow_padicValNat_dvd v5)
  · intro i;exact take7 (other_prime hp (by decide : Nat.Prime 7) i)
      (raise7 hr.pos pow_padicValNat_dvd t7)
  · intro i;exact take7 (other_prime hr (by decide : Nat.Prime 7) i)
      (raise7 hp.pos pow_padicValNat_dvd v7)
  · intro e
    rw [e] at big rx v4
    have d := (orderBridge p r b).mpr y
    obtain ⟨z,w,k,m,_⟩ := orderCase hp hr op orr (square_size big) rx d hb
      (orderBridge p r) v4
    exact ⟨z,w,k,m⟩
  · intro e
    rw [e] at lt py t4
    have d := (orderBridge r p a).mpr x
    have s := odd_exponent hr op orr rx lt ha hp.one_lt
    obtain ⟨z,_,k,_,m⟩ := orderCase hr hp orr op (square_size (Nat.le_trans big
      (Nat.le_of_lt lt))) py d ha (orderBridge r p) t4
    exact ⟨z,s,k,m s⟩
