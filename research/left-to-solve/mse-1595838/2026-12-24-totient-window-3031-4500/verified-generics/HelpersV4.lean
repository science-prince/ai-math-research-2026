import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

namespace OMA.P_FibAdjacent3031to4500
open Finset

private def smallT (B a : ℕ) : ℚ :=
  (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ B), (1 - (p : ℚ)⁻¹)

private def sizeC (B u v : ℕ) : Prop :=
  (B : ℚ) * smallT B (Nat.fib v) ^ (if v % 2 = 1 then 4 else 2) ≤
    ((B : ℚ) + (((if v % 2 = 1 then 4 else 2 : ℕ)) : ℚ) *
      (((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card : ℚ)) *
      smallT B (Nat.fib u) ^ (if v % 2 = 1 then 4 else 2)

private def lcmTree : ℕ → ℕ → ℕ
  | 0, a => if a ≤ 99989 then a else 1
  | k + 1, a => Nat.lcm (lcmTree k a) (lcmTree k (a + 2 ^ k))

private theorem dvd_lcmTree (k : ℕ) : ∀ a d, a ≤ d → d < a + 2 ^ k → d ≤ 99989 → d ∣ lcmTree k a := by
  induction k with
  | zero =>
    intro a d h1 h2 h3
    have : d = a := by simp at h2; omega
    subst this
    simp [lcmTree, h3]
  | succ k ih =>
    intro a d h1 h2 h3
    rw [lcmTree]
    by_cases h : d < a + 2 ^ k
    · exact (ih a d h1 h h3).trans (Nat.dvd_lcm_left _ _)
    · have h2' : d < a + 2 ^ k + 2 ^ k := by rw [pow_succ] at h2; omega
      exact (ih (a + 2 ^ k) d (by omega) h2' h3).trans (Nat.dvd_lcm_right _ _)

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

private def Info (B cap f : ℕ) (L : List ℕ) : Prop :=
  0 < f ∧ f < (B + 1) ^ (cap + 1) ∧ L.Nodup ∧ (∀ p ∈ L, 1 ≤ p) ∧
    f.primeFactors.filter (fun p => p ≤ B) = L.toFinset

private def goodSet (B cap Q f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0) &&
    (L.prod ^ 22 % Nat.gcd f Q == 0)

private theorem goodSet_sound {B cap Q f : ℕ} {L : List ℕ}
    (hQ : ∀ d, 1 ≤ d → d ≤ B → d ∣ Q) (h : goodSet B cap Q f L = true) :
    Info B cap f L := by
  simp only [goodSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hf, hfb⟩, hnd⟩, hall⟩, hprod⟩ := h
  refine ⟨hf, hfb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    have hpg : p ∣ Nat.gcd f Q := Nat.dvd_gcd hpf (hQ p hp.one_lt.le hpB)
    have hg : Nat.gcd f Q ∣ L.prod ^ 22 := Nat.dvd_of_mod_eq_zero hprod
    have h1 : p ∣ L.prod := hp.dvd_of_dvd_pow (hpg.trans hg)
    obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp h1
    have hqp := prime_of_td (hall q hq).1.1
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

private theorem prod_ratio (L : List ℕ) (h : ∀ p ∈ L, 1 ≤ p) :
    (L.map (fun p : ℕ => (1 - (p : ℚ)⁻¹))).prod * ((L.prod : ℕ) : ℚ) =
      (((L.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := h a (by simp)
    have ih' := ih (fun p hp => h p (by simp [hp]))
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Nat.cast_sub ha]
    rw [mul_mul_mul_comm, sub_mul, one_mul, inv_mul_cancel₀ ha0, ih', Nat.cast_one]

private theorem smallT_eq {B cap f : ℕ} {L : List ℕ} (h : Info B cap f L) :
    smallT B f * ((L.prod : ℕ) : ℚ) = (f : ℚ) * (((L.map (fun p => p - 1)).prod : ℕ) : ℚ) := by
  obtain ⟨-, -, hnd, hone, hset⟩ := h
  unfold smallT
  rw [hset, List.prod_toFinset _ hnd, mul_assoc, prod_ratio L hone]

private theorem tail_card_le {B cap f : ℕ} (hB : 0 < B) (hf : 0 < f)
    (hb : f < (B + 1) ^ (cap + 1)) :
    (f.primeFactors.filter (fun p => ¬ p ≤ B)).card ≤ cap := by
  set s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have h1 : (B + 1) ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id (B + 1) (fun x hx => by
      have := (mem_filter.mp hx).2; show B + 1 ≤ x; omega)
  have h2 : ∏ p ∈ s, p ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd f)
  have h4 : (B + 1) ^ s.card < (B + 1) ^ (cap + 1) := h1.trans_lt ((Nat.le_of_dvd hf h2).trans_lt hb)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < B + 1)).mp h4
  omega

private def failB (B cap fu fv : ℕ) (Lu Lv : List ℕ) (d : ℕ) : Bool :=
  decide ((B + d * cap) * (fu * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d <
    B * (fv * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d)

private theorem algebra_step (b x y P R c : ℚ) (d : ℕ)
    (hP : 0 < P) (hR : 0 < R) (X Y : ℚ) (hx : x * P = X) (hy : y * R = Y)
    (h : b * y ^ d ≤ c * x ^ d) : b * Y ^ d * P ^ d ≤ c * X ^ d * R ^ d := by
  rw [← hx, ← hy, mul_pow, mul_pow]
  have hPd : 0 ≤ P ^ d * R ^ d := mul_nonneg (pow_nonneg hP.le _) (pow_nonneg hR.le _)
  have hh := mul_le_mul_of_nonneg_right h hPd
  calc b * (y ^ d * R ^ d) * P ^ d = b * y ^ d * (P ^ d * R ^ d) := by ac_rfl
    _ ≤ c * x ^ d * (P ^ d * R ^ d) := hh
    _ = (c * x ^ d * P ^ d) * R ^ d :=
      (mul_assoc (c * x ^ d) (P ^ d) (R ^ d)).symm
    _ = (c * (x ^ d * P ^ d)) * R ^ d :=
      congrArg (fun z : ℚ => z * R ^ d) (mul_assoc c (x ^ d) (P ^ d))

private theorem fail_dir {B cap : ℕ} (hB : 0 < B) (u v : ℕ) (Lu Lv : List ℕ)
    (hu : Info B cap (Nat.fib u) Lu) (hv : Info B cap (Nat.fib v) Lv)
    (hfail : failB B cap (Nat.fib u) (Nat.fib v) Lu Lv (if v % 2 = 1 then 4 else 2) = true) :
    ¬ sizeC B u v := by
  intro hs
  unfold sizeC at hs
  set d := (if v % 2 = 1 then 4 else 2 : ℕ) with hd
  have ht := tail_card_le hB hv.1 hv.2.1
  set t := ((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card
  have hc : (B : ℚ) + (d : ℚ) * (t : ℚ) ≤ (B : ℚ) + (d : ℚ) * (cap : ℚ) := by
    have htc : (t : ℚ) ≤ (cap : ℚ) := Nat.cast_le.mpr ht
    simpa only [add_comm (B : ℚ)] using
      (add_le_add_left (mul_le_mul_of_nonneg_left htc (Nat.cast_nonneg d)) (B : ℚ))
  have hsu : 0 ≤ smallT B (Nat.fib u) ^ d := by
    unfold smallT
    refine pow_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) _
    refine Finset.prod_nonneg ?_
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
    have h1 : (1 : ℚ) ≤ (p : ℚ) := by simpa only [Nat.cast_one] using
      (Nat.cast_le.mpr hp1 : ((1 : ℕ) : ℚ) ≤ (p : ℚ))
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hs2 : (B : ℚ) * smallT B (Nat.fib v) ^ d ≤ ((B : ℚ) + (d : ℚ) * cap) * smallT B (Nat.fib u) ^ d :=
    hs.trans (mul_le_mul_of_nonneg_right hc hsu)
  have hPu : (0 : ℚ) < (Lu.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hu.2.2.2.1 p hp))
  have hPv : (0 : ℚ) < (Lv.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hv.2.2.2.1 p hp))
  have key := algebra_step _ _ _ _ _ _ d hPu hPv _ _ (smallT_eq hu) (smallT_eq hv) hs2
  simp only [failB, decide_eq_true_eq] at hfail
  have hfq : ((B * (Nat.fib v * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d : ℕ) : ℚ) ≤
      (((B + d * cap) * (Nat.fib u * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using key
  have := (Nat.cast_le.mp hfq)
  omega

private def stepB (Q n a b : ℕ) (L1 L2 : List ℕ) : Bool :=
  goodSet 99989 188 Q b L2 &&
    (failB 99989 188 a b L1 L2 (if (n + 1) % 2 = 1 then 4 else 2) ||
      failB 99989 188 b a L2 L1 (if n % 2 = 1 then 4 else 2))

private def chk (Q n a b : ℕ) (L1 : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | L2 :: rest => stepB Q n a b L1 L2 && chk Q (n + 1) b (a + b) L2 rest

private theorem chk_sound {Q : ℕ} (hQ : ∀ d, 1 ≤ d → d ≤ 99989 → d ∣ Q) (rest : List (List ℕ)) :
    ∀ n L1, goodSet 99989 188 Q (Nat.fib n) L1 = true →
      chk Q n (Nat.fib n) (Nat.fib (n + 1)) L1 rest = true →
      ∀ k, k < rest.length → ¬ (sizeC 99989 (n + k) (n + k + 1) ∧ sizeC 99989 (n + k + 1) (n + k)) := by
  induction rest with
  | nil => intro n L1 _ _ k hk; simp at hk
  | cons L2 rest ih =>
    intro n L1 h1 hc k hk
    simp only [chk, stepB, Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨h2, hf⟩, hrest⟩ := hc
    cases k with
    | zero =>
      rintro ⟨hs1, hs2⟩
      rcases hf with hf | hf
      · exact fail_dir (by decide) n (n + 1) L1 L2 (goodSet_sound hQ h1) (goodSet_sound hQ h2) hf hs1
      · exact fail_dir (by decide) (n + 1) n L2 L1 (goodSet_sound hQ h2) (goodSet_sound hQ h1) hf hs2
    | succ k =>
      have hfib : Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 1 + 1) := (Nat.fib_add_two).symm
      rw [hfib] at hrest
      have := ih (n + 1) L2 h2 hrest k (by simp at hk; omega)
      simpa [show n + 1 + k = n + (k + 1) by omega] using this

/-
Wheel certificate: if a prime divides the cofactor C, its residue modulo 210
is a unit. The checked product in that residue class includes the prime.
-/
private def apProd (C r : ℕ) : ℕ → ℕ → ℕ
  | 0, a => (210 * a + r) % C
  | k + 1, a => (apProd C r k a * apProd C r k (a + 2 ^ k)) % C

private theorem dvd_apProd {C p r : ℕ} (hpC : p ∣ C) (k : ℕ) :
    ∀ a j, a ≤ j → j < a + 2 ^ k → p ∣ 210 * j + r → p ∣ apProd C r k a := by
  induction k with
  | zero =>
    intro a j h1 h2 hj
    have h : j = a := by simp at h2; omega
    subst j
    exact (Nat.dvd_mod_iff hpC).2 hj
  | succ k ih =>
    intro a j h1 h2 hj
    simp only [apProd]
    apply (Nat.dvd_mod_iff hpC).2
    by_cases hb : j < a + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih a j h1 hb hj) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ k) j (by omega)
        (by rw [pow_succ] at h2; omega) hj) _

private def wheelChecks (C : ℕ) : Prop :=
  ∀ r : Fin 210, Nat.Coprime r.val 210 →
    C.Coprime (apProd C r.val 13 0) ∧ C.Coprime (apProd C r.val 11 8192)

private theorem wheel_sound {C : ℕ} (hc : C.Coprime 210) (hwa : wheelChecks C)
    (p : ℕ) (hp : p.Prime) (hB : p ≤ 2150399) (hpC : p ∣ C) : False := by
  have hpc : Nat.Coprime p 210 :=
    hp.coprime_iff_not_dvd.mpr (fun hd => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpC hd))
  let r : Fin 210 := ⟨p % 210, Nat.mod_lt _ (by decide)⟩
  let j := p / 210
  have hform : 210 * j + r.val = p := Nat.div_add_mod _ _
  have hrc : Nat.Coprime r.val 210 := by
    apply (Nat.coprime_mul_left_add_left r.val 210 j).mp
    rwa [hform]
  obtain ⟨h0, h1⟩ := hwa r hrc
  have hj : j < 10240 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 210)).2 (by omega)
  have hd : p ∣ 210 * j + r.val := by simpa only [hform] using (dvd_refl p)
  by_cases hfirst : j < 8192
  · have hj' : j < 0 + (2 : ℕ) ^ 13 := by
      simpa only [Nat.zero_add, show (2 : ℕ) ^ 13 = 8192 by decide] using hfirst
    have d := dvd_apProd (r := r.val) hpC 13 0 j (Nat.zero_le _) hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h0 hpC d)
  · have hlo : 8192 ≤ j := by omega
    have hj' : j < 8192 + (2 : ℕ) ^ 11 := by
      simpa only [show 8192 + (2 : ℕ) ^ 11 = 10240 by decide] using hj
    have d := dvd_apProd (r := r.val) hpC 11 8192 j hlo hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h1 hpC d)

private def goodList (B cap f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0)

private theorem info_of_wheel {B cap f K C : ℕ} {L : List ℕ}
    (hB : B ≤ 2150399) (hc : C.Coprime 210) (hW : wheelChecks C)
    (hK : K ∣ C) (hF : f = L.prod * K) (hL : goodList B cap f L = true) :
    Info B cap f L := by
  simp only [goodList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  obtain ⟨⟨⟨hf, hb⟩, hnd⟩, hall⟩ := hL
  refine ⟨hf, hb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    rw [hF] at hpf
    rcases hp.dvd_mul.mp hpf with hd | hd
    · obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp hd
      have hp' := (Nat.prime_dvd_prime_iff_eq hp (prime_of_td (hall q hq).1.1)).mp hpq
      simpa only [hp'] using hq
    · exact (wheel_sound hc hW p hp (hpB.trans hB) (hd.trans hK)).elim
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

private def wheelBool (C r : ℕ) : Bool :=
  if Nat.Coprime r 210 then
    decide (C.Coprime (apProd C r 13 0) ∧ C.Coprime (apProd C r 11 8192))
  else true

#print axioms fail_dir
#print axioms chk_sound
#print axioms wheel_sound
#print axioms info_of_wheel
end OMA.P_FibAdjacent3031to4500
