import OMAStatements.S_oeis_a098464

/-!
# Two estimates for the endpoint sieve for A098464

Credit: @science-prince. Companion to the conditional reduction #285460.
The first lemma adapts the denominator argument of @AlfredMelson (#150325),
after @Value-DD (#54338) and @jeonbik (#637), used in #285460.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The leading digit criterion is due to Shiu (Theorem 2, arXiv:1607.02863).
The reflection trick was also noted in the problem brief by @wzwzwz9394.
This file treats only parts of the counting hypotheses.
SPDX-License-Identifier: Apache-2.0
-/

namespace HarmonicBands
open Finset

/-- For positive indices, clearing denominators by the LCM gives positive integers
whose prime divisors above the index are exactly the required ones. -/
theorem cleared_sum {d p : ℕ} (hp : p.Prime) (hd : d < p) :
    (p : ℤ) ∣ (harmonic d).num ↔ p ∣ ∑ i ∈ Icc 1 d, Nat.lcmUpto d / i := by
  let L := Nat.lcmUpto d
  let A := ∑ i ∈ Icc 1 d, L / i
  have hL : ¬ p ∣ L := fun h => hd.not_ge (hp.dvd_factorial.mp
    (h.trans (Nat.lcmUpto_dvd_factorial d)))
  have nz : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero d)
  have e : harmonic d = (A : ℚ) / L := by
    rw [harmonic_eq_sum_Icc, eq_div_iff nz, sum_mul]
    unfold A
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_div_charZero (show i ∣ L from dvd_lcm (f := id) hi)]
    ring
  obtain ⟨c,hc,hc'⟩ := Rat.num_den_mk (n := A) (d := L)
    (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero d)) (by simpa [Rat.divInt_eq_div] using e)
  change _ ↔ p ∣ A
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hL (by exact_mod_cast (show (p : ℤ) ∣ L from hc'.symm ▸ dvd_mul_of_dvd_left h _))

/-- Reduction modulo p is legitimate at every index below p. -/
theorem residue_iff {d p : ℕ} (hp : p.Prime) (hd : d < p) :
    (p : ℤ) ∣ (harmonic d).num ↔ (∑ i ∈ Ico 1 (d+1), (i : ZMod p)⁻¹) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let L := Nat.lcmUpto d
  have hL : (L : ZMod p) ≠ 0 := fun h => hd.not_ge (hp.dvd_factorial.mp
    (((ZMod.natCast_eq_zero_iff ..).mp h).trans (Nat.lcmUpto_dvd_factorial d)))
  rw [cleared_sum hp hd, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum, Ico_add_one_right_eq_Icc]
  have hs : (∑ i ∈ Icc 1 d, ((L / i : ℕ) : ZMod p)) =
      (L : ZMod p) * ∑ i ∈ Icc 1 d, (i : ZMod p)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ni : (i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (lt_of_le_of_lt (mem_Icc.mp hi).2 hd).not_ge
        (Nat.le_of_dvd (mem_Icc.mp hi).1 h)
    rw [← div_eq_mul_inv, eq_div_iff ni, ← Nat.cast_mul,
      Nat.div_mul_cancel (show i ∣ L from dvd_lcm (f := id) hi)]
  rw [hs, mul_eq_zero, or_iff_right hL]

/-- The two reflected partial sums agree. In particular the full sum vanishes. -/
theorem reflect {p a : ℕ} (hp : p.Prime) (p2 : 2 < p) (ha : 1 ≤ a) (ap : a ≤ p) :
    (p : ℤ) ∣ (harmonic (a-1)).num ↔ (p : ℤ) ∣ (harmonic (p-a)).num := by
  let : Fact p.Prime := ⟨hp⟩
  let f := fun i : ℕ => (i : ZMod p)⁻¹
  have flip (k : ℕ) (_hk : 1 ≤ k) (kl : k ≤ p) :
      (∑ i ∈ Ico k p, f i) = - ∑ i ∈ Ico 1 (p-k+1), f i := by
    have e := sum_Ico_reflect f k (n := p) (m := p) (by omega)
    rw [show p+1-p = 1 by omega, show p+1-k = p-k+1 by omega] at e
    rw [← e, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [Nat.cast_sub (mem_Ico.mp hi).2.le, ZMod.natCast_self, zero_sub, inv_neg, neg_neg]
  have e := flip 1 le_rfl (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at e
  have full : (∑ i ∈ Ico 1 p, f i) = 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => p2.not_ge (Nat.le_of_dvd (by decide) h)
    apply (mul_eq_zero.mp (show (2 : ZMod p) * (∑ i ∈ Ico 1 p, f i) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left h2
  rw [← sum_Ico_consecutive f ha ap, flip a ha ap, ← sub_eq_add_neg, sub_eq_zero] at full
  rw [residue_iff hp (show a-1 < p by omega), residue_iff hp (show p-a < p by omega),
    Nat.sub_add_cancel ha, full]

/-- Size bound on the cleared numerator for a positive index, in base 2. -/
theorem cleared_bounds {d : ℕ} (hd : 0 < d) :
    let A := ∑ i ∈ Icc 1 d, Nat.lcmUpto d / i
    0 < A ∧ A ≤ 2^(9*d) := by
  let L := Nat.lcmUpto d
  have hL : 0 < L := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero d)
  have le : L ≤ 2^(8*d) := by
    have h := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ (d : ℝ))
    rw [Chebyshev.psi_eq_log_lcmUpto, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h
    have aux : (L : ℝ) ≤ (2 : ℝ)^(8*d) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow]
      push_cast at h ⊢
      have hc : 2 * Real.log 2 + 4 ≤ 8 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      unfold L
      linarith only [h, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)]
    exact_mod_cast aux
  constructor
  · have h := single_le_sum (f := fun i => L / i) (fun _ _ => Nat.zero_le _)
      (show (1:ℕ) ∈ Icc 1 d from mem_Icc.mpr ⟨le_rfl,hd⟩)
    exact lt_of_lt_of_le (by simpa using hL) h
  · calc
      _ ≤ ∑ _i ∈ Icc 1 d, L := sum_le_sum fun _ _ => Nat.div_le_self _ _
      _ = d * L := by simp
      _ ≤ 2^d * 2^(8*d) := Nat.mul_le_mul (Nat.lt_pow_self (by decide : 1 < 2)).le le
      _ = 2^(9*d) := by rw [← pow_add]; congr 1; omega

/-- Each positive gap d costs at most 9d / floor(log₂ X) distinct primes. -/
theorem gap_fiber {d X : ℕ} (hd : 0 < d) (hx : 2 < X) (P : Finset ℕ)
    (h : ∀ p ∈ P, X ≤ p ∧ p.Prime ∧ d < p ∧ (p : ℤ) ∣ (harmonic d).num) :
    Nat.log 2 X * P.card ≤ 9*d := by
  let A := ∑ i ∈ Icc 1 d, Nat.lcmUpto d / i
  obtain ⟨ha,hb⟩ := cleared_bounds hd
  have sub : P ⊆ A.primeFactors := by
    intro p hp
    obtain ⟨_,pr,lt,dv⟩ := h p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(cleared_sum pr lt).mp dv,ha.ne'⟩
  have dv : (∏ p ∈ P, p) ∣ A := (prod_dvd_prod_of_subset P A.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd A)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(Nat.log 2 X * P.card) = ∏ _p ∈ P, 2^Nat.log 2 X := by rw [pow_mul,prod_const]
    _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp =>
      (Nat.pow_log_le_self 2 (by omega : X ≠ 0)).trans (h p hp).1
    _ ≤ A := Nat.le_of_dvd ha dv
    _ ≤ _ := hb

/-- A strip next to the diagonal. There is no requirement that a candidate
has any overlaps, so this bound also covers all the H2 losses in the strip. -/
theorem strip_bound {X D : ℕ} (hx : 2 < X) (S : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ S, X ≤ z.2 ∧ z.2.Prime ∧ 2 ≤ z.1 ∧ z.1 < z.2 ∧ z.2-z.1 ≤ D ∧
      (z.2 : ℤ) ∣ (harmonic (z.1-1)).num) :
    Nat.log 2 X * S.card ≤ 9*D^2 := by
  let g := fun z : ℕ × ℕ => z.2-z.1
  have hmap : (S : Set (ℕ × ℕ)).MapsTo g (Icc 1 D : Finset ℕ) := by
    intro z hz
    obtain ⟨_,_,_,lt,le,_⟩ := hs z hz
    exact mem_Icc.mpr ⟨show 1 ≤ z.2 - z.1 by omega,le⟩
  rw [card_eq_sum_card_fiberwise hmap, mul_sum]
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, 9*D := by
      refine sum_le_sum fun d hd => ?_
      let U := S.filter fun z => g z = d
      have inj : Set.InjOn (fun z : ℕ × ℕ => z.2) (U : Set (ℕ × ℕ)) := by
        intro z hz w hw eq
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        obtain ⟨hw,ew⟩ := mem_filter.mp hw
        have zl := (hs z hz).2.2.2.1
        have wl := (hs w hw).2.2.2.1
        dsimp [g] at ez ew
        change z.2 = w.2 at eq
        exact Prod.ext (by omega) eq
      change Nat.log 2 X * U.card ≤ 9*D
      rw [← card_image_iff.mpr inj]
      refine (gap_fiber (mem_Icc.mp hd).1 hx (U.image Prod.snd) ?_).trans
        (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2)
      intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      obtain ⟨hmem,he⟩ := mem_filter.mp hz
      obtain ⟨lo,pr,ha,ap,_,dv⟩ := hs z hmem
      dsimp [g] at he
      refine ⟨lo,pr,by omega,?_⟩
      rw [← he]
      exact (reflect pr (hx.trans_le lo) (by omega : 1 ≤ z.1) ap.le).mp dv
    _ = _ := by simp; ring

/-- Even the full budget of H2 is respected here. The diagonal cannot
have a crossing because the intermediate index must be in [a,q), q < p. -/
theorem strip_loss {X D : ℕ} (hx : 2 < X) (cut : 9*D^2 * Nat.log 2 X ≤ X)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ z ∈ S, X ≤ z.2 ∧ z.2.Prime ∧ 2 ≤ z.1 ∧ z.2-z.1 ≤ D ∧
      (z.2 : ℤ) ∣ (harmonic (z.1-1)).num ∧ ∃ q b : ℕ, q < z.2 ∧ z.1 ≤ b ∧ b < q) :
    S.card ≤ X / (Nat.log 2 X)^2 := by
  have hl : 1 ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by omega : X ≠ 0)).mpr (by rw [pow_one]; omega)
  have b := strip_bound (D := D) hx S (by
    intro z hz
    obtain ⟨lo,pr,ha,le,dv,q,b,l,u,v⟩ := hs z hz
    exact ⟨lo,pr,ha,by omega,le,dv⟩)
  apply (Nat.le_div_iff_mul_le (pow_pos hl 2)).mpr
  rw [sq, ← mul_assoc, mul_comm S.card]
  exact (Nat.mul_le_mul_right _ b).trans cut

/-- A divergence argument gives a supply of primes in arbitrarily late
bands, exceeding any fixed multiple of the proposed threshold. -/
theorem rich_bands (M C : ℕ) :
    ∃ k ≥ M, ∃ P : Finset ℕ, C * 2^k / k^2 < P.card ∧
      ∀ p ∈ P, 2^k ≤ p ∧ p < 2*2^k ∧ p.Prime := by
  classical
  by_contra rare
  let F := fun k : ℕ => (C : ℝ) * (1 / (k : ℝ)^2)
  have summ : Summable F := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  let B := max 1 M
  let G := fun k : ℕ => F k + (if k < B then (2*2^k : ℝ) else 0)
  have sumG : Summable G := by
    refine summ.add (g := fun k : ℕ => if k < B then (2*2^k : ℝ) else 0) ?_
    apply summable_of_ne_finset_zero (s := range B)
    intro k hk
    simp [show ¬ k < B from fun h => hk (mem_range.mpr h)]
  have pos (k : ℕ) : 0 ≤ G k := by unfold G F; split_ifs <;> positivity
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := ∑' k, G k) ?_ ?_
  · intro n
    exact Set.indicator_nonneg (fun x _ => by positivity) n
  intro U
  let S := U.filter Nat.Prime
  have eq : (∑ i ∈ U, {n | Nat.Prime n}.indicator (fun n : ℕ => (1 : ℝ) / n) i) =
      ∑ i ∈ S, (1 : ℝ) / i := by
    simp [S, sum_filter, Set.indicator]
  rw [eq, ← sum_fiberwise_of_maps_to (s := S) (t := S.image (Nat.log 2))
    (g := Nat.log 2) (fun p hp => mem_image_of_mem _ hp)]
  refine le_trans (sum_le_sum ?_) (sumG.sum_le_tsum _ (fun k _ => pos k))
  intro k _
  let P := S.filter fun p => Nat.log 2 p = k
  have spec : ∀ p ∈ P, 2^k ≤ p ∧ p < 2*2^k ∧ p.Prime := by
    intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    have pr := (mem_filter.mp h).2
    rw [← e, ← pow_succ']
    exact ⟨Nat.pow_log_le_self 2 pr.ne_zero,Nat.lt_pow_succ_log_self (by decide) _,pr⟩
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / 2^k := by
      exact sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (spec p hp).1)
    _ = (P.card : ℝ) / 2^k := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ G k := by
      unfold G F
      split_ifs with h
      · have le : P.card ≤ 2*2^k := (card_le_card (show P ⊆ range (2*2^k) from
          fun p hp => mem_range.mpr (spec p hp).2.1)).trans_eq (card_range _)
        apply le_add_of_nonneg_of_le (by positivity)
        exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
          (by exact_mod_cast le)
      · have hk : 0 < k := by unfold B at h; omega
        have hm : M ≤ k := by unfold B at h; omega
        have low : P.card ≤ C*2^k / k^2 := by
          by_contra! lt
          exact rare ⟨k,hm,P,lt,spec⟩
        have b := (Nat.le_div_iff_mul_le (pow_pos hk 2)).mp low
        rw [add_zero, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast b

/-- H1 before the wide sieve, including the numerator condition.
Only prime squares are used. No assertion about surviving the sieve. -/
theorem raw_supply (M C : ℕ) :
    ∃ X ≥ M, ∃ S : Finset (ℕ × ℕ), C * X / (Nat.log 2 X)^2 < S.card ∧
      ∀ z ∈ S, let a := z.1; let p := z.2;
        X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a = p ∧ p ≤ 2*a ∧
        (p : ℤ) ∣ (harmonic (a-1)).num := by
  obtain ⟨k,lo,P,rich,ps⟩ := rich_bands (max M 2) C
  have kt : k < 2^k := Nat.lt_pow_self (by decide)
  refine ⟨2^k,by omega,P.image (fun p => (p,p)),?_,?_⟩
  · rw [Nat.log_pow (by decide), card_image_of_injective _ (by
      intro x y e; exact congrArg Prod.fst e)]
    exact rich
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨le,lt,pr⟩ := ps p hp
    refine ⟨le,lt,pr,pr.two_le,rfl,by change p ≤ 2*p; omega,?_⟩
    exact (reflect pr (by omega) pr.pos le_rfl).mpr (by simp)

/-- If q = p+s and s² < p, the leading digit of p² is p-s in base q.
A bad square transfers to a distinct exit of gap 2s-1. -/
theorem square_loss {X D : ℕ} (hx : 2 < X) (cut : 9*(2*D)^2 * Nat.log 2 X ≤ X)
    (B : Finset ℕ) (bad : ∀ p ∈ B, X ≤ p ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p+D ∧
      (q : ℤ) ∣ (harmonic (p*p / q)).num) :
    B.card ≤ X / (Nat.log 2 X)^2 := by
  classical
  have hl : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have hD : D^2 < X := by
    have b := (Nat.le_mul_of_pos_right (9*(2*D)^2) hl).trans cut
    nlinarith
  have ex (p : ℕ) : ∃ q : ℕ, p ∈ B → q.Prime ∧ p < q ∧ q ≤ p+D ∧
      (q : ℤ) ∣ (harmonic (p*p / q)).num := by
    by_cases h : p ∈ B
    · obtain ⟨q,t⟩ := (bad p h).2
      exact ⟨q,fun _ => t⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose Q hQ using ex
  let f := fun p : ℕ => (p-(Q p-p)+1,Q p)
  have small (p : ℕ) (hp : p ∈ B) : (Q p-p)^2 < p := by
    have b := (hQ p hp).2.2.1
    exact (Nat.pow_le_pow_left (by omega : Q p-p ≤ D) 2).trans_lt (hD.trans_le (bad p hp).1)
  have balance (p : ℕ) (hp : p ∈ B) : Q p-p < p :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) (Q p-p)).trans_lt (small p hp)
  have inj : Set.InjOn f B := by
    intro p hp r hr e
    have e1 : p-(Q p-p)+1 = r-(Q r-r)+1 := congrArg Prod.fst e
    have e2 : Q p = Q r := congrArg Prod.snd e
    have bp := balance p hp
    have br := balance r hr
    have lp := (hQ p hp).2.1
    have lr := (hQ r hr).2.1
    omega
  have h := strip_bound (D := 2*D) hx (B.image f) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pr,lt,le,dv⟩ := hQ p hp
    have sm := small p hp
    have bal := balance p hp
    have quot : p*p / Q p = p-(Q p-p) := by
      have e : (p-(Q p-p))*Q p + (Q p-p)^2 = p*p := by
        have em : p = (p-(Q p-p)) + (Q p-p) := by omega
        have eq : Q p = (p-(Q p-p)) + 2*(Q p-p) := by omega
        calc
          _ = (p-(Q p-p))*((p-(Q p-p)) + 2*(Q p-p)) + (Q p-p)^2 :=
            congrArg (fun i : ℕ => (p-(Q p-p))*i + (Q p-p)^2) eq
          _ = ((p-(Q p-p)) + (Q p-p))*((p-(Q p-p)) + (Q p-p)) := by ring
          _ = p*p := congrArg (fun i : ℕ => i*i) em.symm
      exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [quot] at dv
    dsimp only [f]
    refine ⟨(bad p hp).1.trans lt.le,pr,by omega,by omega,by omega,?_⟩
    simpa only [Nat.add_sub_cancel] using dv)
  rw [card_image_iff.mpr inj] at h
  apply (Nat.le_div_iff_mul_le (pow_pos hl 2)).mpr
  rw [sq, ← mul_assoc, mul_comm B.card]
  exact (Nat.mul_le_mul_right _ h).trans cut

/-- A partial H1 with a growing range of widths. The other prime powers
are an additional restriction and are not covered by this lower bound. -/
theorem near_supply (M : ℕ) :
    ∃ X ≥ M, ∀ D : ℕ, 9*(2*D)^2 * Nat.log 2 X ≤ X →
      ∃ S : Finset (ℕ × ℕ), X / (Nat.log 2 X)^2 < S.card ∧
        ∀ z ∈ S, let a := z.1; let p := z.2;
          X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a = p ∧ p ≤ 2*a ∧
          (p : ℤ) ∣ (harmonic (a-1)).num ∧
          ∀ q : ℕ, q.Prime → p < q → q ≤ p+D → ¬ (q : ℤ) ∣ (harmonic (a*p / q)).num := by
  classical
  obtain ⟨k,lo,P,rich,ps⟩ := rich_bands (max M 2) 2
  let X : ℕ := 2^k
  have kt : k < X := Nat.lt_pow_self (by decide)
  have hx : 2 < X := by omega
  have lg : Nat.log 2 X = k := Nat.log_pow (by decide) _
  refine ⟨X,by omega,?_⟩
  intro D cut
  let bad := fun p : ℕ => ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p+D ∧
      (q : ℤ) ∣ (harmonic (p*p / q)).num
  let B := P.filter bad
  have sub : B ⊆ P := filter_subset _ _
  have b := square_loss hx cut B (fun p hp => ⟨(ps p (sub hp)).1,(mem_filter.mp hp).2⟩)
  refine ⟨(P \ B).image (fun p => (p,p)),?_,?_⟩
  · rw [card_image_of_injective _ (by intro x y e; exact congrArg Prod.fst e),lg]
    rw [lg] at b
    have ge : 2 * (X / k^2) ≤ 2 * X / k^2 := by
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < k) 2)).mpr
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have eq := card_sdiff_add_card_eq_card sub
    change 2*X / k^2 < P.card at rich
    omega
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨le,lt,pr⟩ := ps p mem
    change X ≤ p at le
    refine ⟨le,lt,pr,pr.two_le,rfl,by change p ≤ 2*p; omega,?_,?_⟩
    · exact (reflect pr (by omega) pr.pos le_rfl).mpr (by simp)
    · intro q hq gt up h
      exact out (mem_filter.mpr ⟨mem,q,hq,gt,up,h⟩)

/-- The prime widths already account for *all* widths in the indicated
interval. At a square p² with p ≥ 9 any prime power w in (p,2p] that is the
maximal power of its prime must have exponent one. -/
theorem width_is_prime {p q : ℕ} (hp : 9 ≤ p) (hq : q.Prime) (u : p < q ^ Nat.log q (p*p))
    (v : q ^ Nat.log q (p*p) ≤ 2*p) : Nat.log q (p*p) = 1 := by
  let e := Nat.log q (p*p)
  change p < q^e at u
  change q^e ≤ 2*p at v
  have ep : 0 < e := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,pow_zero] at u
    omega
  have h : p*p < q^e*q := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self hq.one_lt _
  by_contra ne
  have e2 : 2 ≤ e := by change e ≠ 1 at ne; omega
  have hq2 := (Nat.pow_le_pow_right hq.pos e2).trans v
  have large : p < 2*q := by
    by_contra! b
    exact h.not_ge ((Nat.mul_le_mul_right q v).trans (by nlinarith))
  have s : p*p < (2*q)^2 := by rw [← sq p]; exact Nat.pow_lt_pow_left large (by decide)
  have sm : p*p < 8*p := by nlinarith only [s,hq2]
  exact sm.not_ge (Nat.mul_le_mul_right p (by omega : 8 ≤ p))

/-- A small positive digit cannot cause cancellation at a prime larger
than the explicit bound on its cleared numerator. -/
theorem small_digit {d q : ℕ} (hq : q.Prime) (hd : 0 < d) (lt : d < q)
    (h : 2^(9*d) < q) : ¬ (q : ℤ) ∣ (harmonic d).num := by
  intro dv
  obtain ⟨ha,hb⟩ := cleared_bounds hd
  exact h.not_ge ((Nat.le_of_dvd ha ((cleared_sum hq lt).mp dv)).trans hb)

/-- The truncated square estimate in precisely the width variables of H1.
This excludes both near widths and exceptionally small leading digits.
The middle of the wide sieve is still open. -/
theorem partial_supply (M : ℕ) :
    ∃ X ≥ M, ∀ D : ℕ, 36*D^2 * Nat.log 2 X ≤ X →
      ∃ S : Finset (ℕ × ℕ), X / (Nat.log 2 X)^2 < S.card ∧
        ∀ z ∈ S, let a := z.1; let p := z.2;
          X ≤ p ∧ p < 2*X ∧ p.Prime ∧ 2 ≤ a ∧ a ≤ p ∧ p ≤ 2*a ∧
          (p : ℤ) ∣ (harmonic (a-1)).num ∧
          ∀ q : ℕ, q.Prime → q ≤ a*p → p < q ^ Nat.log q (a*p) →
            (q ^ Nat.log q (a*p) ≤ p+D ∨ 2^(9*(a*p / q ^ Nat.log q (a*p))) < q) →
            ¬ (q : ℤ) ∣ (harmonic (a*p / q ^ Nat.log q (a*p))).num := by
  obtain ⟨X,lo,h⟩ := near_supply (max M 9)
  refine ⟨X,by omega,?_⟩
  intro D cut
  have hl : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have le : D ≤ X := by
    have b := (Nat.le_mul_of_pos_right (36*D^2) hl).trans cut
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) D]
  obtain ⟨S,hc,hs⟩ := h D (by rw [show 9*(2*D)^2 = 36*D^2 by ring]; exact cut)
  refine ⟨S,hc,?_⟩
  rintro ⟨a,p⟩ hz
  obtain ⟨l,t,pr,ha,eq,bal,dv,hq⟩ := hs _ hz
  change a = p at eq
  subst a
  change X ≤ p at l
  refine ⟨l,t,pr,ha,le_rfl,bal,dv,?_⟩
  intro q prime _qn lb side
  change p < q ^ Nat.log q (p*p) at lb
  change q ^ Nat.log q (p*p) ≤ p+D ∨ 2^(9*(p*p / q ^ Nat.log q (p*p))) < q at side
  change ¬ (q : ℤ) ∣ (harmonic (p*p / q ^ Nat.log q (p*p))).num
  rcases side with u | v
  · have e := width_is_prime (by omega : 9 ≤ p) prime lb (by omega)
    rw [e,pow_one] at lb u ⊢
    exact hq q prime lb u
  · have pos : 0 < p*p := Nat.mul_pos pr.pos pr.pos
    have w : 0 < q ^ Nat.log q (p*p) := pow_pos prime.pos _
    refine small_digit prime (Nat.div_pos (Nat.pow_log_le_self _ pos.ne') w) ?_ v
    rw [Nat.div_lt_iff_lt_mul w, ← pow_succ']
    exact Nat.lt_pow_succ_log_self prime.one_lt _

end HarmonicBands
