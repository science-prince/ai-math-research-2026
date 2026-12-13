import OMAStatements.S_oeis_a096380

/-
A096380, decreases in overlapping prime quadruples. Credit: @science-prince.
Statement by @cjchaffin. Source: https://oeis.org/A096380
Banks, Freiberg and Turnage-Butterbaugh, Consecutive primes in tuples,
Acta Arith. 167 (2015), 261–266, Corollary 2 and its proof, pp. 263–264.
The corresponding preprint is https://arxiv.org/abs/1311.7003v3 (Corollary 1).

The published run of four superincreasing gaps settles the question on paper.
This file checks several implications. The first uses the dyadic runs in the
paper. The second uses only four simultaneous primes in an admissible family
of linear forms. H1 is the external Maynard–Tao input. H2 is proved below.
A third route uses weighted prime counts on prescribed residue classes.
For the sieve notation compare nil-commits/Arithmetica4 at 7761646c,
RHDirect/MaynardTaoSieve.lean and MaynardTaoReduction.lean.
-/

namespace OMA.R_oeis_a096380_R1

open OMA.S_oeis_a096380

/-- Four hits among dyadic shifts. The primes need not be consecutive. -/
def H1 : Prop :=
  ∃ k : ℕ, 4 ≤ k ∧ ∀ Q b : ℕ, 0 < Q →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ p ∣ Q * t + b + 2 ^ i) →
    ∀ N : ℕ, ∃ t > N, ∃ i j l r : ℕ, 1 ≤ i ∧ i < j ∧ j < l ∧ l < r ∧ r ≤ k ∧
      (Q * t + b + 2 ^ i).Prime ∧ (Q * t + b + 2 ^ j).Prime ∧
      (Q * t + b + 2 ^ l).Prime ∧ (Q * t + b + 2 ^ r).Prime

/-- Keep every position up through W coprime to Q, then cover L positions. -/
def H2 : Prop :=
  ∀ W L : ℕ, ∃ Q b : ℕ, 0 < Q ∧ (∀ s ≤ W, (b + s).Coprime Q) ∧
    ∀ u : ℕ, W < u → u ≤ W + L → ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ q ∣ b + u

lemma drop_identity (n : ℕ) :
    a n - a (n + 1) = (prime (n + 4) : ℤ) + prime n - 2 * prime (n + 3) := by
  unfold a
  ring

lemma gap_iff (n : ℕ) :
    a (n + 1) < a n ↔
    (prime (n + 3) : ℤ) - prime n < (prime (n + 4) : ℤ) - prime (n + 3) := by
  have := drop_identity n
  omega

/-- The paper supplies each finite run of dyadic shifts. Starting B positions
later makes every descent in a prescribed block larger than B. -/
theorem runs_of_dyadic_tuples
    (runs : ∀ m : ℕ, 2 ≤ m → ∀ N : ℕ, ∃ n > N, ∃ x : ℕ, ∃ v : ℕ → ℕ,
      StrictMono v ∧ ∀ j ≤ m, prime (n + j) = x + 2 ^ v j)
    (B L N : ℕ) : ∃ n > N, ∀ j ≤ L, a (n + j + 1) + B < a (n + j) := by
  obtain ⟨n, hn, x, v, hv, hd⟩ := runs (B + L + 4) (by omega) N
  refine ⟨n + B, by omega, ?_⟩
  intro j hj
  rw [Nat.add_assoc n B j]
  let i := B + j
  have lo : B < 2 ^ v i :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right B j) (hv.id_le i)) (Nat.lt_two_pow_self)
  have e : 2 ^ (v (i + 3) + 1) ≤ (2 : ℕ) ^ v (i + 4) :=
    Nat.pow_le_pow_right (by decide) (hv (show i + 3 < i + 4 by omega))
  rw [pow_succ] at e
  have h := drop_identity (n + i)
  rw [Nat.add_assoc n i 4, Nat.add_assoc n i 3, hd (i + 4) (by unfold i; omega),
    hd (i + 3) (by unfold i; omega), hd i (by unfold i; omega)] at h
  change a (n + i + 1) + B < a (n + i)
  omega

/-- Direct bridge to the published four-gap inequality with one-based indexing. -/
theorem of_superincreasing
    (h : ∀ N : ℕ, ∃ n > N,
      ((prime (n + 1) : ℤ) - prime n) + ((prime (n + 2) : ℤ) - prime (n + 1)) +
      ((prime (n + 3) : ℤ) - prime (n + 2)) < (prime (n + 4) : ℤ) - prime (n + 3)) :
    type_of% @OMA.S_oeis_a096380.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hgap⟩ := h N
  exact ⟨n, ⟨by omega, (gap_iff n).2 (by omega)⟩, hn⟩

/-- Add one forbidden offset at a time. The fresh prime exceeds all offsets
and the old modulus, so it cannot kill a protected residue. -/
theorem blocking : H2 := by
  intro W L
  induction L with
  | zero =>
    refine ⟨1, 0, by decide, fun s _ => by simp, ?_⟩
    intro u hu hu'
    omega
  | succ L ih =>
    obtain ⟨Q, b, hQ, hfree, hblock⟩ := ih
    let u := W + L.succ
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (Q + u + 1)
    have hco : Q.Coprime q :=
      (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hQ (by omega))).symm
    obtain ⟨c, hc, hcq⟩ := Nat.chineseRemainder hco b (q - u)
    have hdiv : q ∣ c + u := by
      have he := hcq.add_right u
      rw [Nat.sub_add_cancel (show u ≤ q by omega)] at he
      exact (he.dvd_iff (dvd_refl q)).mpr (dvd_refl q)
    refine ⟨Q * q, c, Nat.mul_pos hQ hprime.pos, ?_, ?_⟩
    · intro s hs
      apply Nat.coprime_of_dvd
      intro p hp hps hpQ
      rcases hp.dvd_mul.mp hpQ with hd | hd
      · have hpb := ((hc.add_right s).dvd_iff hd).mp hps
        have d := Nat.dvd_gcd hpb hd
        rw [(hfree s hs).gcd_eq_one] at d
        exact hp.not_dvd_one d
      · have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hd
        subst p
        have he : s ≡ u [MOD q] := Nat.ModEq.add_left_cancel' c
          (hps.modEq_zero_nat.trans hdiv.modEq_zero_nat.symm)
        have := he.eq_of_lt_of_lt (by unfold u at hq; omega) (by omega)
        unfold u at this
        omega
    · intro s hs hsu
      by_cases h : s = u
      · subst s
        exact ⟨q, hprime, dvd_mul_left q Q, hdiv⟩
      obtain ⟨p, hp, hpQ, hps⟩ := hblock s hs (by unfold u at h; omega)
      exact ⟨p, hp, dvd_mul_of_dvd_left hpQ q, ((hc.add_right s).dvd_iff hpQ).mpr hps⟩

lemma composite_tail {W L Q b X : ℕ}
    (hQ : 0 < Q) (hx : Q < X) (he : X ≡ b [MOD Q])
    (block : ∀ u : ℕ, W < u → u ≤ W + L → ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ q ∣ b + u) :
    ∀ u : ℕ, W < u → u ≤ W + L → ¬ (X + u).Prime := by
  intro u hu hu' hprime
  obtain ⟨q, hp, hd, hq⟩ := block u hu hu'
  have hle := Nat.le_of_dvd hQ hd
  have hd' := ((he.add_right u).dvd_iff hd).mpr hq
  have := (hprime.eq_one_or_self_of_dvd q hd').resolve_left hp.ne_one
  omega

/-- Unconditionally, every protected slot individually contains primes as late
as desired while the entire forbidden interval stays composite. -/
theorem one_prime (W L : ℕ) : ∀ s ≤ W, ∀ N : ℕ, ∃ X > N, (X + s).Prime ∧
    ∀ u : ℕ, W < u → u ≤ W + L → ¬ (X + u).Prime := by
  obtain ⟨Q, b, hQ, hfree, hblock⟩ := blocking W L
  intro s hs N
  obtain ⟨p, hlarge, hp, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Q + N + s) hQ.ne' (hfree s hs)
  have eq : p - s + s = p := Nat.sub_add_cancel (by omega)
  refine ⟨p - s, by omega, by rwa [eq], composite_tail (X := p - s) hQ (by omega) ?_ hblock⟩
  apply Nat.ModEq.add_right_cancel' s
  rwa [eq]

lemma choose_residue {Q p : ℕ} (b r : ℕ) (hp : 0 < p) (hc : Q.Coprime p) :
    ∃ t : ℕ, Q * t + b ≡ r [MOD p] := by
  obtain ⟨z, hz, he⟩ := Nat.chineseRemainder hc 0 ((p - 1) * b + r)
  obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.mp hz
  refine ⟨t, ?_⟩
  rw [← ht]
  apply (he.add_right b).trans
  rw [show (p - 1) * b + r + b = p * b + r by
    rw [Nat.sub_mul, one_mul]
    have := Nat.le_mul_of_pos_left b hp
    omega]
  exact Nat.ModEq.modulus_mul_add

lemma admissible {k Q b : ℕ} (free : ∀ s ≤ 2 ^ k, (b + s).Coprime Q) :
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ p ∣ Q * t + b + 2 ^ i := by
  intro p hp
  by_cases hd : p ∣ Q
  · refine ⟨0, ?_⟩
    intro i _ hi h
    simp only [mul_zero, zero_add] at h
    have hcop := free (2 ^ i) (Nat.pow_le_pow_right (by decide) hi)
    have d := Nat.dvd_gcd h hd
    rw [hcop.gcd_eq_one] at d
    exact hp.not_dvd_one d
  have hc := (hp.coprime_iff_not_dvd.mpr hd).symm
  by_cases htwo : p = 2
  · subst p
    obtain ⟨t, ht⟩ := choose_residue b 1 hp.pos hc
    refine ⟨t, ?_⟩
    intro i hi _ h
    have f := ((ht.add_right (2 ^ i)).dvd_iff (dvd_refl 2)).mp h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self 2 (by omega : i ≠ 0))).mpr f)
  obtain ⟨t, ht⟩ := choose_residue b 0 hp.pos hc
  refine ⟨t, ?_⟩
  intro i _ _ h
  have f := ((ht.add_right (2 ^ i)).dvd_iff (dvd_refl p)).mp h
  rw [zero_add] at f
  exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow f))

/-- Select the last four primes before the covered interval. Their precise
locations among the hits do not matter. This also handles extra primes. -/
lemma window_drop {N B W X u v w z : ℕ}
    (large : Nat.nth Nat.Prime N < X)
    (left : X ≤ u) (uv : u < v) (vw : v < w) (wz : w < z) (right : z ≤ X + W)
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime) (hz : z.Prime)
    (blank : ∀ s : ℕ, W < s → s ≤ W + (W + B) → ¬ (X + s).Prime) :
    ∃ n > N, a (n + 1) + B < a n := by
  let c := Nat.count Nat.Prime (X + W + 1)
  have inf := Nat.infinite_setOfPred_prime
  have ltcount : ∀ {s t : ℕ}, s.Prime → s < t → Nat.count Nat.Prime s < Nat.count Nat.Prime t := by
    intro s t hs hst
    exact (Nat.lt_nth_iff_count_lt inf).mpr (by rwa [Nat.nth_count hs])
  have hNu : N < Nat.count Nat.Prime u :=
    (Nat.lt_nth_iff_count_lt inf).mpr (large.trans_le left)
  have h1 := ltcount hu uv
  have h2 := ltcount hv vw
  have h3 := ltcount hw wz
  have h4 : Nat.count Nat.Prime z < c := ltcount hz (by omega)
  have h5 : X ≤ Nat.nth Nat.Prime (c - 4) :=
    left.trans (by
      have h := (Nat.nth_monotone inf) (show Nat.count Nat.Prime u ≤ c - 4 by omega)
      rwa [Nat.nth_count hu] at h)
  have h6 : Nat.nth Nat.Prime (c - 1) < X + W + 1 :=
    (Nat.lt_nth_iff_count_lt inf).mp (show c - 1 < c by omega)
  have h7 : X + W + 1 ≤ Nat.nth Nat.Prime c := Nat.le_nth_count inf _
  have h8 : X + W + (W + B) < Nat.nth Nat.Prime c := by
    by_contra! hbad
    apply blank (Nat.nth Nat.Prime c - X) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : X ≤ Nat.nth Nat.Prime c)]
    exact Nat.prime_nth_prime _
  refine ⟨c - 3, by omega, ?_⟩
  have hd := drop_identity (c - 3)
  unfold prime at hd
  rw [show c - 3 + 4 - 1 = c by omega, show c - 3 - 1 = c - 4 by omega,
      show c - 3 + 3 - 1 = c - 1 by omega] at hd
  omega

/-- In fact the sizes of the decreases are unbounded on every tail. -/
theorem arbitrarily_large_drops (sieve : H1) (cover : H2) (B N : ℕ) :
    ∃ n > N, a (n + 1) + B < a n := by
  obtain ⟨k, _, hits⟩ := sieve
  let W := 2 ^ k
  obtain ⟨Q, b, hQ, free, block⟩ := cover W (W + B)
  obtain ⟨t, ht, i, j, l, r, _, hij, hjl, hlr, hr, hu, hv, hw, hz⟩ :=
    hits Q b hQ (admissible free) (Q + Nat.nth Nat.Prime N)
  let X := Q * t + b
  have hbig : Q + Nat.nth Nat.Prime N < X :=
    ht.trans_le ((Nat.le_mul_of_pos_left t hQ).trans (Nat.le_add_right _ b))
  have he : X ≡ b [MOD Q] := Nat.ModEq.modulus_mul_add
  have hblank := composite_tail hQ (show Q < X by omega) he block
  exact window_drop (N := N) (B := B) (W := W) (X := X) (by omega)
    (Nat.le_add_right X _) (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) hij) X)
    (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) hjl) X)
    (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) hlr) X)
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) hr) X)
    hu hv hw hz hblank

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096380.main := by
  intro sieve cover
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, h⟩ := arbitrarily_large_drops sieve cover 0 N
  exact ⟨n, ⟨by omega, by simpa using h⟩, hn⟩

theorem of_four_hits (sieve : H1) : type_of% @OMA.S_oeis_a096380.main :=
  main sieve blocking

/-- Arbitrarily large gaps with a prime at the left endpoint. -/
lemma large_gap (B : ℕ) : ∃ j : ℕ, B < prime (j + 1) - prime j := by
  obtain ⟨p, _, hp, blank⟩ := one_prime 0 B 0 (by decide) 0
  rw [Nat.add_zero] at hp
  let j := Nat.count Nat.Prime p + 1
  have he : prime j = p := by
    change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1) = p
    rw [Nat.add_sub_cancel, Nat.nth_count hp]
  have ht : p < prime (j + 1) := by
    rw [← he]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by unfold j; omega)
  refine ⟨j, ?_⟩
  rw [he]
  by_contra! h
  apply blank (prime (j + 1) - p) (by omega) (by omega)
  rw [Nat.add_sub_of_le ht.le]
  exact Nat.prime_nth_prime _

/-- At arbitrarily late indices the new gap beats every earlier gap. -/
theorem record_gap (N : ℕ) : ∃ j > N, ∀ i < j,
    prime (i + 1) - prime i < prime (j + 1) - prime j := by
  have h := large_gap (prime (N + 1))
  have hmax := Nat.find_spec h
  refine ⟨Nat.find h, ?_, ?_⟩
  · by_contra! hle
    have hb : prime (Nat.find h + 1) ≤ prime (N + 1) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    omega
  · intro i hi
    exact lt_of_le_of_lt (le_of_not_gt (Nat.find_min h hi)) hmax

/-- A fully unconditional comparison with the mean of the last three gaps. -/
theorem beats_mean : {n : ℕ | 1 ≤ n ∧
    (prime (n + 3) : ℤ) - prime n < 3 * ((prime (n + 4) : ℤ) - prime (n + 3))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, h⟩ := record_gap (N + 3)
  let n := j - 3
  have hn : N < n := by unfold n; omega
  rw [show j = n + 3 by unfold n; omega] at h
  have ha := h n (by omega)
  have hb := h (n + 1) (by omega)
  have hc := h (n + 2) (by omega)
  refine ⟨n, ⟨by omega, ?_⟩, hn⟩
  change prime (n + 1) - prime n < prime (n + 4) - prime (n + 3) at ha
  change prime (n + 2) - prime (n + 1) < prime (n + 4) - prime (n + 3) at hb
  change prime (n + 3) - prime (n + 2) < prime (n + 4) - prime (n + 3) at hc
  omega

/-- A record gap at 7 followed by 11 need not cause a decrease. -/
theorem record_insufficient :
    (∀ i < 4, prime (i + 1) - prime i < prime 5 - prime 4) ∧ a 1 < a 2 := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [prime]
  · norm_num [a, prime]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem drop_at_27 : a 27 = 206 ∧ a 28 = 202 := by
  have p0 : prime 27 = 103 := by
    change Nat.nth Nat.Prime 26 = 103
    have hc : Nat.count Nat.Prime 103 = 26 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have p1 : prime 28 = 107 := by
    change Nat.nth Nat.Prime 27 = 107
    have hc : Nat.count Nat.Prime 107 = 27 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have p2 : prime 29 = 109 := by
    change Nat.nth Nat.Prime 28 = 109
    have hc : Nat.count Nat.Prime 109 = 28 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have p3 : prime 30 = 113 := by
    change Nat.nth Nat.Prime 29 = 113
    have hc : Nat.count Nat.Prime 113 = 29 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have p4 : prime 31 = 127 := by
    change Nat.nth Nat.Prime 30 = 127
    have hc : Nat.count Nat.Prime 127 = 30 := by decide +kernel
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  change ((prime 27 : ℤ) + prime 28 + prime 29 - prime 30 = 206) ∧
    ((prime 28 : ℤ) + prime 29 + prime 30 - prime 31 = 202)
  rw [p0, p1, p2, p3, p4]
  decide

/-- Extend the prescribed residues at primes dividing Q to a primorial.
Only the dyadic slots must stay coprime to the extra primes. -/
lemma lift_residues {k Q b : ℕ} (D : ℕ) (free : ∀ s ≤ 2 ^ k, (b + s).Coprime Q) :
    ∃ c : ℕ, (∀ i ∈ Finset.Icc 1 k, (c + 2 ^ i).Coprime (primorial D)) ∧
      ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ D → c ≡ b [MOD q] := by
  classical
  have loc : ∀ p : ℕ, ∃ t : ℕ, p.Prime → ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ¬ p ∣ Q * t + b + 2 ^ i := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨t, ht⟩ := admissible free p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using loc
  let P := (Finset.range (D + 1)).filter Nat.Prime
  have gp (p : ℕ) (h : p ∈ P) : p.Prime := (Finset.mem_filter.mp h).2
  have mem (p : ℕ) (hp : p.Prime) (hle : p ≤ D) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun p => Q * t p + b) (fun p => p) P
    (fun p h => (gp p h).ne_zero) (by
      intro p hp q hq hne
      exact (Nat.coprime_primes (gp p hp) (gp q hq)).mpr hne)
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
    apply Nat.coprime_of_dvd
    intro p hp hpi hd
    have he := hc p (mem p hp (hp.dvd_primorial_iff.mp hd))
    exact ht p hp i hi₀ hi₁ (((he.add_right (2 ^ i)).dvd_iff (dvd_refl p)).mp hpi)
  · intro q hq hd hle
    exact (hc q (mem q hq hle)).trans (Nat.ModEq.of_dvd hd Nat.ModEq.modulus_mul_add)

/-- A positive excess over three hits forces four ordered prime shifts at a
single point, with no assumption on primes at the other positions. -/
lemma weighted_hits {k : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : 3 * (∑ x ∈ S, w x) < ∑ x ∈ S, w x *
      (((Finset.Icc 1 k).filter (fun i => (x + 2 ^ i).Prime)).card : ℝ)) :
    ∃ X ∈ S, ∃ f : Fin 4 → ℕ, StrictMono f ∧
      ∀ i, X ≤ f i ∧ f i ≤ X + 2 ^ k ∧ (f i).Prime := by
  rw [Finset.mul_sum] at h
  obtain ⟨X, hX, hx⟩ := Finset.exists_lt_of_sum_lt h
  let A := (Finset.Icc 1 k).filter (fun i => (X + 2 ^ i).Prime)
  have four : 4 ≤ A.card := by
    by_contra! hbad
    have hle : (A.card : ℝ) ≤ 3 := by exact_mod_cast (show A.card ≤ 3 by omega)
    apply (not_le_of_gt hx)
    exact (mul_le_mul_of_nonneg_left hle (hw X)).trans_eq (mul_comm (w X) 3)
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq four
  let g := T.orderEmbOfFin hcard
  refine ⟨X, hX, fun i => X + 2 ^ g i, ?_, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (g.strictMono hij)) X
  · intro i
    have hgi : g i ∈ A := hT (T.orderEmbOfFin_mem hcard i)
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hgi
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) (Finset.mem_Icc.mp hi).2) X, hp⟩

/-- Alternative analytic input for the same unbounded drops. The estimate
must work for prescribed admissible residues modulo a sufficiently large
primorial. Only a cofinal set of cutoffs and arbitrarily late intervals are
needed. The choice of a residue and the extraction of the four hits are proved. -/
theorem weighted_drops
    (sieve : ∃ k : ℕ, 4 ≤ k ∧ ∀ D₀ : ℕ, ∃ D ≥ D₀, ∀ c : ℕ,
      (∀ i ∈ Finset.Icc 1 k, (c + 2 ^ i).Coprime (primorial D)) →
      ∀ N : ℕ, ∃ m > N, ∃ w : ℕ → ℝ, (∀ x, 0 ≤ w x) ∧
        let S := (Finset.Ico m (2 * m)).filter (fun x => x ≡ c [MOD primorial D])
        3 * (∑ x ∈ S, w x) < ∑ x ∈ S, w x *
          (((Finset.Icc 1 k).filter (fun i => (x + 2 ^ i).Prime)).card : ℝ))
    (B N : ℕ) : ∃ n > N, a (n + 1) + B < a n := by
  obtain ⟨k, _, est⟩ := sieve
  let W := 2 ^ k
  obtain ⟨Q, b, hQ, free, block⟩ := blocking W (W + B)
  obtain ⟨D, hD, hd⟩ := est Q
  obtain ⟨c, hc, he⟩ := lift_residues (k := k) D free
  obtain ⟨m, hm, w, hw, hsum⟩ := hd c hc (Q + Nat.nth Nat.Prime N)
  obtain ⟨X, hX, f, hf, values⟩ := weighted_hits hw hsum
  obtain ⟨hI, hxc⟩ := Finset.mem_filter.mp hX
  have hx := (Finset.mem_Ico.mp hI).1
  refine window_drop (N := N) (B := B) (W := W) (X := X) (by omega)
    (values 0).1 (hf (show (0 : Fin 4) < 1 by decide)) (hf (show 1 < (2 : Fin 4) by decide))
    (hf (show 2 < (3 : Fin 4) by decide)) (values 3).2.1 (values 0).2.2 (values 1).2.2
    (values 2).2.2 (values 3).2.2 ?_
  intro s hs hs' hprime
  obtain ⟨q, hp, hq, hb⟩ := block s hs hs'
  have hle := Nat.le_of_dvd hQ hq
  have hsmall := hle.trans hD
  have modq : X ≡ b [MOD q] :=
    (Nat.ModEq.of_dvd (hp.dvd_primorial_iff.mpr hsmall) hxc).trans (he q hp hq hsmall)
  have hdv := ((modq.add_right s).dvd_iff (dvd_refl q)).mpr hb
  have := (hprime.eq_one_or_self_of_dvd q hdv).resolve_left hp.ne_one
  omega

/-- The statement of Nat.maynard_tao_admissible_prime_clusters_modEq in
Google DeepMind's formal-papers (6fbdced1, ProgressionClusters.lean:965),
with Finset.IsPrimeAdmissible unfolded as in BoundedPrimeGaps/Basic.lean:65.
The other project's theorem is an explicit argument here. -/
theorem four_hits_of_progression_clusters
    (clusters : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ ∀ H : Finset ℕ, H.card = k →
      (∀ p : ℕ, p.Prime → (H.image (· % p)).card < p) →
      ∀ {W₀ b₀ : ℕ}, 1 ≤ W₀ → (∀ h ∈ H, (b₀ + h).Coprime W₀) →
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≡ b₀ [MOD W₀] ∧
          m ≤ (H.filter (fun h ↦ Nat.Prime (n + h))).card) : H1 := by
  obtain ⟨k, hk, hit⟩ := clusters 4
  refine ⟨k, hk, ?_⟩
  intro Q b hQ loc N
  let I := Finset.Icc 1 k
  let F : ℕ → ℕ := fun i => 2 ^ i
  let H := I.image F
  have hF : StrictMono F := fun _ _ h => Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hc : H.card = k := by
    change (I.image F).card = k
    rw [Finset.card_image_of_injective I hF.injective]
    simp [I]
  have hlocal (p : ℕ) (hp : p.Prime) : (H.image (· % p)).card < p := by
    have hs : H.image (· % p) ⊆ Finset.range p := by
      intro r hr
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt x hp.pos)
    suffices H.image (· % p) ⊂ Finset.range p by simpa using Finset.card_lt_card this
    apply (Finset.ssubset_iff_of_subset hs).mpr
    by_cases htwo : p = 2
    · subst p
      refine ⟨1, by decide, ?_⟩
      intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi1 := (Finset.mem_Icc.mp hi).1
      have he0 : F i % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : i ≠ 0))
      exact Nat.zero_ne_one (he0.symm.trans he)
    · refine ⟨0, Finset.mem_range.mpr hp.pos, ?_⟩
      intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hd : p ∣ 2 ^ i := Nat.dvd_iff_mod_eq_zero.mpr he
      exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hco : ∀ h ∈ H, (b + h).Coprime Q := by
    intro h hh
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
    apply Nat.coprime_of_dvd
    intro p hp hd hdiv
    obtain ⟨t, ht⟩ := loc p hp
    apply ht i hi₀ hi₁
    rw [Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_left hdiv t) hd
  obtain ⟨n, hn, hm, hcount⟩ := hit H hc hlocal (W₀ := Q) (b₀ := b) hQ hco (Q * N + b + 1)
  obtain ⟨t, ht⟩ := hm.symm.dvd'
  have he : n = Q * t + b := by omega
  have htN : t > N := by
    by_contra! h
    have := Nat.mul_le_mul_left Q h
    omega
  subst n
  change 4 ≤ ((I.image F).filter (fun h => (Q * t + b + h).Prime)).card at hcount
  rw [Finset.filter_image, Finset.card_image_of_injective _ hF.injective] at hcount
  obtain ⟨T, hT, eq⟩ := Finset.exists_subset_card_eq hcount
  let g := T.orderEmbOfFin eq
  have good (i : Fin 4) : (1 ≤ g i ∧ g i ≤ k) ∧ (Q * t + b + 2 ^ g i).Prime := by
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp (hT (T.orderEmbOfFin_mem eq i))
    exact ⟨Finset.mem_Icc.mp hi, hp⟩
  exact ⟨t, htN, g 0, g 1, g 2, g 3, (good 0).1.1,
    g.strictMono (by decide : (0 : Fin 4) < 1), g.strictMono (by decide : (1 : Fin 4) < 2),
    g.strictMono (by decide : (2 : Fin 4) < 3), (good 3).1.2,
    (good 0).2, (good 1).2, (good 2).2, (good 3).2⟩

end OMA.R_oeis_a096380_R1
