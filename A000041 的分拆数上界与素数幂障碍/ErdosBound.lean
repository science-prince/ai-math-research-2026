import OMAReductions.R_oeis_a000041_R1

/-!
# Erdős's 1942 Elementary Partition Upper Bound and Prime-Exponent Bound

Proves:
1. `ErdosBound.erdos_partition_bound`: for `n ≥ 1`,
   `a n < exp (π * sqrt (2 * n / 3))`.
2. `ErdosBound.erdos_exponent_bound`: if `n ≥ 1`, `y > 1`, `p ≥ 1`, and `a n = y ^ p`,
   then `p ^ 2 < 14 * n`.
-/

namespace ErdosBound

private lemma multiset_sum_eq_sum_count {s : Multiset ℕ} {S : Finset ℕ}
    (hS : ∀ a ∈ s, a ∈ S) :
    ∑ m ∈ S, m * s.count m = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ S := hS a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x ∈ S := fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib, ih hs, Multiset.sum_cons]
    have h1 : ∑ m ∈ S, m * (if m = a then 1 else 0) = a := by
      simp [ha]
    omega

private lemma partition_parts_sum_eq_sum_count {n : ℕ} (P : Nat.Partition n) :
    ∑ m ∈ Finset.Icc 1 n, m * P.parts.count m = n := by
  have hS : ∀ a ∈ P.parts, a ∈ Finset.Icc 1 n := fun a ha =>
    Finset.mem_Icc.mpr ⟨P.parts_pos ha, P.le_of_mem_parts ha⟩
  rw [multiset_sum_eq_sum_count hS, P.parts_sum]

private lemma partition_count_le_div {n m : ℕ} (hm : 1 ≤ m) (P : Nat.Partition n) :
    P.parts.count m ≤ n / m := by
  have hle : Multiset.replicate (P.parts.count m) m ≤ P.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hadd : (P.parts - Multiset.replicate (P.parts.count m) m) +
      Multiset.replicate (P.parts.count m) m = P.parts :=
    Multiset.sub_add_cancel hle
  have hsum : (P.parts - Multiset.replicate (P.parts.count m) m).sum +
      P.parts.count m * m = n := by
    have h := congrArg Multiset.sum hadd
    simpa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] using h
  exact (Nat.le_div_iff_mul_le hm).mpr (by omega)

private lemma card_partition_with_multiplicity {n m j : ℕ} (hm : 1 ≤ m) (hjm : j * m ≤ n) :
    Fintype.card { P : Nat.Partition n // j ≤ P.parts.count m } =
      OMA.S_oeis_a000041.a (n - j * m) := by
  unfold OMA.S_oeis_a000041.a
  refine Fintype.card_congr
    { toFun := fun P =>
        { parts := P.1.parts - Multiset.replicate j m
          parts_pos := fun hi =>
            P.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
          parts_sum := by
            have hle : Multiset.replicate j m ≤ P.1.parts :=
              Multiset.le_count_iff_replicate_le.mp P.2
            have h := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.1.parts_sum] at h
            omega }
      invFun := fun Q =>
        ⟨{ parts := Q.parts + Multiset.replicate j m
           parts_pos := fun hi => by
             rcases Multiset.mem_add.mp hi with hQ | hrep
             · exact Q.parts_pos hQ
             · rw [Multiset.eq_of_mem_replicate hrep]
               exact hm
           parts_sum := by
             simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Q.parts_sum]
             omega },
         by
           simp only [Multiset.count_add, Multiset.count_replicate_self]
           omega⟩
      left_inv := fun P => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp P.2)
      right_inv := fun Q => by
        apply Nat.Partition.ext
        exact Multiset.add_sub_cancel_right }

private lemma count_eq_sum_boole {c K : ℕ} (hcK : c ≤ K) :
    c = ∑ j ∈ Finset.Icc 1 K, if j ≤ c then 1 else 0 := by
  rw [Finset.sum_boole]
  have hfilt : (Finset.Icc 1 K).filter (fun j => j ≤ c) = Finset.Icc 1 c := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  simp

private theorem partition_recurrence (n : ℕ) :
    n * OMA.S_oeis_a000041.a n =
      ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / m),
        m * OMA.S_oeis_a000041.a (n - j * m) := by
  have h1 : n * OMA.S_oeis_a000041.a n =
      ∑ P : Nat.Partition n, ∑ m ∈ Finset.Icc 1 n, m * P.parts.count m := by
    calc n * OMA.S_oeis_a000041.a n
        = Fintype.card (Nat.Partition n) * n := by
            unfold OMA.S_oeis_a000041.a
            ring
      _ = ∑ _P : Nat.Partition n, n := by
            simp [Finset.sum_const, Finset.card_univ]
      _ = ∑ P : Nat.Partition n, ∑ m ∈ Finset.Icc 1 n, m * P.parts.count m := by
            refine Finset.sum_congr rfl fun P _ => ?_
            exact (partition_parts_sum_eq_sum_count P).symm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  calc ∑ P : Nat.Partition n, P.parts.count m
      = ∑ P : Nat.Partition n,
          ∑ j ∈ Finset.Icc 1 (n / m), if j ≤ P.parts.count m then 1 else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          exact count_eq_sum_boole (partition_count_le_div hm1 P)
    _ = ∑ j ∈ Finset.Icc 1 (n / m),
          ∑ P : Nat.Partition n, if j ≤ P.parts.count m then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 (n / m), OMA.S_oeis_a000041.a (n - j * m) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j * m ≤ n := by
            have hjle : j ≤ n / m := (Finset.mem_Icc.mp hj).2
            exact (Nat.mul_le_mul_right m hjle).trans (Nat.div_mul_le_self n m)
          rw [Finset.sum_boole]
          simp only [Nat.cast_id]
          rw [← Fintype.card_subtype]
          exact card_partition_with_multiplicity hm1 hjm

private theorem partition_recurrence_swapped (n : ℕ) :
    n * OMA.S_oeis_a000041.a n =
      ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
        m * OMA.S_oeis_a000041.a (n - j * m) := by
  rw [partition_recurrence n]
  have hleft : ∀ m ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.Icc 1 (n / m), m * OMA.S_oeis_a000041.a (n - j * m) =
      ∑ j ∈ Finset.Icc 1 n,
        if j * m ≤ n then m * OMA.S_oeis_a000041.a (n - j * m) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hj1, hjle⟩
      have hjm : j * m ≤ n := (Nat.mul_le_mul_right m hjle).trans (Nat.div_mul_le_self n m)
      have hjn : j ≤ n := by nlinarith
      exact ⟨⟨hj1, hjn⟩, hjm⟩
    · rintro ⟨⟨hj1, _⟩, hjm⟩
      exact ⟨hj1, (Nat.le_div_iff_mul_le hm1).mpr hjm⟩
  have hright : ∀ j ∈ Finset.Icc 1 n,
      ∑ m ∈ Finset.Icc 1 (n / j), m * OMA.S_oeis_a000041.a (n - j * m) =
      ∑ m ∈ Finset.Icc 1 n,
        if j * m ≤ n then m * OMA.S_oeis_a000041.a (n - j * m) else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hm1, hmle⟩
      have hjm : j * m ≤ n := by
        calc j * m = m * j := mul_comm j m
          _ ≤ (n / j) * j := Nat.mul_le_mul_right j hmle
          _ ≤ n := Nat.div_mul_le_self n j
      have hmn : m ≤ n := by nlinarith
      exact ⟨⟨hm1, hmn⟩, hjm⟩
    · rintro ⟨⟨hm1, _⟩, hjm⟩
      refine ⟨hm1, (Nat.le_div_iff_mul_le hj1).mpr ?_⟩
      simpa [mul_comm] using hjm
  rw [Finset.sum_congr rfl hleft, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => (hright j hj).symm

private lemma sqrt_sub_le {n k : ℝ} (hn : 0 < n) (hk : k ≤ n) :
    Real.sqrt (n - k) ≤ Real.sqrt n - k / (2 * Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [Real.sqrt_le_iff]
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · have hmul : Real.sqrt n * (k / (2 * Real.sqrt n)) = k / 2 := by
      field_simp
    have hid : (Real.sqrt n - k / (2 * Real.sqrt n)) ^ 2 =
        Real.sqrt n ^ 2 - 2 * (Real.sqrt n * (k / (2 * Real.sqrt n))) +
          (k / (2 * Real.sqrt n)) ^ 2 := by
      ring
    rw [hid, hs2, hmul]
    linarith [sq_nonneg (k / (2 * Real.sqrt n))]

private lemma sum_mul_pow_identity (r : ℝ) (M : ℕ) :
    (1 - r) ^ 2 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * r ^ m =
      r - ((M : ℝ) + 1) * r ^ (M + 1) + (M : ℝ) * r ^ (M + 2) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), mul_add, ih]
    push_cast
    ring

private lemma sum_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀' (sq_pos_of_pos h1r), sum_mul_pow_identity]
  have hrem : 0 ≤ r ^ (M + 1) * (1 + (M : ℝ) * (1 - r)) := by positivity
  have hid : r - ((M : ℝ) + 1) * r ^ (M + 1) + (M : ℝ) * r ^ (M + 2) =
      r - r ^ (M + 1) * (1 + (M : ℝ) * (1 - r)) := by
    ring
  linarith

private lemma exp_neg_div_sq_lt {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 < 1 / x ^ 2 := by
  let t : ℝ := x / 2
  have ht : 0 < t := div_pos hx two_pos
  have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht.le
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have h1 : 1 + 2 * t * Real.exp t < Real.exp t ^ 2 := by
    have hpos1 : 0 ≤ 1 + t ^ 2 / 2 := by positivity
    have hle : 1 + t ^ 2 / 2 ≤ Real.exp t - t := by linarith
    have hsq : (1 + t ^ 2 / 2) ^ 2 ≤ (Real.exp t - t) ^ 2 := by nlinarith
    have ht4 : 0 < t ^ 4 := by positivity
    nlinarith
  have h2 : x < Real.exp t - Real.exp (-t) := by
    have hinv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : x * Real.exp t < (Real.exp t - Real.exp (-t)) * Real.exp t := by
      have hx2 : x = 2 * t := by
        dsimp only [t]
        ring
      rw [sub_mul, hinv, hx2]
      nlinarith
    exact lt_of_mul_lt_mul_right hmul hexp_pos.le
  have hid : Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 = 1 / (Real.exp t - Real.exp (-t)) ^ 2 := by
    have hneg : Real.exp (-x) = Real.exp (-t) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp only [t]
      ring
    have hfactor : 1 - Real.exp (-x) = Real.exp (-t) * (Real.exp t - Real.exp (-t)) := by
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← sq, ← hneg]
    rw [hfactor, mul_pow, ← hneg, div_mul_eq_div_div, div_self (Real.exp_pos (-x)).ne']
  rw [hid]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hx) (by nlinarith)

private lemma sum_inv_sq_lt_pi_sq_div_six (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 < Real.pi ^ 2 / 6 := by
  have hlt : ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 <
      ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hle : ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum (Finset.Icc 1 (n + 1)) (fun _ _ => by positivity) hasSum_zeta_two
  exact hlt.trans_le hle

private lemma erdos_step {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ k < n, (OMA.S_oeis_a000041.a k : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt (k : ℝ))) :
    (OMA.S_oeis_a000041.a n : ℝ) <
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) := by
  let C : ℝ := Real.pi * Real.sqrt (2 / 3)
  have hC_pos : 0 < C := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hC_sq : C ^ 2 = 2 * Real.pi ^ 2 / 3 := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrec : (n : ℝ) * (OMA.S_oeis_a000041.a n : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
        (m : ℝ) * (OMA.S_oeis_a000041.a (n - j * m) : ℝ) := by
    exact_mod_cast partition_recurrence_swapped n
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      ∑ m ∈ Finset.Icc 1 (n / j), (m : ℝ) * (OMA.S_oeis_a000041.a (n - j * m) : ℝ) ≤
        Real.exp (C * Real.sqrt (n : ℝ)) * ((4 * (n : ℝ) / C ^ 2) * (1 / (j : ℝ) ^ 2)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    let x : ℝ := C * (j : ℝ) / (2 * Real.sqrt (n : ℝ))
    have hx_pos : 0 < x := div_pos (mul_pos hC_pos hj_pos) (by positivity)
    let r : ℝ := Real.exp (-x)
    have hr0 : 0 ≤ r := (Real.exp_pos (-x)).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
    have hterm : ∀ m ∈ Finset.Icc 1 (n / j),
        (m : ℝ) * (OMA.S_oeis_a000041.a (n - j * m) : ℝ) ≤
          Real.exp (C * Real.sqrt (n : ℝ)) * ((m : ℝ) * r ^ m) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmle : m ≤ n / j := (Finset.mem_Icc.mp hm).2
      have hjm_le : j * m ≤ n := by
        calc j * m = m * j := mul_comm j m
          _ ≤ (n / j) * j := Nat.mul_le_mul_right j hmle
          _ ≤ n := Nat.div_mul_le_self n j
      have hjm_pos : 1 ≤ j * m := Nat.mul_pos hj1 hm1
      have hlt_n : n - j * m < n := by omega
      have ha_le : (OMA.S_oeis_a000041.a (n - j * m) : ℝ) ≤
          Real.exp (C * Real.sqrt ((n - j * m : ℕ) : ℝ)) := ih (n - j * m) hlt_n
      have hcast_sub : ((n - j * m : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) * (m : ℝ) := by
        rw [Nat.cast_sub hjm_le, Nat.cast_mul]
      have hjm_real : (j : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjm_le
      have hsqrt : Real.sqrt ((n - j * m : ℕ) : ℝ) ≤
          Real.sqrt (n : ℝ) - (j : ℝ) * (m : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        rw [hcast_sub]
        exact sqrt_sub_le hn_pos hjm_real
      have hexp_arg : C * Real.sqrt ((n - j * m : ℕ) : ℝ) ≤
          C * Real.sqrt (n : ℝ) + (m : ℝ) * (-x) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt hC_pos.le
        have halg : C * (Real.sqrt (n : ℝ) - (j : ℝ) * (m : ℝ) / (2 * Real.sqrt (n : ℝ))) =
            C * Real.sqrt (n : ℝ) + (m : ℝ) * (-x) := by
          dsimp only [x]
          ring
        linarith
      have hexp_le : (OMA.S_oeis_a000041.a (n - j * m) : ℝ) ≤
          Real.exp (C * Real.sqrt (n : ℝ)) * r ^ m := by
        calc (OMA.S_oeis_a000041.a (n - j * m) : ℝ)
            ≤ Real.exp (C * Real.sqrt ((n - j * m : ℕ) : ℝ)) := ha_le
          _ ≤ Real.exp (C * Real.sqrt (n : ℝ) + (m : ℝ) * (-x)) := Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (C * Real.sqrt (n : ℝ)) * r ^ m := by
              rw [Real.exp_add, Real.exp_nat_mul]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul := mul_le_mul_of_nonneg_left hexp_le hm_nonneg
      linarith
    have hx_inv : 1 / x ^ 2 = (4 * (n : ℝ) / C ^ 2) * (1 / (j : ℝ) ^ 2) := by
      have hden : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        ring
      have hnum : (C * (j : ℝ)) ^ 2 = C ^ 2 * (j : ℝ) ^ 2 := mul_pow C (j : ℝ) 2
      dsimp only [x]
      rw [div_pow, hden, hnum, one_div_div, div_mul_div_comm, mul_one]
    calc ∑ m ∈ Finset.Icc 1 (n / j), (m : ℝ) * (OMA.S_oeis_a000041.a (n - j * m) : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (n / j), Real.exp (C * Real.sqrt (n : ℝ)) * ((m : ℝ) * r ^ m) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (C * Real.sqrt (n : ℝ)) * ∑ m ∈ Finset.Icc 1 (n / j), (m : ℝ) * r ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (C * Real.sqrt (n : ℝ)) * (r / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_mul_pow_le hr0 hr1 (n / j)) (Real.exp_pos _).le
      _ ≤ Real.exp (C * Real.sqrt (n : ℝ)) * (1 / x ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_neg_div_sq_lt hx_pos).le (Real.exp_pos _).le
      _ = Real.exp (C * Real.sqrt (n : ℝ)) * ((4 * (n : ℝ) / C ^ 2) * (1 / (j : ℝ) ^ 2)) := by
          rw [hx_inv]
  have hfactor_pos : 0 < Real.exp (C * Real.sqrt (n : ℝ)) * (4 * (n : ℝ) / C ^ 2) := by
    positivity
  have htotal : (n : ℝ) * (OMA.S_oeis_a000041.a n : ℝ) <
      (n : ℝ) * Real.exp (C * Real.sqrt (n : ℝ)) := by
    calc (n : ℝ) * (OMA.S_oeis_a000041.a n : ℝ)
        = ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
            (m : ℝ) * (OMA.S_oeis_a000041.a (n - j * m) : ℝ) := hrec
      _ ≤ ∑ j ∈ Finset.Icc 1 n,
            Real.exp (C * Real.sqrt (n : ℝ)) * ((4 * (n : ℝ) / C ^ 2) * (1 / (j : ℝ) ^ 2)) :=
          Finset.sum_le_sum hinner
      _ = Real.exp (C * Real.sqrt (n : ℝ)) * (4 * (n : ℝ) / C ^ 2) *
            ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ < Real.exp (C * Real.sqrt (n : ℝ)) * (4 * (n : ℝ) / C ^ 2) * (Real.pi ^ 2 / 6) :=
          mul_lt_mul_of_pos_left (sum_inv_sq_lt_pi_sq_div_six n) hfactor_pos
      _ = (n : ℝ) * Real.exp (C * Real.sqrt (n : ℝ)) := by
          rw [hC_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp
          ring
  exact lt_of_mul_lt_mul_left htotal hn_pos.le

private lemma erdos_partition_bound_le (n : ℕ) :
    (OMA.S_oeis_a000041.a n : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha0 : OMA.S_oeis_a000041.a 0 = 1 := by
        unfold OMA.S_oeis_a000041.a
        exact Fintype.card_unique
      simp [ha0]
    · exact (erdos_step hn ih).le

theorem erdos_partition_bound (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a000041.a n : ℝ) < Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hlt := erdos_step hn (fun k _ => erdos_partition_bound_le k)
  have heq : Real.pi * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ) =
      Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    congr 2
    ring
  rwa [heq] at hlt

theorem erdos_exponent_bound (n y p : ℕ) (hn : 1 ≤ n) (hy : 1 < y) (hp : 1 ≤ p)
    (heq : OMA.S_oeis_a000041.a n = y ^ p) : p ^ 2 < 14 * n := by
  have _ := hp
  have h2pow_nat : 2 ^ p ≤ OMA.S_oeis_a000041.a n := by
    rw [heq]
    exact Nat.pow_le_pow_left (by omega : 2 ≤ y) p
  have h2pow : (2 : ℝ) ^ p < Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
    have hle : (2 : ℝ) ^ p ≤ (OMA.S_oeis_a000041.a n : ℝ) := by exact_mod_cast h2pow_nat
    exact hle.trans_lt (erdos_partition_bound n hn)
  have hlog : (p : ℝ) * Real.log 2 < Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    have h := Real.log_lt_log (by positivity) h2pow
    rwa [Real.log_pow, Real.log_exp] at h
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2
  have hsq : ((p : ℝ) * Real.log 2) ^ 2 < (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ^ 2 := by
    have hnonneg : 0 ≤ (p : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg p) hlog2_pos.le
    nlinarith
  have hsq' : (p : ℝ) ^ 2 * (Real.log 2) ^ 2 < (2 * Real.pi ^ 2 / 3) * (n : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) / 3)] at hsq
    linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_pos]
  have hlog2_sq : (0.48 : ℝ) < (Real.log 2) ^ 2 := by nlinarith
  have hconst : 2 * Real.pi ^ 2 / 3 < 14 * (Real.log 2) ^ 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (p : ℝ) ^ 2 * (Real.log 2) ^ 2 < (14 * (n : ℝ)) * (Real.log 2) ^ 2 := by
    have hstep : (2 * Real.pi ^ 2 / 3) * (n : ℝ) < (14 * (Real.log 2) ^ 2) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hconst hn_pos
    linarith
  have hp2 : (p : ℝ) ^ 2 < 14 * (n : ℝ) :=
    lt_of_mul_lt_mul_right hmul (sq_pos_of_pos hlog2_pos).le
  exact_mod_cast hp2

end ErdosBound
