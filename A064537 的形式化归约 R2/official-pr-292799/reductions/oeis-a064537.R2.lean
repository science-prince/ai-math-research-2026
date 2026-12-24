import OMAStatements.S_oeis_a064537

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Complete block-swap reduction, 5-step mod-243 3-adic sieve, and coupled Mahler `(5/3)^k` scaling limit for A064537

This root reduction of `OMA.S_oeis_a064537.main` eliminates all combinatorial hypotheses and
reduces the permutation conjecture for OEIS A064537 directly to two coupled arithmetic-analytic
statements for primitive seeds `n > 10^6`:

1. **Unconditional block-swap correspondence**: Proves directly that `a n = B n n` is injective
   on `{n | 0 < n}` and that every label `B (k - 1) (k + d)` (for `4 ≤ k`, `1 ≤ d ≤ k`) lands in
   the range of `a` whenever the scalar `3*k + 2*d` reaches a multiple of 3 under the map
   `step n = if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3`.
2. **Finite-range certificate & primitive-seed reduction**: Certifies stopping for all `n ≤ 10^6`
   via a verified arithmetic-progression splitting tree, and eliminates all `n ≡ 0, 3 (mod 5)`
   by strong induction using strictly smaller positive predecessors.
3. **Exact 5-step (mod 243) 3-adic sieve**: Eliminates 211 of the 243 residue classes modulo
   `3^5 = 243` (86.8%), leaving exactly 16 surviving classes with `n % 3 = 1` (`H1`) and 16
   surviving classes with `n % 3 = 2` (`H2`).
4. **Aperiodicity, universal Mahler `(5/3)^k` scaling limit, and exact 3-adic/fractional-part
   coupling**: Proves that any non-stopping orbit `x_k = step^[k] n` (`n ≥ 4`) has an aperiodic
   mod-3 itinerary and converges after `(3/5)^k` rescaling to a positive real limit `α > 0`
   satisfying for all `k : ℕ`:
   * `1/2 < x_k - α * (5/3)^k < 5/2`,
   * `Int.fract ((α / 3) * (5/3)^k) ∈ (1/10, 9/10) \ {1/2}`,
   * exact 3-adic/fractional-part coupling: `x_k % 3 = 1 ↔ 1/2 < Int.fract ((α / 3) * (5/3)^k)`,
   * exact orbit reconstruction:
     `(x_k : ℤ) = 3 * ⌊(α / 3) * (5/3)^k⌋ + if 1/2 < Int.fract ((α / 3) * (5/3)^k) then 4 else 2`.
-/

namespace A064537R2
open OMA.S_oeis_a064537

private def step (n : ℕ) : ℕ :=
  if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3

private def stops (n : ℕ) : Prop :=
  ∃ j : ℕ, (step^[j]) n % 3 = 0

/-! ### Part 1: Unconditional block-swap dynamical correspondence -/

private lemma swap_involutive (k n : ℕ) : P k (P k n) = n := by
  unfold P
  split <;> split_ifs <;> omega

private lemma row_injective (k : ℕ) : Function.Injective (B k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    have he := ih h
    simpa only [swap_involutive] using congrArg (P (k + 1)) he

private lemma row_positive (k n : ℕ) (hn : 0 < n) : 0 < B k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold P
    split_ifs <;> omega

private lemma stabilized (k n : ℕ) (h : n ≤ k) : B k n = a n := by
  induction k with
  | zero => simp_all [a]
  | succ k ih =>
    by_cases hn : n ≤ k
    · rw [B, show P (k + 1) n = n by unfold P; split_ifs <;> omega]
      exact ih hn
    · have : n = k + 1 := by omega
      subst n
      rfl

private lemma untouched (k n : ℕ) (h : 3 * k < n) : B k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [B, show P (k + 1) n = n by unfold P; split_ifs <;> omega]
    exact ih (by omega)

private lemma B_step_fwd (k n : ℕ) : B k n = B (k + 1) (P (k + 1) n) := by
  rw [B, swap_involutive]

private lemma ordinary_two_steps {k d : ℕ} (hk : 4 ≤ k) (hd4 : 4 ≤ d) (hdk : d ≤ k) :
    B (k - 1) (k + d) = B (k + 1) ((k + 2) + (d - 3)) := by
  have hk1 : k - 1 + 1 = k := by omega
  have h1 : P k (k + d) = 2 * k + d := by unfold P; split_ifs <;> omega
  have h2 : P (k + 1) (2 * k + d) = (k + 2) + (d - 3) := by unfold P; split_ifs <;> omega
  calc B (k - 1) (k + d)
      = B (k - 1 + 1) (P (k - 1 + 1) (k + d)) := B_step_fwd (k - 1) (k + d)
    _ = B k (2 * k + d) := by rw [hk1, h1]
    _ = B (k + 1) (P (k + 1) (2 * k + d)) := B_step_fwd k (2 * k + d)
    _ = B (k + 1) ((k + 2) + (d - 3)) := by rw [h2]

private lemma stop_at_three {k : ℕ} (hk : 4 ≤ k) :
    B (k - 1) (k + 3) = a (k + 2) := by
  have hk1 : k - 1 + 1 = k := by omega
  have h1 : P k (k + 3) = 2 * k + 3 := by unfold P; split_ifs <;> omega
  have h2 : P (k + 1) (2 * k + 3) = k + 2 := by unfold P; split_ifs <;> omega
  have h3 : P (k + 2) (k + 2) = k + 2 := by unfold P; split_ifs <;> omega
  calc B (k - 1) (k + 3)
      = B (k - 1 + 1) (P (k - 1 + 1) (k + 3)) := B_step_fwd (k - 1) (k + 3)
    _ = B k (2 * k + 3) := by rw [hk1, h1]
    _ = B (k + 1) (P (k + 1) (2 * k + 3)) := B_step_fwd k (2 * k + 3)
    _ = B (k + 1) (k + 2) := by rw [h2]
    _ = B (k + 2) (P (k + 2) (k + 2)) := B_step_fwd (k + 1) (k + 2)
    _ = a (k + 2) := by rw [h3]; rfl

private lemma boundary_three_steps {k d : ℕ} (hk : 4 ≤ k) (hd : d = 1 ∨ d = 2) :
    B (k - 1) (k + d) = B (k + 2) ((k + 3) + (k + d - 4)) := by
  have hk1 : k - 1 + 1 = k := by omega
  have h1 : P k (k + d) = 2 * k + d := by unfold P; split_ifs <;> omega
  have h2 : P (k + 1) (2 * k + d) = 3 * k + d + 1 := by unfold P; split_ifs <;> omega
  have h3 : P (k + 2) (3 * k + d + 1) = (k + 3) + (k + d - 4) := by unfold P; split_ifs <;> omega
  calc B (k - 1) (k + d)
      = B (k - 1 + 1) (P (k - 1 + 1) (k + d)) := B_step_fwd (k - 1) (k + d)
    _ = B k (2 * k + d) := by rw [hk1, h1]
    _ = B (k + 1) (P (k + 1) (2 * k + d)) := B_step_fwd k (2 * k + d)
    _ = B (k + 1) (3 * k + d + 1) := by rw [h2]
    _ = B (k + 2) (P (k + 2) (3 * k + d + 1)) := B_step_fwd (k + 1) (3 * k + d + 1)
    _ = B (k + 2) ((k + 3) + (k + d - 4)) := by rw [h3]

private lemma hit_range_of_stops :
    ∀ (j k d : ℕ), 4 ≤ k → 0 < d → d ≤ k →
      (step^[j]) (3 * k + 2 * d) % 3 = 0 →
      ∃ i : ℕ, 0 < i ∧ a i = B (k - 1) (k + d) := by
  intro j
  induction j with
  | zero =>
    intro k d hk hd hdk hmod
    induction d using Nat.strong_induction_on generalizing k with
    | h d ihd =>
      by_cases hd4 : 4 ≤ d
      · have heq := ordinary_two_steps hk hd4 hdk
        have hsc : 3 * (k + 2) + 2 * (d - 3) = 3 * k + 2 * d := by omega
        obtain ⟨i, hi, hai⟩ := ihd (d - 3) (by omega) (k + 2) (by omega) (by omega) (by omega)
          (by rwa [hsc])
        refine ⟨i, hi, ?_⟩
        rw [hai, heq]
        rfl
      · by_cases hd3 : d = 3
        · subst hd3
          exact ⟨k + 2, by omega, (stop_at_three hk).symm⟩
        · simp only [Function.iterate_zero, id_eq] at hmod
          omega
  | succ j ihj =>
    intro k d hk hd hdk hmod
    induction d using Nat.strong_induction_on generalizing k with
    | h d ihd =>
      by_cases hd4 : 4 ≤ d
      · have heq := ordinary_two_steps hk hd4 hdk
        have hsc : 3 * (k + 2) + 2 * (d - 3) = 3 * k + 2 * d := by omega
        obtain ⟨i, hi, hai⟩ := ihd (d - 3) (by omega) (k + 2) (by omega) (by omega) (by omega)
          (by rwa [hsc])
        refine ⟨i, hi, ?_⟩
        rw [hai, heq]
        rfl
      · by_cases hd3 : d = 3
        · subst hd3
          exact ⟨k + 2, by omega, (stop_at_three hk).symm⟩
        · have hd12 : d = 1 ∨ d = 2 := by omega
          have heq := boundary_three_steps hk hd12
          have hstep_sc : step (3 * k + 2 * d) = 3 * (k + 3) + 2 * (k + d - 4) := by
            unfold step
            rcases hd12 with rfl | rfl <;> split_ifs <;> omega
          have hmod' : (step^[j]) (3 * (k + 3) + 2 * (k + d - 4)) % 3 = 0 := by
            rw [← hstep_sc]
            simpa only [Function.iterate_succ_apply] using hmod
          obtain ⟨i, hi, hai⟩ := ihj (k + 3) (k + d - 4) (by omega) (by omega) (by omega) hmod'
          refine ⟨i, hi, ?_⟩
          rw [hai, heq]
          rfl

set_option maxRecDepth 4096 in
private lemma bijOn_of_all_stop (hstop : ∀ n : ℕ, 0 < n → stops n) :
    Set.BijOn a {n : ℕ | 0 < n} {n : ℕ | 0 < n} := by
  refine ⟨fun n hn => row_positive n n hn, ?_, ?_⟩
  · intro i _ j _ he
    apply row_injective (max i j)
    rwa [stabilized _ _ (le_max_left i j), stabilized _ _ (le_max_right i j)]
  · intro n hn
    change 0 < n at hn
    change ∃ i : ℕ, 0 < i ∧ a i = n
    by_cases small : n ≤ 11
    · interval_cases n <;> first
        | contradiction
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨11, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
        | exact ⟨5, by decide, by decide⟩
        | exact ⟨3, by decide, by decide⟩
        | exact ⟨6, by decide, by decide⟩
        | exact ⟨4, by decide, by decide⟩
        | exact ⟨21, by decide, by decide⟩
        | exact ⟨36, by decide, by decide⟩
        | exact ⟨15, by decide, by decide⟩
        | exact ⟨10, by decide, by decide⟩
    · let s := (n + 2) / 3
      let d := n - 2 * s - 1
      have hs : 4 ≤ s := by dsimp [s]; omega
      have h1 : 3 * (s - 1) < n := by dsimp [s]; omega
      have h2 : n ≤ 3 * s := by dsimp [s]; omega
      have hd : 0 < d := by dsimp [d]; omega
      have hdu : d ≤ s + 1 := by dsimp [d]; omega
      let n₀ := 3 * (s + 1) + 2 * d
      obtain ⟨j, hj⟩ := hstop n₀ (by dsimp [n₀]; omega)
      obtain ⟨i, hi, eq⟩ := hit_range_of_stops j (s + 1) d (by omega) hd hdu hj
      have hsuc : s - 1 + 1 = s := by omega
      have swap : P s (s + 1 + d) = n := by
        unfold P; dsimp [d]; split_ifs <;> omega
      have he : B s (s + 1 + d) = n := by
        calc B s (s + 1 + d) = B (s - 1) (P s (s + 1 + d)) := by
                conv_lhs => rw [← hsuc]; unfold B
                simp only [hsuc]
             _ = n := by rw [swap, untouched _ _ h1]
      exact ⟨i, hi, eq.trans (by simpa using he)⟩

/-! ### Part 2: Finite-range certificate (`n ≤ 10^6`) and primitive-seed reduction -/

private lemma stopZero {n : ℕ} (h : n % 3 = 0) : stops n := ⟨0, h⟩

private lemma stopPrev {n : ℕ} (h : stops (step n)) : stops n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma stopNext {n : ℕ} (h₀ : n % 3 ≠ 0) (h : stops n) : stops (step n) := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero => exact (h₀ hj).elim
  | succ j => exact ⟨j, by rwa [Function.iterate_succ_apply] at hj⟩

private lemma stepShift (n d : ℕ) : step (n + 3 * d) = step n + 5 * d := by
  have hr : (n + 3 * d) % 3 = n % 3 := by omega
  have hq : (n + 3 * d) / 3 = n / 3 + d := by omega
  unfold step
  rw [hr, hq]
  split <;> omega

private def runPrefix : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | k + 1, n => if n % 3 = 0 then none else runPrefix k (step n)

private lemma prefixShift (k n d : ℕ) :
    runPrefix k (n + 3 ^ k * d) = (runPrefix k n).map (fun y => y + 5 ^ k * d) := by
  induction k generalizing n d with
  | zero => simp [runPrefix]
  | succ k ih =>
    have h₃ : n + 3 ^ (k + 1) * d = n + 3 * (3 ^ k * d) := by rw [pow_succ]; ring
    have h₅ : 5 * (3 ^ k * d) = 3 ^ k * (5 * d) := by ring
    have h₅' : ∀ y, y + 5 ^ k * (5 * d) = y + 5 ^ (k + 1) * d := by intro; rw [pow_succ]; ring
    rw [h₃, runPrefix, runPrefix]
    have hr : (n + 3 * (3 ^ k * d)) % 3 = n % 3 := by omega
    rw [hr]
    split
    · rfl
    · rw [stepShift, h₅, ih]
      simp [h₅']

private lemma prefixStops {k n : ℕ} (h : runPrefix k n = none) : stops n := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    rw [runPrefix] at h
    split at h
    · exact stopZero ‹_›
    · exact stopPrev (ih h)

private lemma prefixBack {k n y : ℕ} (h : runPrefix k n = some y) (hy : stops y) : stops n := by
  induction k generalizing n with
  | zero =>
    simp [runPrefix] at h
    simpa [h] using hy
  | succ k ih =>
    rw [runPrefix] at h
    split at h
    · contradiction
    · exact stopPrev (ih h)

private def covers : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, len, _, _ => len == 0
  | k + 1, len, y, d =>
    if len = 0 then true else if len = 1 then (runPrefix (k + 1) y).isNone else
      let branch := fun r : ℕ =>
        let y' := y + d * r
        y' % 3 == 0 || covers k ((len + 2 - r) / 3) (step y') (5 * d)
      branch 0 && branch 1 && branch 2

private lemma coversSound {k len y d : ℕ} (h : covers k len y d = true)
    (t : ℕ) (ht : t < len) : stops (y + d * t) := by
  induction k generalizing len y d t with
  | zero => simp [covers] at h; omega
  | succ k ih =>
    have hn : len ≠ 0 := by omega
    by_cases h₁ : len = 1
    · have ht₀ : t = 0 := by omega
      have hRun : (runPrefix (k + 1) y).isNone = true := by simpa [covers, hn, h₁] using h
      have htNone : runPrefix (k + 1) y = none := Option.isNone_iff_eq_none.mp hRun
      simpa [ht₀] using prefixStops htNone
    · simp only [covers, if_neg hn, if_neg h₁, Bool.and_eq_true] at h
      let r := t % 3
      let u := t / 3
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      have hrepr : t = r + 3 * u := (Nat.mod_add_div t 3).symm
      have he : y + d * t = (y + d * r) + 3 * (d * u) := by rw [hrepr]; ring
      have hb : ((y + d * r) % 3 == 0 || covers k ((len + 2 - r) / 3) (step (y + d * r)) (5 * d)) = true := by
        interval_cases r
        · exact h.1.1
        · exact h.1.2
        · exact h.2
      rcases Bool.or_eq_true_iff.mp hb with hz | hstep
      · have hz' : (y + d * r) % 3 = 0 := by simpa using hz
        apply stopZero
        rw [he]
        omega
      · have hu : u < (len + 2 - r) / 3 := by omega
        apply stopPrev
        rw [he, stepShift]
        simpa only [Nat.mul_assoc] using ih hstep u hu

private def verifyResidue (bound k fuel r : ℕ) : Bool :=
  match runPrefix k r with
  | none => true
  | some y => covers fuel ((bound + 3 ^ k - r) / 3 ^ k) y (5 ^ k)

private lemma verifyResidueSound {bound k fuel r n : ℕ} (hn : n ≤ bound)
    (hr : n % 3 ^ k = r) (hcheck : verifyResidue bound k fuel r = true) : stops n := by
  let u := n / 3 ^ k
  have he : n = r + 3 ^ k * u := by simpa [hr, u] using (Nat.mod_add_div n (3 ^ k)).symm
  have hpos : 0 < 3 ^ k := by positivity
  have hu : u < (bound + 3 ^ k - r) / 3 ^ k := by
    apply (Nat.lt_div_iff_mul_lt hpos).mpr
    have hh : r + u * 3 ^ k ≤ bound := by rwa [Nat.mul_comm, ← he]
    omega
  have hShift := prefixShift k r u
  cases hp : runPrefix k r with
  | none =>
    apply prefixStops (k := k)
    rw [he, hShift, hp]
    rfl
  | some y =>
    apply prefixBack (k := k) (y := y + 5 ^ k * u)
    · rw [he, hShift, hp]
      rfl
    · exact coversSound (by simpa [verifyResidue, hp] using hcheck) u hu

private def verifyBatch (bound k fuel start width : ℕ) : Bool :=
  (List.range width).all fun i => verifyResidue bound k fuel (start + i)

private lemma verifyBatches {bound k fuel width chunks : ℕ}
    (hw : 0 < width) (hh : 3 ^ k ≤ width * chunks)
    (checked : ∀ j < chunks, verifyBatch bound k fuel (j * width) width = true)
    {n : ℕ} (hn : n ≤ bound) : stops n := by
  let r := n % 3 ^ k
  have hr : r < 3 ^ k := Nat.mod_lt _ (by positivity)
  have hq : r / width < chunks := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [mul_comm] using hr.trans_le hh)
  have hb := checked (r / width) hq
  have hzero := List.all_eq_true.mp hb (r % width) (List.mem_range.mpr (Nat.mod_lt _ hw))
  have he : r / width * width + r % width = r := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  apply verifyResidueSound hn (rfl : n % 3 ^ k = r)
  simpa [he] using hzero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch0 : verifyBatch 1000000 5 45 (0 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch1 : verifyBatch 1000000 5 45 (1 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch2 : verifyBatch 1000000 5 45 (2 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : verifyBatch 1000000 5 45 (3 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : verifyBatch 1000000 5 45 (4 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : verifyBatch 1000000 5 45 (5 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : verifyBatch 1000000 5 45 (6 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : verifyBatch 1000000 5 45 (7 * 27) 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : verifyBatch 1000000 5 45 (8 * 27) 27 = true := by decide +kernel

private theorem checkedBatches (j : ℕ) (hj : j < 9) :
    verifyBatch 1000000 5 45 (j * 27) 27 = true := by
  interval_cases j
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8

private theorem checkedRange (n : ℕ) (hn : n ≤ 1000000) : stops n :=
  verifyBatches (by decide +kernel) (by decide +kernel) checkedBatches hn

private lemma stopByPrimitiveSeeds (B : ℕ) (finite : ∀ n ≤ B, stops n)
    (prim : ∀ n, B < n → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 5 ≠ 3 → stops n) : ∀ n, stops n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ B
    · exact finite n hn
    by_cases hz : n % 3 = 0
    · exact stopZero hz
    by_cases h₀ : n % 5 = 0
    · let m := 3 * (n / 5) + 1
      have hm0 : m % 3 ≠ 0 := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hstep : step m = n := by unfold step m; split <;> omega
      exact hstep ▸ stopNext hm0 (ih m hmn)
    by_cases h₃ : n % 5 = 3
    · let m := 3 * (n / 5) + 2
      have hm0 : m % 3 ≠ 0 := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hstep : step m = n := by unfold step m; split <;> omega
      exact hstep ▸ stopNext hm0 (ih m hmn)
    exact prim n (by omega) hz h₀ h₃

/-! ### Part 3: Exact 5-step (mod 243) 3-adic sieve -/

private def survMod243_1 : Finset ℕ :=
  {4, 22, 49, 52, 79, 97, 124, 133, 139, 160, 166, 178, 184, 205, 211, 220}

private def survMod243_2 : Finset ℕ :=
  {26, 35, 41, 62, 68, 80, 86, 107, 113, 122, 149, 167, 194, 197, 224, 242}

private def checkSieve243 : Bool :=
  (List.range 243).all fun r =>
    r ∈ survMod243_1 || r ∈ survMod243_2 || (runPrefix 5 r).isNone

private theorem checkSieve243_true : checkSieve243 = true := by decide +kernel

private lemma stops_of_not_survMod243 {n : ℕ}
    (h1 : n % 243 ∉ survMod243_1) (h2 : n % 243 ∉ survMod243_2) : stops n := by
  have hr : n % 243 < 243 := Nat.mod_lt _ (by decide)
  have hall := List.all_eq_true.mp checkSieve243_true (n % 243) (List.mem_range.mpr hr)
  have hnone : runPrefix 5 (n % 243) = none := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hall
    rcases hall with (hm1 | hm2) | hnone
    · exact (h1 hm1).elim
    · exact (h2 hm2).elim
    · exact hnone
  have he : n = n % 243 + 3 ^ 5 * (n / 243) := by
    have h243 : (3 : ℕ) ^ 5 = 243 := by decide
    rw [h243]
    exact (Nat.mod_add_div n 243).symm
  apply prefixStops (k := 5)
  rw [he, prefixShift 5 (n % 243) (n / 243), hnone]
  rfl

/-! ### Part 4: Aperiodicity, Mahler `(5/3)^k` scaling limit, and exact 3-adic/fractional-part coupling -/

private lemma step_gt {m : ℕ} (hm : 4 ≤ m) (_h0 : m % 3 ≠ 0) : m < step m := by
  unfold step
  split_ifs <;> omega

private lemma orbit_ge_four {n : ℕ} (hn : 4 ≤ n) (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ∀ k, 4 ≤ (step^[k]) n := by
  intro k
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_of_lt (lt_of_le_of_lt ih (step_gt ih (hsurv k)))

private lemma orbit_strictMono {n : ℕ} (hn : 4 ≤ n) (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    StrictMono (fun k => (step^[k]) n) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Function.iterate_succ_apply']
  exact step_gt (orbit_ge_four hn hsurv k) (hsurv k)

private lemma mod_three_mul_pow (x t : ℕ) :
    x % (3 * 3 ^ t) = 3 * (x / 3 % 3 ^ t) + x % 3 := by
  have hx : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
  have hq : x / 3 = 3 ^ t * (x / 3 / 3 ^ t) + x / 3 % 3 ^ t := (Nat.div_add_mod (x / 3) (3 ^ t)).symm
  have hltq : x / 3 % 3 ^ t < 3 ^ t := Nat.mod_lt _ (by positivity)
  have hlt : 3 * (x / 3 % 3 ^ t) + x % 3 < 3 * 3 ^ t := by omega
  have hrepr : x = (3 * 3 ^ t) * (x / 3 / 3 ^ t) + (3 * (x / 3 % 3 ^ t) + x % 3) := by linarith
  conv_lhs => rw [hrepr]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_three_of_same_itinerary :
    ∀ (t x y : ℕ),
      (∀ j < t, (step^[j]) x % 3 = (step^[j]) y % 3) →
      (∀ j < t, (step^[j]) x % 3 ≠ 0) →
      x % 3 ^ t = y % 3 ^ t
  | 0, x, y, _, _ => by simp [Nat.mod_one]
  | t + 1, x, y, hEq, hNe => by
    have h0Eq : x % 3 = y % 3 := by simpa using hEq 0 (Nat.zero_lt_succ t)
    have hstepEq : step x % 3 ^ t = step y % 3 ^ t := by
      apply mod_pow_three_of_same_itinerary t (step x) (step y)
      · intro j hj
        simpa only [← Function.iterate_succ_apply] using hEq (j + 1) (Nat.succ_lt_succ hj)
      · intro j hj
        simpa only [← Function.iterate_succ_apply] using hNe (j + 1) (Nat.succ_lt_succ hj)
    have hmul : (5 * (x / 3)) % 3 ^ t = (5 * (y / 3)) % 3 ^ t := by
      unfold step at hstepEq
      rw [h0Eq] at hstepEq
      by_cases h1 : y % 3 = 1
      · simpa [h1] using hstepEq
      · simp only [h1, ↓reduceIte] at hstepEq
        have hmodeq : 5 * (x / 3) + 3 ≡ 5 * (y / 3) + 3 [MOD 3 ^ t] := hstepEq
        exact Nat.ModEq.add_right_cancel' 3 hmodeq
    have hcop : Nat.Coprime (3 ^ t) 5 :=
      Nat.Coprime.pow_left t (by decide : Nat.Coprime 3 5)
    have hq : x / 3 % 3 ^ t = y / 3 % 3 ^ t := by
      have hmodeq : 5 * (x / 3) ≡ 5 * (y / 3) [MOD 3 ^ t] := hmul
      exact Nat.ModEq.cancel_left_of_coprime hcop hmodeq
    have hpow : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ']
    rw [hpow, mod_three_mul_pow x t, mod_three_mul_pow y t, hq, h0Eq]

private lemma not_eventually_periodic {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (step^[k + p]) n % 3 = (step^[k]) n % 3 := by
  rintro ⟨K, p, hp, hper⟩
  set x := (step^[K]) n
  set y := (step^[K + p]) n
  have hxy : x < y := orbit_strictMono hn hsurv (by omega : K < K + p)
  have hlt : y < 3 ^ y := by
    have h2 : y < 2 ^ y := Nat.lt_two_pow_self
    have h23 : 2 ^ y ≤ 3 ^ y := Nat.pow_le_pow_left (by decide) y
    omega
  have hmod : x % 3 ^ y = y % 3 ^ y := by
    apply mod_pow_three_of_same_itinerary y x y
    · intro j _
      have h1 : (step^[j]) x = (step^[j + K]) n := by
        simp only [x, ← Function.iterate_add_apply]
      have h2 : (step^[j]) y = (step^[j + (K + p)]) n := by
        simp only [y, ← Function.iterate_add_apply]
      rw [h1, h2]
      have hidx : j + (K + p) = (j + K) + p := by omega
      rw [hidx, hper (j + K) (by omega)]
    · intro j _
      have h1 : (step^[j]) x = (step^[j + K]) n := by
        simp only [x, ← Function.iterate_add_apply]
      rw [h1]
      exact hsurv (j + K)
  rw [Nat.mod_eq_of_lt (lt_trans hxy hlt), Nat.mod_eq_of_lt hlt] at hmod
  omega

private lemma exists_mod_eq_one {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (K : ℕ) :
    ∃ j ≥ K, (step^[j]) n % 3 = 1 := by
  by_contra h
  push Not at h
  apply not_eventually_periodic hn hsurv
  refine ⟨K, 1, by omega, fun k hk => ?_⟩
  have h1 : (step^[k]) n % 3 = 2 := by
    have hne0 := hsurv k
    have hne1 := h k hk
    omega
  have h2 : (step^[k + 1]) n % 3 = 2 := by
    have hne0 := hsurv (k + 1)
    have hne1 := h (k + 1) (by omega)
    omega
  rw [h1, h2]

private lemma exists_mod_eq_two {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (K : ℕ) :
    ∃ j ≥ K, (step^[j]) n % 3 = 2 := by
  by_contra h
  push Not at h
  apply not_eventually_periodic hn hsurv
  refine ⟨K, 1, by omega, fun k hk => ?_⟩
  have h1 : (step^[k]) n % 3 = 1 := by
    have hne0 := hsurv k
    have hne2 := h k hk
    omega
  have h2 : (step^[k + 1]) n % 3 = 1 := by
    have hne0 := hsurv (k + 1)
    have hne2 := h (k + 1) (by omega)
    omega
  rw [h1, h2]

private noncomputable def defect (m : ℕ) : ℝ :=
  if m % 3 = 1 then 1 else 1 / 5

private lemma step_real_eq {m : ℕ} (h0 : m % 3 ≠ 0) :
    (m : ℝ) - (3 / 5 : ℝ) * (step m : ℝ) = defect m := by
  unfold step defect
  by_cases h1 : m % 3 = 1
  · simp only [h1, ↓reduceIte]
    have hm : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m = 3 * (m / 3) + 1)
    push_cast
    linarith
  · simp only [h1, ↓reduceIte]
    have hm : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : m = 3 * (m / 3) + 2)
    push_cast
    linarith

private noncomputable def scaled (n k : ℕ) : ℝ :=
  (3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ)

private lemma scaled_diff {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) (k : ℕ) :
    scaled n k - scaled n (k + 1) = (3 / 5 : ℝ) ^ k * defect ((step^[k]) n) := by
  unfold scaled
  rw [Function.iterate_succ_apply', pow_succ]
  have hstep := step_real_eq (hsurv k)
  calc (3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ) -
        (3 / 5 : ℝ) ^ k * (3 / 5 : ℝ) * (step ((step^[k]) n) : ℝ)
      = (3 / 5 : ℝ) ^ k * (((step^[k]) n : ℝ) - (3 / 5 : ℝ) * (step ((step^[k]) n) : ℝ)) := by ring
    _ = (3 / 5 : ℝ) ^ k * defect ((step^[k]) n) := by rw [hstep]

private lemma scaled_antitone {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    Antitone (scaled n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hd := scaled_diff hsurv k
  have hdef : 0 ≤ defect ((step^[k]) n) := by unfold defect; split_ifs <;> norm_num
  have hpow : 0 ≤ (3 / 5 : ℝ) ^ k := by positivity
  nlinarith

private lemma geom_sum_Ico (k m : ℕ) (hkm : k ≤ m) :
    ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j = (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ih, pow_succ]
    ring

private lemma scaled_sub_eq_sum {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0)
    {k m : ℕ} (hkm : k ≤ m) :
    scaled n k - scaled n m = ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ← ih, ← scaled_diff hsurv m]
    ring

private lemma scaled_sub_bounds {n : ℕ} (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0)
    {k m : ℕ} (hkm : k ≤ m) :
    (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) ≤ scaled n k - scaled n m ∧
    scaled n k - scaled n m ≤ (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) := by
  rw [scaled_sub_eq_sum hsurv hkm]
  have hlo : ∑ j ∈ Finset.Ico k m, (1 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤
      ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ j := by positivity
    have hdef : (1 / 5 : ℝ) ≤ defect ((step^[j]) n) := by unfold defect; split_ifs <;> norm_num
    nlinarith
  have hhi : ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j * defect ((step^[j]) n) ≤
      ∑ j ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ j := by positivity
    have hdef : defect ((step^[j]) n) ≤ 1 := by unfold defect; split_ifs <;> norm_num
    nlinarith
  rw [← Finset.mul_sum, geom_sum_Ico k m hkm] at hlo
  rw [geom_sum_Ico k m hkm] at hhi
  constructor <;> linarith

private lemma exists_mahler_limit_coupled {n : ℕ} (hn : 4 ≤ n)
    (hsurv : ∀ j, (step^[j]) n % 3 ≠ 0) :
    ∃ α : ℝ, 0 < α ∧
      (∀ k : ℕ, (1 / 2 : ℝ) < ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) ∧
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) ∧
      (∀ k : ℕ, (step^[k]) n % 3 = 1 ↔ (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k)) ∧
      (∀ k : ℕ, ((step^[k]) n : ℤ) =
        3 * ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ +
          if (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) then 4 else 2) := by
  have hbdd : BddBelow (Set.range (scaled n)) := by
    refine ⟨(n : ℝ) - 5 / 2, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hhi := (scaled_sub_bounds hsurv (Nat.zero_le m)).2
    have h0 : scaled n 0 = (n : ℝ) := by simp [scaled]
    have hpow : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
    linarith
  set α := ⨅ m, scaled n m
  have htend : Filter.Tendsto (scaled n) Filter.atTop (nhds α) :=
    tendsto_atTop_ciInf (scaled_antitone hsurv) hbdd
  have hpowTend : Filter.Tendsto (fun m : ℕ => (3 / 5 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hα_pos : 0 < α := by
    have hge : (n : ℝ) - 5 / 2 ≤ α := by
      refine le_ciInf fun m => ?_
      have hhi := (scaled_sub_bounds hsurv (Nat.zero_le m)).2
      have h0 : scaled n 0 = (n : ℝ) := by simp [scaled]
      have hpow : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
      linarith
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hstrict : ∀ k : ℕ, (1 / 2 : ℝ) < ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
      ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ) := by
    intro k
    have hcancel : (5 / 3 : ℝ) ^ k * (3 / 5 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hdelta : ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k = (5 / 3 : ℝ) ^ k * (scaled n k - α) := by
      unfold scaled
      calc ((step^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k
          = 1 * ((step^[k]) n : ℝ) - (5 / 3 : ℝ) ^ k * α := by ring
        _ = ((5 / 3 : ℝ) ^ k * (3 / 5 : ℝ) ^ k) * ((step^[k]) n : ℝ) - (5 / 3 : ℝ) ^ k * α := by rw [hcancel]
        _ = (5 / 3 : ℝ) ^ k * ((3 / 5 : ℝ) ^ k * ((step^[k]) n : ℝ) - α) := by ring
    rw [hdelta]
    have h53pos : 0 < (5 / 3 : ℝ) ^ k := by positivity
    constructor
    · obtain ⟨j, hkj, hj1⟩ := exists_mod_eq_one hn hsurv k
      have hge : (1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤ scaled n k - α := by
        have hlim1 : Filter.Tendsto (fun m => (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) +
            (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j) Filter.atTop
            (nhds ((1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - 0) + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j)) := by
          exact ((tendsto_const_nhds.sub hpowTend).const_mul (1 / 2 : ℝ)).add tendsto_const_nhds
        have hlim2 : Filter.Tendsto (fun m => scaled n k - scaled n m) Filter.atTop
            (nhds (scaled n k - α)) := tendsto_const_nhds.sub htend
        have hev : ∀ᶠ m in Filter.atTop,
            (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) + (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j ≤
              scaled n k - scaled n m := by
          rw [Filter.eventually_atTop]
          refine ⟨j + 1, fun m hm => ?_⟩
          have hkm : k ≤ m := by omega
          rw [scaled_sub_eq_sum hsurv hkm]
          have hjmem : j ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨hkj, by omega⟩
          have hsum : ∑ i ∈ Finset.Ico k m, ((1 / 5 : ℝ) * (3 / 5 : ℝ) ^ i +
              if i = j then (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j else 0) ≤
              ∑ i ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ i * defect ((step^[i]) n) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hpow : 0 ≤ (3 / 5 : ℝ) ^ i := by positivity
            by_cases hij : i = j
            · subst hij
              have hdef : defect ((step^[i]) n) = 1 := by simp [defect, hj1]
              rw [if_pos rfl, hdef]
              linarith
            · rw [if_neg hij]
              have hdef : (1 / 5 : ℝ) ≤ defect ((step^[i]) n) := by unfold defect; split_ifs <;> norm_num
              nlinarith
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, geom_sum_Ico k m hkm,
              Finset.sum_ite_eq' _ j, if_pos hjmem] at hsum
          linarith
        simpa using le_of_tendsto_of_tendsto hlim1 hlim2 hev
      have hposj : 0 < (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
      have hstrict_u : (1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k < scaled n k - α := by linarith
      calc (1 / 2 : ℝ) = (5 / 3 : ℝ) ^ k * ((1 / 2 : ℝ) * (3 / 5 : ℝ) ^ k) := by
            rw [← mul_assoc, mul_comm ((5 / 3 : ℝ) ^ k), mul_assoc, hcancel]; ring
        _ < (5 / 3 : ℝ) ^ k * (scaled n k - α) := mul_lt_mul_of_pos_left hstrict_u h53pos
    · obtain ⟨j, hkj, hj2⟩ := exists_mod_eq_two hn hsurv k
      have hle : scaled n k - α ≤ (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by
        have hlim1 : Filter.Tendsto (fun m => scaled n k - scaled n m) Filter.atTop
            (nhds (scaled n k - α)) := tendsto_const_nhds.sub htend
        have hlim2 : Filter.Tendsto (fun m => (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) -
            (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j) Filter.atTop
            (nhds ((5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - 0) - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j)) := by
          exact ((tendsto_const_nhds.sub hpowTend).const_mul (5 / 2 : ℝ)).sub tendsto_const_nhds
        have hev : ∀ᶠ m in Filter.atTop,
            scaled n k - scaled n m ≤
              (5 / 2 : ℝ) * ((3 / 5 : ℝ) ^ k - (3 / 5 : ℝ) ^ m) - (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by
          rw [Filter.eventually_atTop]
          refine ⟨j + 1, fun m hm => ?_⟩
          have hkm : k ≤ m := by omega
          rw [scaled_sub_eq_sum hsurv hkm]
          have hjmem : j ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨hkj, by omega⟩
          have hsum : ∑ i ∈ Finset.Ico k m, (3 / 5 : ℝ) ^ i * defect ((step^[i]) n) ≤
              ∑ i ∈ Finset.Ico k m, ((3 / 5 : ℝ) ^ i -
                if i = j then (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hpow : 0 ≤ (3 / 5 : ℝ) ^ i := by positivity
            by_cases hij : i = j
            · subst hij
              have hdef : defect ((step^[i]) n) = 1 / 5 := by
                unfold defect
                have : (step^[i]) n % 3 ≠ 1 := by omega
                simp [this]
              rw [if_pos rfl, hdef]
              linarith
            · rw [if_neg hij]
              have hdef : defect ((step^[i]) n) ≤ 1 := by unfold defect; split_ifs <;> norm_num
              nlinarith
          rw [Finset.sum_sub_distrib, geom_sum_Ico k m hkm,
              Finset.sum_ite_eq' _ j, if_pos hjmem] at hsum
          linarith
        simpa using le_of_tendsto_of_tendsto hlim1 hlim2 hev
      have hposj : 0 < (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
      have hstrict_u : scaled n k - α < (5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k := by linarith
      calc (5 / 3 : ℝ) ^ k * (scaled n k - α)
          < (5 / 3 : ℝ) ^ k * ((5 / 2 : ℝ) * (3 / 5 : ℝ) ^ k) := mul_lt_mul_of_pos_left hstrict_u h53pos
        _ = (5 / 2 : ℝ) := by
            rw [← mul_assoc, mul_comm ((5 / 3 : ℝ) ^ k), mul_assoc, hcancel]; ring
  have hstep_all : ∀ k : ℕ,
      ((1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) ∧
      ((step^[k]) n % 3 = 1 ↔ (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k)) ∧
      (((step^[k]) n : ℤ) =
        3 * ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ +
          if (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) then 4 else 2) := by
    intro k
    set xk := (step^[k]) n
    set δk := (xk : ℝ) - α * (5 / 3 : ℝ) ^ k
    set δnext := ((step^[k + 1]) n : ℝ) - α * (5 / 3 : ℝ) ^ (k + 1)
    have hnext := hstrict (k + 1)
    have hrel : δk = defect xk + (3 / 5 : ℝ) * δnext := by
      have hstep := step_real_eq (hsurv k)
      have hxk1 : (step^[k + 1]) n = step xk := Function.iterate_succ_apply' step k n
      simp only [δk, δnext, hxk1, pow_succ]
      linarith
    by_cases h1 : xk % 3 = 1
    · have hdef : defect xk = 1 := by simp [defect, h1]
      have hδ_lo : (13 / 10 : ℝ) < δk := by linarith [hrel, hdef, hnext.1]
      have hδ_hi : δk < (5 / 2 : ℝ) := (hstrict k).2
      have hxk_eq : (xk : ℝ) = 3 * ((xk / 3 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : xk = 3 * (xk / 3) + 1)
      let z : ℤ := ((xk / 3 : ℕ) : ℤ) - 1
      have hz : (z : ℝ) = ((xk / 3 : ℕ) : ℝ) - 1 := by
        simp only [z, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      have hval : (α / 3) * (5 / 3 : ℝ) ^ k = (z : ℝ) + (4 / 3 - δk / 3) := by
        linarith [show δk = (xk : ℝ) - α * (5 / 3 : ℝ) ^ k from rfl, hxk_eq, hz]
      have hfr : Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) = 4 / 3 - δk / 3 := by
        rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hfl : ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ = z := by
        rw [hval, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, add_zero]
      have hgt : (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) := by rw [hfr]; linarith
      refine ⟨⟨by rw [hfr]; linarith, by rw [hfr]; linarith, by rw [hfr]; linarith⟩,
        ⟨fun _ => hgt, fun _ => h1⟩, ?_⟩
      rw [hfl, if_pos hgt]
      dsimp only [z]
      omega
    · have hdef : defect xk = 1 / 5 := by simp [defect, h1]
      have hδ_lo : (1 / 2 : ℝ) < δk := (hstrict k).1
      have hδ_hi : δk < (17 / 10 : ℝ) := by linarith [hrel, hdef, hnext.2]
      have hxk_eq : (xk : ℝ) = 3 * ((xk / 3 : ℕ) : ℝ) + 2 := by
        have := hsurv k
        exact_mod_cast (by omega : xk = 3 * (xk / 3) + 2)
      let z : ℤ := ((xk / 3 : ℕ) : ℤ)
      have hz : (z : ℝ) = ((xk / 3 : ℕ) : ℝ) := by simp only [z, Int.cast_natCast]
      have hval : (α / 3) * (5 / 3 : ℝ) ^ k = (z : ℝ) + (2 / 3 - δk / 3) := by
        linarith [show δk = (xk : ℝ) - α * (5 / 3 : ℝ) ^ k from rfl, hxk_eq, hz]
      have hfr : Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) = 2 / 3 - δk / 3 := by
        rw [hval, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hfl : ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ = z := by
        rw [hval, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, add_zero]
      have hnotgt : ¬ ((1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k)) := by
        rw [hfr]; linarith
      refine ⟨⟨by rw [hfr]; linarith, by rw [hfr]; linarith, by rw [hfr]; linarith⟩,
        ⟨fun h => (h1 h).elim, fun h => (hnotgt h).elim⟩, ?_⟩
      rw [hfl, if_neg hnotgt]
      dsimp only [z]
      have := hsurv k
      omega
  exact ⟨α, hα_pos, hstrict,
    fun k => (hstep_all k).1,
    fun k => (hstep_all k).2.1,
    fun k => (hstep_all k).2.2⟩

end A064537R2

namespace OMA.R_oeis_a064537_R2
open A064537R2

/-- Surviving large primitive seeds with `n % 243` in the 16-element mod-243 sieve class
(`n ≡ 1 (mod 3)`) equipped with an aperiodic, coupled Mahler `(5/3)^k` scaling limit
still reach a multiple of 3. -/
def H1 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  ∀ n : ℕ, 1000000 < n →
    n % 243 ∈ ({4, 22, 49, 52, 79, 97, 124, 133, 139, 160, 166, 178, 184, 205, 211, 220} : Finset ℕ) →
    n % 5 ≠ 0 → n % 5 ≠ 3 →
    ∀ α : ℝ, 0 < α →
      (¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (f^[k + p]) n % 3 = (f^[k]) n % 3) →
      (∀ k : ℕ, (1 / 2 : ℝ) < ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) →
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) →
      (∀ k : ℕ, (f^[k]) n % 3 = 1 ↔ (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k)) →
      (∀ k : ℕ, ((f^[k]) n : ℤ) =
        3 * ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ +
          if (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) then 4 else 2) →
      ∃ j : ℕ, (f^[j]) n % 3 = 0

/-- Surviving large primitive seeds with `n % 243` in the 16-element mod-243 sieve class
(`n ≡ 2 (mod 3)`) equipped with an aperiodic, coupled Mahler `(5/3)^k` scaling limit
still reach a multiple of 3. -/
def H2 : Prop :=
  let f := fun n : ℕ => if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3
  ∀ n : ℕ, 1000000 < n →
    n % 243 ∈ ({26, 35, 41, 62, 68, 80, 86, 107, 113, 122, 149, 167, 194, 197, 224, 242} : Finset ℕ) →
    n % 5 ≠ 0 → n % 5 ≠ 3 →
    ∀ α : ℝ, 0 < α →
      (¬ ∃ K p : ℕ, 0 < p ∧ ∀ k : ℕ, K ≤ k → (f^[k + p]) n % 3 = (f^[k]) n % 3) →
      (∀ k : ℕ, (1 / 2 : ℝ) < ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k ∧
        ((f^[k]) n : ℝ) - α * (5 / 3 : ℝ) ^ k < (5 / 2 : ℝ)) →
      (∀ k : ℕ, (1 / 10 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) < (9 / 10 : ℝ) ∧
        Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) ≠ (1 / 2 : ℝ)) →
      (∀ k : ℕ, (f^[k]) n % 3 = 1 ↔ (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k)) →
      (∀ k : ℕ, ((f^[k]) n : ℤ) =
        3 * ⌊(α / 3) * (5 / 3 : ℝ) ^ k⌋ +
          if (1 / 2 : ℝ) < Int.fract ((α / 3) * (5 / 3 : ℝ) ^ k) then 4 else 2) →
      ∃ j : ℕ, (f^[j]) n % 3 = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064537.main := by
  intro h1 h2
  apply bijOn_of_all_stop
  intro n _
  refine stopByPrimitiveSeeds 1000000 checkedRange ?_ n
  intro m hbig _hm3 hm50 hm53
  by_cases hs1 : m % 243 ∈ survMod243_1
  · unfold stops
    by_contra hno
    push Not at hno
    have hm4 : 4 ≤ m := by omega
    have haper := not_eventually_periodic hm4 hno
    obtain ⟨α, hα, hbounds, hfract, hcouple, hrecon⟩ := exists_mahler_limit_coupled hm4 hno
    obtain ⟨j, hj⟩ := h1 m hbig hs1 hm50 hm53 α hα haper hbounds hfract hcouple hrecon
    exact hno j hj
  · by_cases hs2 : m % 243 ∈ survMod243_2
    · unfold stops
      by_contra hno
      push Not at hno
      have hm4 : 4 ≤ m := by omega
      have haper := not_eventually_periodic hm4 hno
      obtain ⟨α, hα, hbounds, hfract, hcouple, hrecon⟩ := exists_mahler_limit_coupled hm4 hno
      obtain ⟨j, hj⟩ := h2 m hbig hs2 hm50 hm53 α hα haper hbounds hfract hcouple hrecon
      exact hno j hj
    · exact stops_of_not_survMod243 hs1 hs2

end OMA.R_oeis_a064537_R2
