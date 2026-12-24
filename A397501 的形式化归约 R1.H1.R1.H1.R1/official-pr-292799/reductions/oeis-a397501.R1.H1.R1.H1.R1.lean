import OMAReductions.R_oeis_a397501_R1_H1_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Disjoint balanced signed relations in odd Pascal rows

This reduction splits `OMA.R_oeis_a397501_R1_H1_R1.H1` (that no odd Pascal row
`2*m+1` admits two disjoint nonempty `{-1, 0, 1}`-relations on its left half
`0, ..., m`) as follows:

1. For all `m < 71` (odd rows `n = 1, 3, ..., 141`), we certify an explicit pivot
   index `t ≤ m` whose deletion eliminates every nontrivial balanced signed
   relation, using a sound natural-arithmetic gcd/size-bound scanner verified in
   the Lean kernel. Since two disjoint relations cannot both be nonzero at `t`,
   one of them must vanish identically.

2. For `m ≥ 71`, any pair of disjoint nonempty balanced signed relations can be
   shrunk to a pair `(u, v)` of disjoint **indecomposable** (minimal-support)
   balanced signed relations with spans `[p, q]` and `[a, b]`. We prove that
   every indecomposable balanced signed relation satisfies:
   - support size at least 3 and span width `p + 2 ≤ q` (by strict monotonicity
     of `C(2*m+1, ·)` on `0..m`),
   - sign balance (both `+1` and `-1` occur),
   - parity balance (`∑_{i ∈ supp} C(n, i)` is even),
   - the superincreasing prefix threshold `n + 1 < 3 * q`,
   - both endpoint divisibilities `n - p ∣ q.descFactorial (q - p)` and
     `q ∣ (n - p).descFactorial (q - p)`.

3. By disjointness of supports, the endpoints of `u` and `v` are pairwise
   distinct. Breaking symmetry so that `p < a` yields three mutually exclusive
   geometric configurations:
   - `H1`: separated spans (`p < q < a < b`),
   - `H2`: nested spans (`p < a < b < q`),
   - `H3`: crossing spans (`p < a < q < b`).
-/

namespace OMA.R_oeis_a397501_R1_H1_R1_H1_R1
open Finset

/-- A signed digit is zero or has absolute value one. -/
lemma digitCases (x : ℤ) (hx : |x| ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [abs_le] at hx
  omega

/-- A possible change of target after exposing a signed digit. -/
lemma moveTarget (x z : ℤ) (a : ℕ) (hx : |x| ≤ 1) :
    let t := (x*(a:ℤ)+z).natAbs
    z.natAbs = t ∨ z.natAbs = t+a ∨ z.natAbs = t-a+(a-t) := by
  dsimp only
  rcases digitCases x hx with h|h|h
  · rw [h, neg_one_mul]
    omega
  · rw [h, zero_mul, zero_add]
    exact Or.inl rfl
  · rw [h, one_mul]
    omega

/-- A list scanner carries a size bound, a common divisor, an exclusion test,
and a test that only the zero vector gives zero. All use only natural arithmetic. -/
lemma scanner (w : ℕ → ℕ) (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) (l : List ℕ) :
    let step := (fun (x : ℕ) (r : ℕ × ℕ × (ℕ → Bool) × Bool) =>
      (x+r.1, Nat.gcd x r.2.1, (fun t =>
        decide (x+r.1 < t) || (t % Nat.gcd x r.2.1 != 0) ||
          (r.2.2.1 t && r.2.2.1 (t+x) && r.2.2.1 (t-x+(x-t)))),
        r.2.2.2 && r.2.2.1 x))
    let start : ℕ × ℕ × (ℕ → Bool) × Bool := (0, 0, (fun t => t != 0), true)
    let r := (l.map w).foldr step start
    let z := (l.map (fun i => f i * (w i : ℤ))).sum
    z.natAbs ≤ r.1 ∧ (r.2.1 : ℤ) ∣ z ∧ r.2.2.1 z.natAbs = false ∧
      (z = 0 → r.2.2.2 = true → ∀ i ∈ l, f i = 0) := by
  intro step start
  induction l with
  | nil => simp [start]
  | cons i l ih =>
    let a := w i
    let r := (l.map w).foldr step start
    let z := (l.map (fun j => f j * (w j : ℤ))).sum
    let y := f i*(a:ℤ)+z
    change z.natAbs ≤ r.1 ∧ (r.2.1 : ℤ) ∣ z ∧ r.2.2.1 z.natAbs = false ∧
      (z = 0 → r.2.2.2 = true → ∀ j ∈ l, f j = 0) at ih
    obtain ⟨hl,hd,hno,hsafe⟩ := ih
    have hy : y.natAbs ≤ a+r.1 := by
      have h := hf i
      unfold y
      rcases digitCases (f i) h with hh|hh|hh <;>
        rw [hh] <;> simp only [neg_one_mul, zero_mul, one_mul, zero_add] <;> omega
    have hg : (Nat.gcd a r.2.1:ℤ) ∣ y := by
      have ha := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a r.2.1)
      have hb := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a r.2.1)
      exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_trans hb hd)
    change y.natAbs ≤ (step a r).1 ∧ ((step a r).2.1:ℤ) ∣ y ∧
      (step a r).2.2.1 y.natAbs = false ∧
      (y = 0 → (step a r).2.2.2 = true → ∀ j ∈ i::l, f j = 0)
    refine ⟨hy,hg,?_,?_⟩
    · have hg' := Int.natAbs_dvd_natAbs.mpr hg
      rw [Int.natAbs_natCast] at hg'
      have hmod := Nat.mod_eq_zero_of_dvd hg'
      have hm : z.natAbs = y.natAbs ∨ z.natAbs = y.natAbs+a ∨
          z.natAbs = y.natAbs-a+(a-y.natAbs) := moveTarget (f i) z a (hf i)
      change (decide (a+r.1 < y.natAbs) || (y.natAbs % Nat.gcd a r.2.1 != 0) ||
        (r.2.2.1 y.natAbs && r.2.2.1 (y.natAbs+a) && r.2.2.1 (y.natAbs-a+(a-y.natAbs)))) = false
      rcases hm with h|h|h <;> rw [h] at hno <;> simp [hmod, not_lt.mpr hy, hno]
    · intro hzero hpass
      have ht : r.2.2.2 = true ∧ r.2.2.1 a = true := Bool.and_eq_true_iff.mp hpass
      have hi : f i = 0 := by
        by_contra hn
        have hza : z.natAbs = a := by
          unfold y at hzero
          rcases digitCases (f i) (hf i) with h|h|h <;>
            rw [h] at hzero <;> simp only [neg_one_mul, one_mul, zero_mul] at hzero <;> omega
        rw [hza, ht.2] at hno
        contradiction
      have hz : z = 0 := by simpa [y,hi] using hzero
      intro j hj
      rcases List.mem_cons.mp hj with h|h
      · exact h ▸ hi
      exact hsafe hz ht.1 j h

/-- Certifying the row after deleting one pivot eliminates every disjoint pair
of balanced signed relations on that row. -/
lemma pivotCert (m p : ℕ) (l : List ℕ)
    (hcover : (p::l).Nodup ∧ (p::l).length = m+1 ∧ ∀ i ∈ p::l, i ≤ m)
    (hpass :
      let w := fun i => (2*m+1).descFactorial i / i.factorial
      let step := (fun (x : ℕ) (r : ℕ × ℕ × (ℕ → Bool) × Bool) =>
      (x+r.1, Nat.gcd x r.2.1, (fun t =>
        decide (x+r.1 < t) || (t % Nat.gcd x r.2.1 != 0) ||
          (r.2.2.1 t && r.2.2.1 (t+x) && r.2.2.1 (t-x+(x-t)))),
        r.2.2.2 && r.2.2.1 x))
      let start : ℕ × ℕ × (ℕ → Bool) × Bool := (0, 0, (fun t => t != 0), true)
      ((l.map w).foldr step start).2.2.2 = true) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  obtain ⟨hnd,hlen,hbound⟩ := hcover
  have hp : p < m+1 := Nat.lt_succ_of_le (hbound p (by simp))
  have he : (p::l).toFinset = range (m+1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (hbound i (List.mem_toFinset.mp hi)))
    rw [List.toFinset_card_of_nodup hnd, card_range, hlen]
  refine ⟨⟨p,hp⟩,?_⟩
  intro f hf ht hsum
  let F (i : ℕ) : ℤ := if h : i < m+1 then f ⟨i,h⟩ else 0
  let w (i : ℕ) := (2*m+1).descFactorial i / i.factorial
  have hw (i : ℕ) : w i = (2*m+1).choose i :=
    (Nat.choose_eq_descFactorial_div_factorial _ _).symm
  have hF : ∀ i, |F i| ≤ 1 := by
    intro i
    unfold F
    split
    · exact hf _
    · decide
  have hFp : F p = 0 := by simpa only [F,dif_pos hp] using ht
  have hz : (l.map fun i => F i * (w i:ℤ)).sum = 0 := by
    have hs : ∑ i ∈ range (m+1), F i * (w i:ℤ) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [F, hw, dif_pos (Fin.isLt _), Fin.eta] using hsum
    rw [← he, List.sum_toFinset _ hnd, List.map_cons, List.sum_cons,
        hFp, zero_mul, zero_add] at hs
    exact hs
  have hzero := (scanner w F hF l).2.2.2 hz hpass
  funext i
  have hi : i.val ∈ p::l := List.mem_toFinset.mp (by rw [he]; exact mem_range.mpr i.isLt)
  have hz' : F i.val = 0 := by
    rcases List.mem_cons.mp hi with h|h
    · rw [h,hFp]
    exact hzero _ h
  simpa only [F,dif_pos i.isLt,Fin.eta,Pi.zero_apply] using hz'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified0 (m : ℕ) (hlo : 0 ≤ m) (hhi : m ≤ 3) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 0 0 [] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 1 0 [1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 2 0 [2,1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 3 0 [3,2,1] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified4 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 7) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 4 0 [1,2,4,3] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 5 1 [0,5,2,4,3] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 6 4 [0,6,5,3,2,1] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 7 6 [7,5,0,1,2,4,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified8 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 11) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 8 4 [0,1,8,7,6,5,3,2] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 9 1 [0,2,9,3,8,7,6,5,4] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 10 7 [0,1,2,3,4,10,9,8,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 11 9 [0,11,1,10,8,7,2,6,5,4,3] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified12 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 15) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 12 10 [0,1,2,12,11,3,9,8,7,4,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 13 11 [0,13,1,2,3,4,12,5,10,9,8,7,6] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 14 12 [0,1,2,14,13,3,4,5,6,11,7,8,10,9] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 15 3 [0,1,2,4,5,6,7,8,15,14,13,12,11,10,9] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified16 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 17) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 16 12 [0,1,2,3,4,16,15,14,13,11,10,9,8,7,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 17 0 [17,1,2,3,4,5,6,16,15,14,7,8,13,9,10,12,11] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified18 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 21) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 18 3 [0,18,17,1,2,4,5,6,7,8,16,15,14,9,10,13,12,11] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 19 16 [19,0,1,2,18,17,15,14,13,12,11,10,9,8,7,6,3,5,4] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 20 17 [0,1,2,3,4,20,19,18,16,15,14,13,12,11,10,9,8,5,7,6] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 21 3 [0,1,2,4,5,6,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified22 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 25) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 22 7 [0,1,2,3,4,5,6,8,22,21,20,19,18,9,17,10,11,12,13,14,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 23 18 [0,23,1,2,3,4,5,6,7,8,9,10,22,21,20,19,11,17,12,13,14,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 24 9 [0,1,2,24,23,3,4,5,6,7,8,10,11,12,22,21,20,19,18,13,14,17,16,15] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 25 17 [0,25,1,2,3,4,24,23,5,6,7,8,9,10,22,21,20,19,18,16,15,14,11,13,12] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified26 (m : ℕ) (hlo : 26 ≤ m) (hhi : m ≤ 29) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 26 1 [0,2,3,4,5,6,26,25,24,23,7,8,9,10,11,12,13,14,15,16,22,21,20,19,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 27 0 [1,2,27,3,4,5,6,7,8,26,25,24,23,9,22,10,11,12,13,14,15,16,21,20,19,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 28 19 [0,1,2,3,4,5,6,7,8,9,10,28,27,26,25,24,23,11,22,12,13,14,21,15,16,20,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 29 7 [0,29,1,2,3,4,5,6,8,9,10,11,12,28,27,26,25,24,23,13,22,14,15,16,21,17,18,20,19] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified30 (m : ℕ) (hlo : 30 ≤ m) (hhi : m ≤ 33) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 30 26 [0,1,2,30,29,3,28,27,25,24,23,22,21,20,19,4,18,17,16,15,14,13,12,11,10,9,8,7,6,5] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 31 14 [31,0,1,2,3,4,30,29,5,6,7,8,9,10,28,27,26,25,24,23,22,21,20,19,18,17,16,15,13,12,11] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 32 0 [1,2,3,4,32,31,5,6,30,29,7,8,9,10,11,12,28,27,26,13,25,14,15,16,17,18,24,23,19,20,22,21] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 33 10 [0,1,2,3,4,5,6,7,8,33,32,31,30,29,9,11,12,13,14,28,27,26,15,25,24,23,22,21,20,19,18,17,16] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified34 (m : ℕ) (hlo : 34 ≤ m) (hhi : m ≤ 37) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 34 5 [0,1,2,3,4,6,7,8,9,10,34,33,32,31,30,29,11,28,27,26,25,24,23,22,21,20,19,12,18,17,16,15,14,13] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 35 1 [0,2,3,4,5,6,7,8,9,10,11,12,35,34,33,32,31,30,29,13,28,27,26,25,24,23,22,21,20,19,14,15,16,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 36 30 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,36,35,34,33,32,31,29,15,28,27,26,25,24,23,22,21,20,19,16,18,17] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 37 25 [0,37,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,36,35,34,33,32,31,30,29,17,28,27,26,24,23,22,21,20,19,18] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma certified38 (m : ℕ) (hlo : 38 ≤ m) (hhi : m ≤ 41) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 38 12 [0,1,2,3,4,38,37,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,36,35,34,33,32,31,30,29,28,21,22,27,23,24,26,25] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 39 10 [0,1,2,3,4,5,6,7,8,39,38,37,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,36,35,34,33,32,31] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 40 11 [0,1,2,3,4,5,6,7,8,9,10,12,13,14,40,39,38,37,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,30,31,32,35,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 41 37 [0,41,1,2,3,4,5,6,7,8,9,10,11,12,40,39,38,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,32,33,35,34] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified42 (m : ℕ) (hlo : 42 ≤ m) (hhi : m ≤ 45) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 42 0 [2,1,34,17,42,41,3,4,6,5,12,11,10,9,8,7,14,13,18,16,15,40,39,38,37,35,30,25,36,33,32,31,29,28,27,26,20,19,21,22,24,23] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 43 40 [29,0,43,1,4,3,2,42,41,5,6,8,7,14,13,12,11,10,9,16,15,39,38,37,20,19,18,17,36,35,34,33,32,31,30,27,28,26,25,24,23,22,21] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 44 1 [0,44,43,2,3,4,5,6,42,41,7,8,9,10,11,12,13,14,15,16,17,18,40,39,38,37,19,20,21,22,36,35,34,33,23,32,31,30,29,28,27,26,25,24] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 45 0 [2,1,45,44,43,5,4,3,8,7,6,42,41,9,10,12,11,39,26,13,18,17,16,15,14,20,19,40,38,37,24,23,22,21,35,28,36,34,33,25,27,32,31,30,29] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified46 (m : ℕ) (hlo : 46 ≤ m) (hhi : m ≤ 49) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 46 23 [31,0,46,24,1,4,3,2,45,44,43,7,6,5,10,9,8,42,41,11,12,14,13,20,19,18,17,16,15,22,21,26,25,40,39,38,37,36,35,34,33,27,28,32,30,29] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 47 31 [47,1,0,38,19,33,32,2,6,5,4,3,12,11,10,9,8,7,14,13,16,15,46,45,44,43,42,41,40,39,37,36,35,34,30,29,28,27,26,17,25,20,18,21,22,24,23] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 48 43 [0,48,47,3,2,1,8,7,6,5,4,46,45,44,11,10,9,14,13,12,42,41,15,16,18,17,33,32,35,34,31,40,39,38,37,36,30,29,28,27,26,19,25,24,23,22,21,20] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 49 0 [2,1,49,48,47,5,4,3,10,9,8,7,6,18,44,33,22,11,46,45,43,13,12,16,15,14,42,41,17,20,19,40,39,38,23,21,37,25,24,26,36,27,28,30,29,35,34,32,31] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified50 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 51) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 50 8 [0,1,2,3,4,50,49,48,47,5,6,7,9,10,11,12,46,45,44,43,13,14,15,16,17,18,42,41,19,20,21,22,40,39,38,23,24,25,26,37,27,28,29,30,36,35,31,32,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 51 40 [0,2,1,6,5,4,3,51,50,49,48,47,9,8,7,14,13,12,11,10,35,34,18,17,20,19,16,15,46,45,44,43,42,41,21,22,24,23,39,38,37,36,33,32,31,30,29,28,27,26,25] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified52 (m : ℕ) (hlo : 52 ≤ m) (hhi : m ≤ 52) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 52 0 [2,1,4,3,49,7,8,6,5,52,51,50,48,47,11,10,9,16,15,14,13,12,46,45,44,43,19,18,17,22,21,20,42,41,23,24,26,25,30,40,39,27,35,28,29,38,37,31,32,36,34,33] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified53 (m : ℕ) (hlo : 53 ≤ m) (hhi : m ≤ 56) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 53 49 [0,53,1,4,3,2,6,5,10,9,8,7,51,50,52,48,47,13,12,11,18,17,16,15,14,46,45,44,43,21,20,19,24,23,22,42,41,25,26,28,27,40,39,29,38,31,30,32,37,33,34,36,35] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 54 50 [0,2,1,54,53,3,6,5,4,8,7,12,11,10,9,52,51,49,48,47,15,14,13,20,19,18,17,16,28,27,46,45,44,43,23,22,21,26,25,24,42,41,30,29,40,39,31,38,37,36,35,34,33,32] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 55 50 [37,0,2,1,4,3,8,7,6,5,10,9,55,54,53,14,13,12,11,52,51,49,48,47,17,16,15,22,21,20,19,18,46,45,44,43,25,24,23,28,27,26,30,29,42,41,32,31,40,39,33,34,38,36,35] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 56 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,56,55,54,53,13,14,15,16,52,51,50,49,48,47,18,19,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,20,30,29,28,27,26,25,24,23,22,21] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified57 (m : ℕ) (hlo : 57 ≤ m) (hhi : m ≤ 60) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 57 20 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,57,56,55,54,53,52,51,50,49,48,47,19,21,46,22,23,24,25,26,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,27,30,29,28] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 58 57 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,58,56,55,54,53,52,51,50,49,48,47,21,22,23,46,24,25,26,27,28,29,30,45,44,43,31,42,41,40,39,38,37,36,35,32,34,33] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 59 0 [59,1,6,5,4,3,2,10,9,8,7,12,11,16,15,14,13,18,17,51,34,22,21,20,19,56,49,58,57,55,54,53,52,50,48,47,25,24,23,46,27,26,30,29,28,32,31,42,35,36,33,45,44,43,41,37,38,40,39] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 60 5 [0,60,59,3,2,1,8,7,6,4,12,11,10,9,14,13,18,17,16,15,20,19,24,23,22,21,55,44,33,58,57,56,54,53,51,50,49,52,48,47,27,26,25,46,29,28,32,31,30,34,45,43,35,36,42,37,38,41,40,39] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified61 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 64) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 61 3 [41,0,61,1,2,60,59,5,4,10,9,8,7,6,14,13,12,11,16,15,20,19,18,17,22,21,26,25,24,23,58,57,56,55,54,53,52,51,50,49,48,47,29,28,27,46,31,30,34,33,32,36,35,45,44,43,37,38,42,40,39] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 62 31 [0,62,32,1,61,3,2,4,43,42,41,60,59,7,6,5,12,11,10,9,8,16,15,14,13,18,17,22,21,20,19,24,23,50,25,28,27,26,58,57,56,55,54,53,52,51,49,48,47,30,29,46,33,45,44,40,35,39,38,37,36,34] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 63 4 [0,2,1,6,5,3,63,62,61,60,59,9,8,7,14,13,12,11,10,18,17,16,15,20,19,24,23,22,21,26,25,30,29,28,27,58,57,56,55,54,53,50,49,52,51,48,47,33,32,31,34,46,35,45,37,36,38,44,39,40,43,42,41] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 64 61 [43,0,1,2,4,3,8,7,6,5,64,63,62,60,59,11,10,9,16,15,14,13,12,20,19,18,17,22,21,26,25,24,23,28,27,32,31,30,29,33,36,35,34,40,39,38,37,58,42,41,46,45,44,47,48,49,50,57,54,56,55,53,52,51] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified65 (m : ℕ) (hlo : 65 ≤ m) (hhi : m ≤ 68) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 65 45 [0,3,2,1,4,44,43,6,5,10,9,8,7,65,64,63,62,61,60,59,13,12,11,18,17,16,15,14,22,21,20,19,24,23,28,27,26,25,30,29,34,33,32,31,35,38,37,36,42,41,40,39,58,53,52,48,47,46,49,50,51,56,55,57,54] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 66 5 [2,1,0,4,6,3,12,11,57,38,19,8,7,65,64,66,63,62,61,10,9,60,59,15,14,13,20,18,17,16,24,23,22,21,26,25,30,29,28,27,32,31,58,56,55,54,53,49,35,36,34,33,52,51,50,42,37,48,47,39,40,41,46,45,44,43] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 67 0 [67,1,4,3,2,10,5,7,6,8,14,13,12,11,66,65,64,63,62,61,9,60,59,17,16,15,22,21,20,19,18,26,25,24,23,28,27,54,32,31,30,29,34,33,58,57,56,55,53,50,35,38,37,36,39,40,45,52,51,49,48,42,41,47,46,44,43] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 68 66 [0,68,67,3,2,1,6,5,4,9,8,10,7,12,11,16,15,14,13,65,64,63,62,61,60,59,19,18,17,24,23,22,21,20,28,27,26,25,30,29,34,33,32,31,36,35,52,51,56,55,54,58,57,53,50,37,49,39,38,40,41,42,48,47,43,44,46,45] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certified69 (m : ℕ) (hlo : 69 ≤ m) (hhi : m ≤ 70) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  interval_cases m
  · exact pivotCert 69 3 [0,2,1,69,68,67,5,4,8,7,6,11,10,9,12,14,13,18,17,16,15,66,65,64,63,62,61,60,59,21,20,19,47,46,24,23,26,25,22,30,29,28,27,32,31,36,35,34,33,38,37,58,57,55,54,56,53,52,51,50,39,49,48,45,40,44,43,42,41] (by decide +kernel) (by decide +kernel)
  · exact pivotCert 70 64 [47,0,2,1,4,3,10,9,8,7,6,5,13,12,14,11,70,69,68,67,16,15,20,19,18,17,65,66,63,62,61,60,59,23,22,21,28,27,26,25,24,32,31,30,29,34,33,57,54,58,56,55,53,35,38,37,36,40,39,52,51,50,41,49,48,46,45,42,44,43] (by decide +kernel) (by decide +kernel)

lemma smallPivot (m : ℕ) (hm : m < 71) :
    ∃ t : Fin (m+1), ∀ f : Fin (m+1) → ℤ, (∀ i, |f i| ≤ 1) → f t = 0 →
      (∑ i, f i * ((2*m+1).choose i : ℤ)) = 0 → f = 0 := by
  by_cases h0 : m ≤ 3
  · exact certified0 m (by omega) h0
  by_cases h4 : m ≤ 7
  · exact certified4 m (by omega) h4
  by_cases h8 : m ≤ 11
  · exact certified8 m (by omega) h8
  by_cases h12 : m ≤ 15
  · exact certified12 m (by omega) h12
  by_cases h16 : m ≤ 17
  · exact certified16 m (by omega) h16
  by_cases h18 : m ≤ 21
  · exact certified18 m (by omega) h18
  by_cases h22 : m ≤ 25
  · exact certified22 m (by omega) h22
  by_cases h26 : m ≤ 29
  · exact certified26 m (by omega) h26
  by_cases h30 : m ≤ 33
  · exact certified30 m (by omega) h30
  by_cases h34 : m ≤ 37
  · exact certified34 m (by omega) h34
  by_cases h38 : m ≤ 41
  · exact certified38 m (by omega) h38
  by_cases h42 : m ≤ 45
  · exact certified42 m (by omega) h42
  by_cases h46 : m ≤ 49
  · exact certified46 m (by omega) h46
  by_cases h50 : m ≤ 51
  · exact certified50 m (by omega) h50
  by_cases h52 : m ≤ 52
  · exact certified52 m (by omega) h52
  by_cases h53 : m ≤ 56
  · exact certified53 m (by omega) h53
  by_cases h57 : m ≤ 60
  · exact certified57 m (by omega) h57
  by_cases h61 : m ≤ 64
  · exact certified61 m (by omega) h61
  by_cases h65 : m ≤ 68
  · exact certified65 m (by omega) h65
  exact certified69 m (by omega) (by omega)

/-- Any nonempty balanced signed relation supported on `f` contains an
indecomposable (minimal-support) nonempty balanced signed relation `u`
with support contained in that of `f`. -/
lemma minimalRelation {ι : Type} [Fintype ι] (W : (ι → ℤ) →+ ℤ)
    (f : ι → ℤ) (hf0 : W f = 0) (hfne : f ≠ 0) :
    ∃ u : ι → ℤ,
      (∀ i, (u i).natAbs ≤ (f i).natAbs) ∧
      W u = 0 ∧ u ≠ 0 ∧
      ∀ s : Set ι, W (s.indicator u) = 0 →
        (∀ i ∈ s, u i = 0) ∨ (∀ i ∉ s, u i = 0) := by
  classical
  let P (k : ℕ) := ∃ u : ι → ℤ,
    (∀ i, (u i).natAbs ≤ (f i).natAbs) ∧ W u = 0 ∧ u ≠ 0 ∧
    (∑ i, (u i).natAbs) = k
  have hex : ∃ k, P k := ⟨_, f, fun _ => le_rfl, hf0, hfne, rfl⟩
  obtain ⟨u, hub, hu0, hune, hsize⟩ := Nat.find_spec hex
  refine ⟨u, hub, hu0, hune, ?_⟩
  intro s hs0
  by_contra! hboth
  obtain ⟨⟨i, hi, hui⟩, ⟨j, hj, huj⟩⟩ := hboth
  let a := s.indicator u
  have ha_le : ∀ l, (a l).natAbs ≤ (u l).natAbs := by
    intro l
    by_cases hl : l ∈ s <;> simp [a, hl]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have := congrFun ha0 i
    simp [a, hi] at this
    exact hui this
  have hlt : (∑ l, (a l).natAbs) < Nat.find hex := by
    rw [← hsize]
    apply Finset.sum_lt_sum (fun l _ => ha_le l)
    refine ⟨j, mem_univ j, ?_⟩
    simp [a, hj, huj]
  exact Nat.find_min hex hlt ⟨a, fun l => (ha_le l).trans (hub l), hs0, ha_ne, rfl⟩

/-- Binomial coefficients in row `2*m+1` are strictly increasing on `0, ..., m`. -/
lemma choose_strictMono_half (m : ℕ) {i j : ℕ} (hij : i < j) (hjm : j ≤ m) :
    (2*m+1).choose i < (2*m+1).choose j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : (2*m+1).choose k < (2*m+1).choose (k+1) := by
      have hpos : 0 < (2*m+1).choose k := Nat.choose_pos (by omega)
      have hmul := Nat.choose_succ_right_eq (2*m+1) k
      have hlt : k + 1 < (2*m+1) - k := by omega
      nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt' | rfl
    · exact (ih hlt' (by omega)).trans hstep
    · exact hstep

/-- Telescoping successive binomial ratios clears all denominators between
columns `p` and `q`. Every later term then has the factor `(n-p)` times column `p`. -/
lemma intervalFactor (n p q k : ℕ) (hp : p < k) (hk : k ≤ q) :
    (n-p)*n.choose p ∣ n.choose k * q.descFactorial (q-p) := by
  have he : n.choose k * k.descFactorial (k-p) = n.choose p * (n-p).descFactorial (k-p) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hp.le]
    linear_combination (k-p).factorial * Nat.choose_mul (n:=n) hp.le
  have hpiece : k.descFactorial (k-p) * q.descFactorial (q-k) = q.descFactorial (q-p) := by
    have h := Nat.descFactorial_mul_descFactorial (n:=q) (k:=q-k) (m:=q-p) (by omega)
    rw [show q-(q-k) = k by omega, show q-p-(q-k) = k-p by omega] at h
    exact h
  rw [← hpiece, ← mul_assoc, he]
  have hd : n-p ∣ (n-p).descFactorial (k-p) := by
    have h := Nat.descFactorial_mul_descFactorial (n:=n-p) (k:=1) (m:=k-p) (by omega)
    rw [Nat.descFactorial_one] at h
    exact ⟨_, by rw [mul_comm]; exact h.symm⟩
  exact dvd_mul_of_dvd_left (by rw [mul_comm (n-p)]; exact Nat.mul_dvd_mul_left _ hd) _

lemma endpoint {ι : Type} [Fintype ι] (n p q : ℕ) (k : ι → ℕ) (x : ι → ℤ) (i : ι)
    (hpn : p ≤ n) (hi : k i = p) (hx : (x i).natAbs = 1)
    (hrest : ∀ j, j ≠ i → x j ≠ 0 → p < k j ∧ k j ≤ q)
    (hsum : (∑ j, x j * (n.choose (k j) : ℤ)) = 0) :
    n-p ∣ q.descFactorial (q-p) := by
  classical
  let d := (n-p)*n.choose p
  let P := q.descFactorial (q-p)
  have hs : (∑ j, x j * (n.choose (k j) : ℤ) * (P:ℤ)) = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  rw [← Finset.add_sum_erase _ _ (mem_univ i)] at hs
  have hd : (d:ℤ) ∣ ∑ j ∈ univ.erase i, x j * (n.choose (k j):ℤ) * (P:ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    by_cases hz : x j = 0
    · simp [hz]
    obtain ⟨hlo,hhi⟩ := hrest j (mem_erase.mp hj).1 hz
    have hf : d ∣ n.choose (k j)*P := intervalFactor n p q (k j) hlo hhi
    rw [mul_assoc, ← Nat.cast_mul]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hf) _
  have ht : (d:ℤ) ∣ x i * (n.choose (k i):ℤ) * (P:ℤ) := by
    rw [eq_neg_of_add_eq_zero_left hs]
    exact dvd_neg.mpr hd
  have hu := Int.natAbs_dvd_natAbs.mpr ht
  rw [Int.natAbs_mul, Int.natAbs_mul, hx, one_mul, hi, Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast, mul_comm (n.choose p)] at hu
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.choose_pos hpn) hu

lemma prefixBound (n q : ℕ) (hq : 3*q ≤ n+1) :
    (∑ i ∈ range q, n.choose i) < n.choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := ih (by omega)
    have hg : 2*n.choose q ≤ n.choose (q+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
      rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- No signed relation can fit in the initial, superincreasing third of the row. -/
lemma topLarge (m : ℕ) (x : Fin (m+1) → ℤ) (q : Fin (m+1))
    (hx : ∀ i, (x i).natAbs ≤ 1) (hq : x q ≠ 0)
    (ht : ∀ i, x i ≠ 0 → i ≤ q)
    (hsum : (∑ i, x i * ((2*m+1).choose i : ℤ)) = 0) :
    2*m+2 < 3*q.val := by
  by_contra! h
  let n := 2*m+1
  let F (i : ℕ) : ℤ := if h : i < m+1 then x ⟨i,h⟩ * (n.choose i:ℤ) else 0
  have hv : (∑ i ∈ range (m+1), F i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [F, n, dif_pos (Fin.isLt _), Fin.eta] using hsum
  have hz : (∑ i ∈ range (q.val+1), F i) = 0 := by
    rw [Finset.sum_subset (range_mono (show q.val+1 ≤ m+1 by omega)) (by
      intro i hi hi'
      have hm := mem_range.mp hi
      have hl : q.val < i := by have := mt mem_range.mpr hi'; omega
      have h0 : x ⟨i,hm⟩ = 0 := by
        by_contra hne
        have he : i ≤ q.val := ht _ hne
        omega
      simp [F,h0]), hv]
  rw [sum_range_succ] at hz
  have hmag : |∑ i ∈ range q.val, F i| ≤ ∑ i ∈ range q.val, (n.choose i:ℤ) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i hi
    have hm : i < m+1 := by have := mem_range.mp hi; omega
    rw [show F i = _ from dif_pos hm, abs_mul, Nat.abs_cast]
    have hh := hx ⟨i,hm⟩
    exact mul_le_of_le_one_left (by positivity) (by rw [abs_le]; omega)
  have hq' : |x q| = 1 := by
    have := hx q
    rcases (show x q = -1 ∨ x q = 1 by omega) with he|he <;> simp [he]
  have hqF : F q.val = x q * (n.choose q.val:ℤ) := dif_pos q.isLt
  rw [eq_neg_of_add_eq_zero_left hz, abs_neg, hqF, abs_mul, hq', one_mul, Nat.abs_cast] at hmag
  have hg := prefixBound n q.val (by unfold n; omega)
  have hg' : (∑ i ∈ range q.val, (n.choose i:ℤ)) < (n.choose q.val:ℤ) := by exact_mod_cast hg
  exact (not_le_of_gt hg') hmag

lemma endpointRules (m : ℕ) (x : Fin (m+1) → ℤ) (p q : Fin (m+1))
    (hx : ∀ i, (x i).natAbs ≤ 1) (hp : x p ≠ 0) (hq : x q ≠ 0)
    (ht : ∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q)
    (hsum : (∑ i, x i * ((2*m+1).choose i : ℤ)) = 0) :
    let n := 2*m+1
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
      (q.val ∣ (n-p.val).descFactorial (q.val-p.val)) := by
  let n := 2*m+1
  have hp' : (x p).natAbs = 1 := by have := hx p; omega
  have hq' : (x q).natAbs = 1 := by have := hx q; omega
  refine ⟨topLarge m x q hx hq (fun i hi => (ht i hi).2) hsum,?_,?_⟩
  · refine endpoint n p.val q.val Fin.val x p (by unfold n; omega) rfl hp' ?_ hsum
    intro j hj hn
    have := ht j hn
    omega
  · have he : (∑ i, x i * (n.choose (n-i.val):ℤ)) = 0 := by
      apply Eq.trans _ hsum
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.choose_symm (by unfold n; omega : i.val ≤ n)]
    have hd := endpoint n (n-q.val) (n-p.val) (fun i => n-i.val) x q
      (by omega) rfl hq' (by
        intro j hj hn
        have := ht j hn
        unfold n
        omega) he
    rw [show n-(n-q.val) = q.val by unfold n; omega,
        show n-p.val-(n-q.val) = q.val-p.val by unfold n; omega] at hd
    exact hd

/-- Every nonempty balanced signed relation on `0..m` has at least three nonzero
terms and span width at least 2, has both signs `+1` and `-1`, and has even
unsigned binomial weight sum. -/
lemma structuralRules (m : ℕ) (x : Fin (m+1) → ℤ) (p q : Fin (m+1))
    (hx : ∀ i, (x i).natAbs ≤ 1) (hp : x p ≠ 0) (hq : x q ≠ 0)
    (ht : ∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q)
    (hsum : (∑ i, x i * ((2*m+1).choose i : ℤ)) = 0) :
    let n := 2*m+1
    p.val + 2 ≤ q.val ∧
    3 ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card ∧
    (∃ i, x i = 1) ∧ (∃ j, x j = -1) ∧
    Even (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), n.choose i.val) := by
  classical
  let n := 2*m+1
  let S := Finset.univ.filter (fun i : Fin (m+1) => x i ≠ 0)
  have hsumS : ∑ i ∈ S, x i * (n.choose i.val : ℤ) = 0 := by
    rw [← hsum]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have h0 : x i = 0 := by simpa [S] using hi
    simp [h0]
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_univ p, hp⟩
  have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ q, hq⟩
  have hpq : p ≠ q := by
    intro heq
    have hsub : S = {p} := by
      ext i
      simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hi
        have := ht i hi
        omega
      · rintro rfl; exact hp
    rw [hsub, sum_singleton] at hsumS
    have hpos : (n.choose p.val : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show p.val ≤ n by omega)).ne'
    exact (mul_ne_zero hp hpos) hsumS
  have hpltq : p < q := lt_of_le_of_ne (ht q hq).1 hpq
  have hex3 : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
    by_contra hno
    push Not at hno
    have hsub : S = {p, q} := by
      ext i
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hi
        by_cases hip : i = p
        · exact Or.inl hip
        · exact Or.inr (hno i hi hip)
      · rintro (rfl | rfl)
        · exact hpS
        · exact hqS
    rw [hsub, sum_pair hpq] at hsumS
    have hxp : (x p).natAbs = 1 := by have := hx p; omega
    have hxq : (x q).natAbs = 1 := by have := hx q; omega
    have heqabs : (x p * (n.choose p.val : ℤ)).natAbs = (x q * (n.choose q.val : ℤ)).natAbs := by
      have h1 : x p * (n.choose p.val : ℤ) = -(x q * (n.choose q.val : ℤ)) := eq_neg_of_add_eq_zero_left hsumS
      rw [h1, Int.natAbs_neg]
    rw [Int.natAbs_mul, Int.natAbs_mul, hxp, hxq, one_mul, one_mul,
        Int.natAbs_natCast, Int.natAbs_natCast] at heqabs
    have hlt := choose_strictMono_half m hpltq (Nat.lt_succ_iff.mp q.isLt)
    exact hlt.ne heqabs
  obtain ⟨r, hrS, hrp, hrq⟩ := hex3
  have hrne : x r ≠ 0 := (mem_filter.mp hrS).2
  have hbounds := ht r hrne
  have hspan : p.val + 2 ≤ q.val := by omega
  have hcard : 3 ≤ S.card := by
    have hsub : ({p, q, r} : Finset (Fin (m+1))) ⊆ S := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    have h3 : ({p, q, r} : Finset (Fin (m+1))).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hrq.symm]
      · simp [hpq, hrp.symm]
    exact h3 ▸ card_le_card hsub
  have hpos_ex : ∃ i, x i = 1 := by
    by_contra hno
    push Not at hno
    have hle : ∀ i ∈ S, x i * (n.choose i.val : ℤ) < 0 := by
      intro i hi
      have hne : x i ≠ 0 := (mem_filter.mp hi).2
      have h1 : x i = -1 := by have := hx i; have := hno i; omega
      rw [h1, neg_one_mul]
      have hc : (0 : ℤ) < (n.choose i.val : ℤ) := by
        exact_mod_cast Nat.choose_pos (show i.val ≤ n by omega)
      omega
    have hneg : ∑ i ∈ S, x i * (n.choose i.val : ℤ) < 0 :=
      Finset.sum_neg hle ⟨p, hpS⟩
    omega
  have hneg_ex : ∃ j, x j = -1 := by
    by_contra hno
    push Not at hno
    have hge : ∀ i ∈ S, 0 < x i * (n.choose i.val : ℤ) := by
      intro i hi
      have hne : x i ≠ 0 := (mem_filter.mp hi).2
      have h1 : x i = 1 := by have := hx i; have := hno i; omega
      rw [h1, one_mul]
      exact_mod_cast Nat.choose_pos (show i.val ≤ n by omega)
    have hpos : 0 < ∑ i ∈ S, x i * (n.choose i.val : ℤ) :=
      Finset.sum_pos hge ⟨p, hpS⟩
    omega
  have heven : Even (∑ i ∈ S, n.choose i.val) := by
    have hdvd : (2 : ℤ) ∣ ∑ i ∈ S, ((n.choose i.val : ℤ) - x i * (n.choose i.val : ℤ)) := by
      apply Finset.dvd_sum
      intro i hi
      have hne : x i ≠ 0 := (mem_filter.mp hi).2
      have hxi : x i = 1 ∨ x i = -1 := by have := hx i; omega
      rcases hxi with h1 | h1
      · rw [h1, one_mul, sub_self]; exact dvd_zero 2
      · rw [h1, neg_one_mul, sub_neg_eq_add, ← two_mul]; exact dvd_mul_right 2 _
    rw [Finset.sum_sub_distrib, hsumS, sub_zero] at hdvd
    have hcast : (∑ i ∈ S, (n.choose i.val : ℤ)) = ((∑ i ∈ S, n.choose i.val : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast] at hdvd
    exact even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp hdvd)
  exact ⟨hspan, hcard, hpos_ex, hneg_ex, heven⟩

/-- Separated disjoint indecomposable balanced signed relations (`p < q < a < b`)
do not occur on odd rows `2*m+1` with `m ≥ 71`. -/
def H1 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    p.val + 2 ≤ q.val ∧
    3 ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card ∧
    (∃ i, x i = 1) ∧ (∃ j, x j = -1) ∧
    Even (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), n.choose i.val) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → (∀ i, u i = 0 ∨ v i = 0) → q < a → False

/-- Nested disjoint indecomposable balanced signed relations (`p < a < b < q`)
do not occur on odd rows `2*m+1` with `m ≥ 71`. -/
def H2 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    p.val + 2 ≤ q.val ∧
    3 ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card ∧
    (∃ i, x i = 1) ∧ (∃ j, x j = -1) ∧
    Even (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), n.choose i.val) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → (∀ i, u i = 0 ∨ v i = 0) → p < a → b < q → False

/-- Crossing disjoint indecomposable balanced signed relations (`p < a < q < b`)
do not occur on odd rows `2*m+1` with `m ≥ 71`. -/
def H3 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    p.val + 2 ≤ q.val ∧
    3 ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card ∧
    (∃ i, x i = 1) ∧ (∃ j, x j = -1) ∧
    Even (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), n.choose i.val) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → (∀ i, u i = 0 ∨ v i = 0) → p < a → a < q → q < b → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397501_R1_H1_R1.H1 := by
  classical
  intro hsep hnest hcross m W f g hf hg hdisj hWf hWg
  by_cases hm : m < 71
  · obtain ⟨t, ht⟩ := smallPivot m hm
    rcases hdisj t with hft | hgt
    · exact Or.inl (ht f hf hft hWf)
    · exact Or.inr (ht g hg hgt hWg)
  · have hm71 : 71 ≤ m := by omega
    by_contra! hne
    obtain ⟨hfne, hgne⟩ := hne
    let n := 2*m+1
    let Wh : (Fin (m+1) → ℤ) →+ ℤ := {
      toFun := fun x => ∑ i, x i * (n.choose i : ℤ)
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib] }
    let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
      (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
      x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
      (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
        (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
      p.val + 2 ≤ q.val ∧
      3 ≤ (Finset.univ.filter (fun i => x i ≠ 0)).card ∧
      (∃ i, x i = 1) ∧ (∃ j, x j = -1) ∧
      Even (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), n.choose i.val) ∧
      n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
      (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
    have extract (x : Fin (m+1) → ℤ) (hxb : ∀ i, |x i| ≤ 1) (hx0 : W x = 0) (hxne : x ≠ 0) :
        ∃ u p q, (∀ i, (u i).natAbs ≤ (x i).natAbs) ∧ R u p q := by
      obtain ⟨u, hule, hu0, hune, huind⟩ := minimalRelation Wh x hx0 hxne
      have hub : ∀ i, (u i).natAbs ≤ 1 := by
        intro i
        have := abs_le.mp (hxb i)
        have := hule i
        omega
      let D := Finset.univ.filter (fun i : Fin (m+1) => u i ≠ 0)
      have hDne : D.Nonempty := by
        by_contra h0
        apply hune
        funext i
        by_contra hui
        exact h0 ⟨i, mem_filter.mpr ⟨mem_univ i, hui⟩⟩
      let p := D.min' hDne
      let q := D.max' hDne
      have hp : u p ≠ 0 := (mem_filter.mp (D.min'_mem hDne)).2
      have hq : u q ≠ 0 := (mem_filter.mp (D.max'_mem hDne)).2
      have hspan (i) (hi : u i ≠ 0) : p ≤ i ∧ i ≤ q := by
        have hd : i ∈ D := mem_filter.mpr ⟨mem_univ i, hi⟩
        exact ⟨D.min'_le i hd, D.le_max' i hd⟩
      obtain ⟨hsw, hcard, hpos, hneg, hev⟩ := structuralRules m u p q hub hp hq hspan hu0
      obtain ⟨htop, hdiv1, hdiv2⟩ := endpointRules m u p q hub hp hq hspan hu0
      exact ⟨u, p, q, hule, hub, hu0, hp, hq, hspan, huind, hsw, hcard, hpos, hneg, hev,
        htop, hdiv1, hdiv2⟩
    obtain ⟨u, p, q, huf, huR⟩ := extract f hf hWf hfne
    obtain ⟨v, a, b, hvg, hvR⟩ := extract g hg hWg hgne
    have huv : ∀ i, u i = 0 ∨ v i = 0 := by
      intro i
      have h1 := huf i
      have h2 := hvg i
      rcases hdisj i with hf0 | hg0
      · left; rw [hf0, Int.natAbs_zero] at h1; omega
      · right; rw [hg0, Int.natAbs_zero] at h2; omega
    have classify (u₁ v₁ : Fin (m+1) → ℤ) (p₁ q₁ a₁ b₁ : Fin (m+1))
        (h₁ : R u₁ p₁ q₁) (h₂ : R v₁ a₁ b₁) (hd : ∀ i, u₁ i = 0 ∨ v₁ i = 0)
        (hpa : p₁ < a₁) : False := by
      have hqa : q₁ ≠ a₁ := by
        rintro rfl
        rcases hd q₁ with h0 | h0
        · exact h₁.2.2.2.1 h0
        · exact h₂.2.2.1 h0
      have hqb : q₁ ≠ b₁ := by
        rintro rfl
        rcases hd q₁ with h0 | h0
        · exact h₁.2.2.2.1 h0
        · exact h₂.2.2.2.1 h0
      rcases lt_or_gt_of_ne hqa with hlt | hgt
      · exact hsep m hm71 u₁ v₁ p₁ q₁ a₁ b₁ h₁ h₂ hd hlt
      · rcases lt_or_gt_of_ne hqb with hqb_lt | hqb_gt
        · exact hcross m hm71 u₁ v₁ p₁ q₁ a₁ b₁ h₁ h₂ hd hpa hgt hqb_lt
        · exact hnest m hm71 u₁ v₁ p₁ q₁ a₁ b₁ h₁ h₂ hd hpa hqb_gt
    have hpa_ne : p ≠ a := by
      rintro rfl
      rcases huv p with h0 | h0
      · exact huR.2.2.1 h0
      · exact hvR.2.2.1 h0
    rcases lt_or_gt_of_ne hpa_ne with hpa | hap
    · exact classify u v p q a b huR hvR huv hpa
    · exact classify v u a b p q hvR huR (fun i => (huv i).symm) hap

end OMA.R_oeis_a397501_R1_H1_R1_H1_R1
