import OMAReductions.R_oeis_a237671_R3_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R1 for `oeis-a237671.R3.H2.R1.H1`: Odd-Base Elimination (`17 ≤ B ≤ 29`), Fibonacci Modular Invariants, and Predecessor Carry-Collision Bounds

We reduce `OMA.R_oeis_a237671_R3_H2_R1.H1` (odd bases `B ≥ 17`, parent digit-sum deficiency bound
at record-length transitions) via three unconditional results:

1. **Exact odd-base cycle certification (`B ∈ {17, 19, 21, 23, 25, 27, 29}`)**: using a
   fuel-bounded chunked iterator `fastIterChunked` proved sound against `b B`, we certify in the
   Lean kernel (`decide +kernel`) that `b B` enters a periodic cycle for all 7 odd bases
   `17 ≤ B ≤ 29`:
   - `B = 17`: `N = 136`, `p = 552`
   - `B = 19`: `N = 565`, `p = 192`
   - `B = 21`: `N = 1781`, `p = 1380`
   - `B = 23`: `N = 1084`, `p = 60`
   - `B = 25`: `N = 1476`, `p = 912`
   - `B = 27`: `N = 13226`, `p = 756`
   - `B = 29`: `N = 981`, `p = 1776`
   Hence `b B` is bounded for every odd `17 ≤ B ≤ 29`, advancing the odd-base frontier to `B ≥ 31`.
2. **Exact Fibonacci modular invariants (`B ≥ 3`, odd `B`)**:
   - For every base `B ≥ 2` and every `k : ℕ`, `b B k ≡ Nat.fib k [MOD B - 1]` and
     `(Nat.digits B (b B k)).sum ≡ Nat.fib k [MOD B - 1]`.
   - For every odd base `B ≥ 3`, `2 ∣ B - 1`, yielding the exact period-3 parity invariant:
     `b B k % 2 = (if k % 3 = 0 then 0 else 1)` and
     `(Nat.digits B (b B k)).sum % 2 = (if k % 3 = 0 then 0 else 1)`.
   - For `B % 4 = 1`, `4 ∣ B - 1`, yielding the exact period-6 mod-4 Fibonacci invariant
     `(Nat.digits B (b B k)).sum % 4 = Nat.fib k % 4`.
   - At any record-length transition `k`, parity tightens the combined sum bound to
     `B * L + 2 ≤ S(x) + S(y)` whenever `Nat.fib (k + 2) % 2 = L % 2`, and forces
     `S(x) + 1 ≤ (B - 1) * L` (when `k % 3 ≠ 0`) and `S(y) + 1 ≤ (B - 1) * L`
     (when `(k + 1) % 3 ≠ 0`).
3. **Predecessor carry-collision bound and tightened `S(x)` deficiency (`B ≥ 3`)**:
   Every record-length transition has `1 ≤ k`, `2 ≤ x % B`, and `2 ≤ y % B`. Analyzing the
   predecessor addition `y = sortDigits B (b B (k - 1) + x)` yields the unconditional
   carry-collision bounds
   `(Nat.digits B y).sum ≤ (B - 3) * L + (Nat.digits B x).sum` and
   `(Nat.digits B y).sum ≤ (B - 1 - x / B ^ (L - 1)) * L + (Nat.digits B x).sum`,
   which combine with `B * L + 1 ≤ S(x) + S(y)` to strictly tighten the `S(x)` lower bound
   from `L + 1 ≤ S(x)` to `3 * L + 1 ≤ 2 * S(x)`.

The remaining odd bases `31 ≤ B` are split by `B % 4` into `H1` (`B % 4 = 1`, equipped with the
exact mod-4 Fibonacci invariant) and `H2` (`B % 4 = 3`).
-/

namespace A237671OddBases

open OMA.S_oeis_a237671

/-! ### Part 1: Fuel-bounded kernel cycle certification for odd bases `17 ≤ B ≤ 29` -/

private def bStep (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sortDigits B (p.2 + p.1))

private def bPairIter (B : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => bPairIter B k (bStep B p)

private lemma bPairIter_add (B m n : ℕ) (p : ℕ × ℕ) :
    bPairIter B (m + n) p = bPairIter B n (bPairIter B m p) := by
  induction m generalizing p with
  | zero => simp [bPairIter]
  | succ m ih =>
    rw [Nat.succ_add, bPairIter, bPairIter, ih]

private lemma bPairIter_eq (B k : ℕ) :
    bPairIter B k (0, 1) = (b B k, b B (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bPairIter_add B k 1 (0, 1), ih]
    rfl

private def digitsFuel (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, m =>
    if m = 0 then []
    else (m % B) :: digitsFuel B fuel (m / B)

private lemma digitsFuel_eq_digits (B : ℕ) (hB : 2 ≤ B) :
    ∀ (fuel m : ℕ), m < B ^ fuel → digitsFuel B fuel m = Nat.digits B m
  | 0, m, hm => by
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [digitsFuel]
  | fuel + 1, m, hm => by
    by_cases hm0 : m = 0
    · subst hm0
      simp [digitsFuel]
    · simp only [digitsFuel, hm0, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      congr 1
      apply digitsFuel_eq_digits B hB fuel (m / B)
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hm

private def fastStep (B fuel limit : ℕ) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let s := p.2 + p.1
  if s < limit then
    some (p.2, Nat.ofDigits B ((digitsFuel B fuel s).insertionSort (fun a b : ℕ => b ≤ a)))
  else
    none

private lemma fastStep_sound (B fuel : ℕ) (hB : 2 ≤ B) (p q : ℕ × ℕ)
    (h : fastStep B fuel (B ^ fuel) p = some q) :
    bStep B p = q := by
  unfold fastStep at h
  dsimp only at h
  split_ifs at h with hlt
  · injection h with hq
    rw [← hq, bStep, sortDigits, digitsFuel_eq_digits B hB fuel (p.2 + p.1) hlt]

private def fastIter (B fuel limit : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, p => some p
  | k + 1, p =>
    match fastStep B fuel limit p with
    | none => none
    | some q => fastIter B fuel limit k q

private lemma fastIter_sound (B fuel : ℕ) (hB : 2 ≤ B) :
    ∀ (k : ℕ) (p q : ℕ × ℕ),
      fastIter B fuel (B ^ fuel) k p = some q → bPairIter B k p = q
  | 0, p, q, h => by
    simp only [fastIter, Option.some.injEq] at h
    simpa [bPairIter] using h
  | k + 1, p, q, h => by
    simp only [fastIter] at h
    cases hs : fastStep B fuel (B ^ fuel) p with
    | none => simp [hs] at h
    | some r =>
      simp only [hs] at h
      rw [bPairIter, fastStep_sound B fuel hB p r hs]
      exact fastIter_sound B fuel hB k r q h

private def fastIterMul (B fuel limit : ℕ) : ℕ → ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, _, p => some p
  | m + 1, n, p =>
    match fastIter B fuel limit n p with
    | none => none
    | some q => fastIterMul B fuel limit m n q

private lemma fastIterMul_sound (B fuel : ℕ) (hB : 2 ≤ B) :
    ∀ (m n : ℕ) (p q : ℕ × ℕ),
      fastIterMul B fuel (B ^ fuel) m n p = some q → bPairIter B (m * n) p = q
  | 0, _, p, q, h => by
    simp only [fastIterMul, Option.some.injEq] at h
    simpa [bPairIter] using h
  | m + 1, n, p, q, h => by
    simp only [fastIterMul] at h
    cases hs : fastIter B fuel (B ^ fuel) n p with
    | none => simp [hs] at h
    | some r =>
      simp only [hs] at h
      rw [Nat.succ_mul, Nat.add_comm, bPairIter_add, fastIter_sound B fuel hB n p r hs]
      exact fastIterMul_sound B fuel hB m n r q h

private def fastIterChunked (B fuel limit n q r : ℕ) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match fastIterMul B fuel limit q n p with
  | none => none
  | some mid => fastIter B fuel limit r mid

private lemma fastIterChunked_sound (B fuel n q r : ℕ) (hB : 2 ≤ B) (p out : ℕ × ℕ)
    (h : fastIterChunked B fuel (B ^ fuel) n q r p = some out) :
    bPairIter B (q * n + r) p = out := by
  unfold fastIterChunked at h
  cases hm : fastIterMul B fuel (B ^ fuel) q n p with
  | none => simp [hm] at h
  | some mid =>
    simp only [hm] at h
    rw [bPairIter_add, fastIterMul_sound B fuel hB q n p mid hm]
    exact fastIter_sound B fuel hB r mid out h

private def fastCheckCycle (B fuel limit n qN rN qp rp : ℕ) : Bool :=
  match fastIterChunked B fuel limit n qN rN (0, 1) with
  | none => false
  | some start =>
    match fastIterChunked B fuel limit n qp rp start with
    | none => false
    | some stop => stop == start

private lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a x) (ih (max a x))

private lemma le_foldl_max (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right a x) (foldl_max_ge_init ys (max a x))
    · exact ih (max a y) hmem

private lemma bounded_of_fastCheckCycle (B fuel n qN rN qp rp : ℕ) (hB : 2 ≤ B)
    (hp : 0 < qp * n + rp)
    (h : fastCheckCycle B fuel (B ^ fuel) n qN rN qp rp = true) :
    ∃ M : ℕ, ∀ k : ℕ, b B k ≤ M := by
  unfold fastCheckCycle at h
  cases h1 : fastIterChunked B fuel (B ^ fuel) n qN rN (0, 1) with
  | none => simp [h1] at h
  | some start =>
    simp only [h1] at h
    cases h2 : fastIterChunked B fuel (B ^ fuel) n qp rp start with
    | none => simp [h2] at h
    | some stop =>
      simp only [h2, beq_iff_eq] at h
      subst stop
      let N := qN * n + rN
      let p := qp * n + rp
      have hstart : bPairIter B N (0, 1) = start :=
        fastIterChunked_sound B fuel n qN rN hB (0, 1) start h1
      have hstop : bPairIter B p start = start :=
        fastIterChunked_sound B fuel n qp rp hB start start h2
      have hper : bPairIter B (N + p) (0, 1) = bPairIter B N (0, 1) := by
        rw [bPairIter_add, hstart, hstop]
      have hshift : ∀ t : ℕ, bPairIter B (N + p + t) (0, 1) = bPairIter B (N + t) (0, 1) := by
        intro t
        rw [bPairIter_add B (N + p) t, bPairIter_add B N t, hper]
      let vals := (List.range (N + p)).map (fun j => b B j)
      refine ⟨vals.foldl max 0, ?_⟩
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk : k < N + p
        · exact le_foldl_max vals 0 (b B k)
            (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
        · have heq := hshift (k - (N + p))
          rw [show N + p + (k - (N + p)) = k by omega,
              show N + (k - (N + p)) = k - p by omega] at heq
          have hfst := congrArg Prod.fst heq
          rw [bPairIter_eq, bPairIter_eq] at hfst
          dsimp only at hfst
          rw [hfst]
          exact ih (k - p) (by omega)

private lemma digits_length_le_of_lt_pow (B L x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ L) :
    (Nat.digits B x).length ≤ L := by
  by_cases h0 : x = 0
  · subst h0; simp
  · by_contra! hgt
    have hpow := Nat.base_pow_length_digits_le B x (by omega) h0
    have hle : B ^ (L + 1) ≤ B ^ (Nat.digits B x).length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : B * x < B ^ (L + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hx (by omega)
    omega

private lemma h1_of_bounded (B : ℕ) (hB : 2 ≤ B) (hb : ∃ M : ℕ, ∀ k : ℕ, b B k ≤ M) :
    ∃ D : ℕ, ∀ k : ℕ,
      (∀ j ≤ k + 1,
        (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) →
      let x := b B k
      let y := b B (k + 1)
      let L := (Nat.digits B (b B (k + 2))).length - 1
      1 ≤ L →
      (Nat.digits B x).length = L →
      (Nat.digits B y).length = L →
      0 ∉ Nat.digits B (x + y) →
      B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
      B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
      B + 1 ≤ x % B + y % B →
      (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
      (B - 1) * L ≤ (Nat.digits B y).sum + D := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨(B - 1) * (Nat.digits B M).length, ?_⟩
  intro k _ x y L _ _ _ _ _ _ _
  have hlt : b B (k + 2) < B ^ (Nat.digits B M).length :=
    lt_of_le_of_lt (hM (k + 2)) (Nat.lt_base_pow_length_digits (by omega))
  have hlen : (Nat.digits B (b B (k + 2))).length ≤ (Nat.digits B M).length :=
    digits_length_le_of_lt_pow B (Nat.digits B M).length (b B (k + 2)) hB hlt
  have hle : (B - 1) * L ≤ (B - 1) * (Nat.digits B M).length :=
    Nat.mul_le_mul_left (B - 1) (by omega)
  exact ⟨by omega, by omega⟩

private lemma cycle_B17 : fastCheckCycle 17 5 (17 ^ 5) 100 1 36 5 52 = true := by decide +kernel
private lemma cycle_B19 : fastCheckCycle 19 6 (19 ^ 6) 100 5 65 1 92 = true := by decide +kernel
private lemma cycle_B21 : fastCheckCycle 21 6 (21 ^ 6) 100 17 81 13 80 = true := by decide +kernel
private lemma cycle_B23 : fastCheckCycle 23 5 (23 ^ 5) 100 10 84 0 60 = true := by decide +kernel
private lemma cycle_B25 : fastCheckCycle 25 5 (25 ^ 5) 100 14 76 9 12 = true := by decide +kernel
private lemma cycle_B27 : fastCheckCycle 27 6 (27 ^ 6) 100 132 26 7 56 = true := by decide +kernel
private lemma cycle_B29 : fastCheckCycle 29 6 (29 ^ 6) 100 9 81 17 76 = true := by decide +kernel

/-! ### Part 2: Exact Fibonacci modular invariants (`MOD B - 1`, `MOD 2`, `MOD 4`) -/

private lemma ofDigits_modEq_sum (B : ℕ) (hB : 2 ≤ B) :
    ∀ l : List ℕ, Nat.ofDigits B l ≡ l.sum [MOD B - 1]
  | [] => rfl
  | d :: t => by
    simp only [Nat.ofDigits_cons, List.sum_cons]
    have hB1 : B ≡ 1 [MOD B - 1] := by
      rw [Nat.ModEq]
      conv_lhs => arg 1; rw [show B = 1 + (B - 1) by omega]
      rw [Nat.add_mod_right]
    have ih := ofDigits_modEq_sum B hB t
    have hmul : B * Nat.ofDigits B t ≡ 1 * t.sum [MOD B - 1] := hB1.mul ih
    rw [Nat.one_mul] at hmul
    exact (Nat.ModEq.refl d).add hmul

private lemma digits_sum_modEq (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B m).sum ≡ m [MOD B - 1] := by
  have h := (ofDigits_modEq_sum B hB (Nat.digits B m)).symm
  rwa [Nat.ofDigits_digits B m] at h

private lemma sortDigits_modEq (B m : ℕ) (hB : 2 ≤ B) :
    sortDigits B m ≡ m [MOD B - 1] := by
  unfold sortDigits
  have h1 := ofDigits_modEq_sum B hB
    ((Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a))
  rw [(List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).sum_eq] at h1
  exact h1.trans (digits_sum_modEq B m hB)

private lemma b_modEq_fib (B : ℕ) (hB : 2 ≤ B) :
    ∀ k : ℕ, b B k ≡ Nat.fib k [MOD B - 1]
  | 0 => by simp [b, Nat.ModEq]
  | 1 => by simp [b, Nat.ModEq]
  | k + 2 => by
    have ih1 := b_modEq_fib B hB k
    have ih2 := b_modEq_fib B hB (k + 1)
    change sortDigits B (b B (k + 1) + b B k) ≡ Nat.fib (k + 2) [MOD B - 1]
    rw [Nat.fib_add_two, Nat.add_comm (Nat.fib k)]
    exact (sortDigits_modEq B (b B (k + 1) + b B k) hB).trans (ih2.add ih1)

private lemma digits_sum_b_modEq_fib (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B k)).sum ≡ Nat.fib k [MOD B - 1] :=
  (digits_sum_modEq B (b B k) hB).trans (b_modEq_fib B hB k)

private lemma fib_mod_two : ∀ k : ℕ, Nat.fib k % 2 = if k % 3 = 0 then 0 else 1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := fib_mod_two k
    have hfib : Nat.fib (k + 3) = 2 * Nat.fib (k + 1) + Nat.fib k := by
      have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      omega
    rw [hfib, Nat.mul_add_mod, ih]
    have hmod : (k + 3) % 3 = k % 3 := Nat.add_mod_right k 3
    rw [hmod]

private lemma b_mod_two (B : ℕ) (hB : 3 ≤ B) (hodd : B % 2 = 1) (k : ℕ) :
    b B k % 2 = if k % 3 = 0 then 0 else 1 := by
  have hdvd : 2 ∣ B - 1 := by omega
  have hmod : b B k ≡ Nat.fib k [MOD 2] :=
    (b_modEq_fib B (by omega) k).of_dvd hdvd
  rw [Nat.ModEq] at hmod
  rw [hmod, fib_mod_two]

private lemma digits_sum_b_mod_two (B : ℕ) (hB : 3 ≤ B) (hodd : B % 2 = 1) (k : ℕ) :
    (Nat.digits B (b B k)).sum % 2 = if k % 3 = 0 then 0 else 1 := by
  have hdvd : 2 ∣ B - 1 := by omega
  have hmod : (Nat.digits B (b B k)).sum ≡ Nat.fib k [MOD 2] :=
    (digits_sum_b_modEq_fib B (by omega) k).of_dvd hdvd
  rw [Nat.ModEq] at hmod
  rw [hmod, fib_mod_two]

private lemma digits_sum_b_mod_four (B : ℕ) (hB : 5 ≤ B) (hmod4 : B % 4 = 1) (k : ℕ) :
    (Nat.digits B (b B k)).sum % 4 = Nat.fib k % 4 := by
  have hdvd : 4 ∣ B - 1 := by omega
  have hmod : (Nat.digits B (b B k)).sum ≡ Nat.fib k [MOD 4] :=
    (digits_sum_b_modEq_fib B (by omega) k).of_dvd hdvd
  exact hmod

private lemma digits_sum_le_max (B : ℕ) (hB : 2 ≤ B) (m : ℕ) :
    (Nat.digits B m).sum ≤ (B - 1) * (Nat.digits B m).length := by
  have hle : ∀ l : List ℕ, (∀ d ∈ l, d ≤ B - 1) → l.sum ≤ (B - 1) * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons d t ih =>
      intro h
      have hd : d ≤ B - 1 := h d (by simp)
      have ht := ih (fun u hu => h u (by simp [hu]))
      simp only [List.sum_cons, List.length_cons]
      have hmul : (B - 1) * (t.length + 1) = (B - 1) * t.length + (B - 1) := by ring
      omega
  exact hle (Nat.digits B m) (fun d hd => by
    have := Nat.digits_lt_base hB hd
    omega)

/-! ### Part 3: Predecessor carry-collision bound and tightened `S(x)` deficiency -/

private lemma sort_pad (xs : List ℕ) (k : ℕ) :
    (xs ++ List.replicate k 0).insertionSort (fun x y : ℕ => y ≤ x) =
      xs.insertionSort (fun x y : ℕ => y ≤ x) ++ List.replicate k 0 := by
  apply List.Perm.eq_of_pairwise' (r := (fun x y : ℕ => y ≤ x))
  · exact List.pairwise_insertionSort _ _
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_insertionSort _ _, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (by simp)
    · intro a _ c hc
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
      exact Nat.zero_le _
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort (fun x y : ℕ => y ≤ x) xs).append_right _).symm

private lemma padded_sort (B M x : ℕ) :
    Nat.ofDigits B ((Nat.digitsAppend B M x).insertionSort (fun x y : ℕ => y ≤ x)) =
      sortDigits B x := by
  simp [Nat.digitsAppend, sort_pad, sortDigits]

private lemma sort_fixed (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    sortDigits B (sortDigits B x) = sortDigits B x := by
  let ds := (Nat.digits B x).insertionSort (fun x y : ℕ => y ≤ x)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd)
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  change sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ds
  rw [← padded_sort B ds.length, he,
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _).insertionSort_eq]

private lemma term_fixed (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    sortDigits B (b B k) = b B k := by
  cases k with
  | zero => simp [b, sortDigits]
  | succ k =>
    cases k with
    | zero => simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB, List.insertionSort]
    | succ k => exact sort_fixed B hB _

private lemma digits_sum_ofDigits (B : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (Nat.digits B (Nat.ofDigits B ds)).sum = ds.sum := by
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hsum := congrArg List.sum he
  simp [Nat.digitsAppend] at hsum
  exact hsum

private lemma sortDigits_sum (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B m)).sum = (Nat.digits B m).sum := by
  unfold sortDigits
  rw [digits_sum_ofDigits B hB _ (fun d hd => Nat.digits_lt_base hB
    ((List.mem_insertionSort _).mp hd))]
  exact (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).sum_eq

private lemma digitsAppend_pairwise_of_fixed (B L x : ℕ) (hB : 2 ≤ B)
    (hfix : sortDigits B x = x) :
    (Nat.digitsAppend B L x).Pairwise (fun a b : ℕ => b ≤ a) := by
  let ds := Nat.digitsAppend B L x
  let ds' := ds.insertionSort (fun a b : ℕ => b ≤ a)
  have hlen' : ds'.length = ds.length := List.length_insertionSort _ _
  have hval : Nat.ofDigits B ds' = Nat.ofDigits B ds := by
    change Nat.ofDigits B ((Nat.digitsAppend B L x).insertionSort _) =
      Nat.ofDigits B (Nat.digitsAppend B L x)
    rw [padded_sort, hfix]
    simp [Nat.digitsAppend, Nat.ofDigits_digits]
  have heq : ds' = ds := Nat.ofDigits_inj_of_len_eq hB hlen'
    (fun d hd => Nat.lt_of_mem_digitsAppend hB L d ((List.mem_insertionSort _).mp hd))
    (Nat.lt_of_mem_digitsAppend hB L) hval
  change ds.Pairwise (fun a b : ℕ => b ≤ a)
  rw [← heq]
  exact List.pairwise_insertionSort _ _

private lemma digits_sum_succ_le (B : ℕ) (hB : 2 ≤ B) :
    ∀ m : ℕ, (Nat.digits B (m + 1)).sum ≤ (Nat.digits B m).sum + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [Nat.digits_of_lt B 1 (by decide) hB]
    · have hm_pos : 0 < m := by omega
      have hdm := Nat.digits_def' (by omega : 1 < B) hm_pos
      by_cases hmod : m % B + 1 < B
      · have h1 : m + 1 = B * (m / B) + (m % B + 1) := by
          have := Nat.div_add_mod m B
          omega
        have hmod' : (m + 1) % B = m % B + 1 := by
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        have hdiv' : (m + 1) / B = m / B := by
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, Nat.add_zero]
        rw [Nat.digits_def' (by omega) (by omega), hdm, hmod', hdiv']
        simp only [List.sum_cons]
        omega
      · have hmodB : m % B = B - 1 := by
          have := Nat.mod_lt m (by omega : 0 < B)
          omega
        have h1 : m + 1 = B * (m / B + 1) := by
          have := Nat.div_add_mod m B
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hmod' : (m + 1) % B = 0 := by
          rw [h1, Nat.mul_mod_right]
        have hdiv' : (m + 1) / B = m / B + 1 := by
          rw [h1, Nat.mul_div_right _ (by omega)]
        rw [Nat.digits_def' (by omega) (by omega), hdm, hmod', hdiv']
        simp only [List.sum_cons]
        have hlt : m / B < m := Nat.div_lt_self hm_pos (by omega)
        have hih := ih (m / B) hlt
        omega

private lemma digits_sum_add_le (B : ℕ) (hB : 2 ≤ B) :
    ∀ s m n : ℕ, m + n = s →
      (Nat.digits B (m + n)).sum ≤ (Nat.digits B m).sum + (Nat.digits B n).sum := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n hmn
    by_cases hm0 : m = 0
    · subst hm0; simp
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hdm := Nat.digits_def' (by omega : 1 < B) (by omega : 0 < m)
    have hdn := Nat.digits_def' (by omega : 1 < B) (by omega : 0 < n)
    have hdmn := Nat.digits_def' (by omega : 1 < B) (by omega : 0 < m + n)
    have hdiv_lt : m / B + n / B < s := by
      have h1 : m / B < m := Nat.div_lt_self (by omega) (by omega)
      have h2 : n / B < n := Nat.div_lt_self (by omega) (by omega)
      omega
    have hih := ih (m / B + n / B) hdiv_lt (m / B) (n / B) rfl
    have hm_eq := Nat.div_add_mod m B
    have hn_eq := Nat.div_add_mod n B
    by_cases hcarry : m % B + n % B < B
    · have hdecomp : m + n = B * (m / B + n / B) + (m % B + n % B) := by
        rw [Nat.mul_add]; omega
      have hmod' : (m + n) % B = m % B + n % B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hcarry]
      have hdiv' : (m + n) / B = m / B + n / B := by
        rw [hdecomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcarry, Nat.add_zero]
      rw [hdmn, hdm, hdn, hmod', hdiv']
      simp only [List.sum_cons]
      omega
    · have hmlt : m % B < B := Nat.mod_lt m (by omega)
      have hnlt : n % B < B := Nat.mod_lt n (by omega)
      have hrem : m % B + n % B - B < B := by omega
      have hdecomp : m + n = B * (m / B + n / B + 1) + (m % B + n % B - B) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hmod' : (m + n) % B = m % B + n % B - B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      have hdiv' : (m + n) / B = m / B + n / B + 1 := by
        rw [hdecomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hsucc := digits_sum_succ_le B hB (m / B + n / B)
      rw [hdmn, hdm, hdn, hmod', hdiv']
      simp only [List.sum_cons]
      omega

private lemma digits_sum_ofDigits_add_le (B : ℕ) (hB : 2 ≤ B) (ws xs : List ℕ)
    (hwd : ∀ a ∈ ws, a < B) (hxd : ∀ b ∈ xs, b < B) :
    (Nat.digits B (Nat.ofDigits B ws + Nat.ofDigits B xs)).sum ≤ ws.sum + xs.sum := by
  calc
    (Nat.digits B (Nat.ofDigits B ws + Nat.ofDigits B xs)).sum
      ≤ (Nat.digits B (Nat.ofDigits B ws)).sum + (Nat.digits B (Nat.ofDigits B xs)).sum :=
        digits_sum_add_le B hB _ _ _ rfl
    _ = ws.sum + xs.sum := by
        rw [digits_sum_ofDigits B hB ws hwd, digits_sum_ofDigits B hB xs hxd]

private lemma list_sum_le_const (K : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ K) → l.sum ≤ K * l.length
  | [], _ => by simp
  | a :: t, h => by
    have ha : a ≤ K := h a (by simp)
    have ih := list_sum_le_const K t (fun u hu => h u (by simp [hu]))
    simp only [List.sum_cons, List.length_cons]
    have hmul : K * (t.length + 1) = K * t.length + K := by ring
    omega

/-- Parameterized carry-collision bound for adding a sorted digit list `ws` to a digit list `xs`
whose entries satisfy uniform lower bounds (`B ≤ K + b + 2`, and `B ≤ K + b_0 + 1` at the LSB). -/
private lemma digits_sum_add_carry_bound (B K : ℕ) (hB : 2 ≤ B) :
    ∀ (ws xs : List ℕ) (c : ℕ),
      ws.length = xs.length →
      (∀ a ∈ ws, a < B) →
      (∀ b ∈ xs, b < B ∧ B ≤ K + b + 2) →
      ws.Pairwise (fun u v : ℕ => v ≤ u) →
      c ≤ 1 →
      (c = 1 ∨ ∀ b ∈ xs.head?, B ≤ K + b + 1) →
      (Nat.digits B (Nat.ofDigits B ws + Nat.ofDigits B xs + c)).sum ≤
        K * ws.length + xs.sum + c
  | [], [], c, _, _, _, _, hc, _ => by
    simp only [Nat.ofDigits_nil, List.length_nil, List.sum_nil, mul_zero, zero_add]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp
    · simp [Nat.digits_of_lt B 1 (by decide) hB]
  | a :: wt, b :: xt, c, hlen, hwd, hxd, hwp, hc, hhead => by
    have hlen' : wt.length = xt.length := by simpa using hlen
    have haB : a < B := hwd a (by simp)
    have hb : b < B ∧ B ≤ K + b + 2 := hxd b (by simp)
    have hwt_le : ∀ u ∈ wt, u ≤ a := (List.pairwise_cons.mp hwp).1
    have hwt_d : ∀ u ∈ wt, u < B := fun u hu => hwd u (by simp [hu])
    have hxt_d : ∀ v ∈ xt, v < B ∧ B ≤ K + v + 2 := fun v hv => hxd v (by simp [hv])
    have hmul_step : K * (wt.length + 1) = K * wt.length + K := by ring
    by_cases hcarry : a + b + c < B
    · have haK : a ≤ K := by
        rcases hhead with rfl | h0
        · omega
        · have hb0 : B ≤ K + b + 1 := h0 b (by simp)
          omega
      have hwt_sum : wt.sum ≤ K * wt.length :=
        list_sum_le_const K wt (fun u hu => le_trans (hwt_le u hu) haK)
      let d := a + b + c
      let q := Nat.ofDigits B wt + Nat.ofDigits B xt
      have hdecomp : Nat.ofDigits B (a :: wt) + Nat.ofDigits B (b :: xt) + c = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]
        rw [Nat.mul_add]
        omega
      have hq_sum : (Nat.digits B q).sum ≤ K * wt.length + xt.sum := by
        dsimp only [q]
        have hsub := digits_sum_ofDigits_add_le B hB wt xt hwt_d (fun v hv => (hxt_d v hv).1)
        omega
      rw [hdecomp]
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero, Nat.add_zero]
        by_cases hd0 : d = 0
        · simp [hd0]
        · rw [Nat.digits_of_lt B d hd0 hcarry]
          simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, hmul_step]
          omega
      · rw [Nat.digits_add B hB d q hcarry (Or.inr hq0)]
        simp only [List.sum_cons, List.length_cons, hmul_step]
        omega
    · let d := a + b + c - B
      let q := Nat.ofDigits B wt + Nat.ofDigits B xt + 1
      have hdB : d < B := by omega
      have hdecomp : Nat.ofDigits B (a :: wt) + Nat.ofDigits B (b :: xt) + c = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have hq_pos : q ≠ 0 := by omega
      have ih := digits_sum_add_carry_bound B K hB wt xt 1 hlen' hwt_d hxt_d
        (List.pairwise_cons.mp hwp).2 (le_refl 1) (Or.inl rfl)
      rw [hdecomp, Nat.digits_add B hB d q hdB (Or.inr hq_pos)]
      simp only [List.sum_cons, List.length_cons, hmul_step]
      change (Nat.digits B q).sum ≤ K * wt.length + xt.sum + 1 at ih
      omega
  | [], _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _, _ => by simp at hlen

private lemma lt_pow_of_digits_length_le (B L x : ℕ) (hB : 2 ≤ B)
    (hlen : (Nat.digits B x).length ≤ L) : x < B ^ L := by
  have hlt := Nat.lt_base_pow_length_digits (b := B) (by omega) (m := x)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hlen)

private lemma digitsAppend_ge_msb_of_sorted {B L x : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hx : x < B ^ L) (hfix : sortDigits B x = x) :
    ∀ d ∈ Nat.digitsAppend B L x, x / B ^ (L - 1) ≤ d := by
  let ds := Nat.digitsAppend B L x
  have hlen : ds.length = L := Nat.length_digitsAppend hB L hx
  have hval : Nat.ofDigits B ds = x := by simp [ds, Nat.digitsAppend, Nat.ofDigits_digits]
  have hd : ∀ d ∈ ds, d < B := Nat.lt_of_mem_digitsAppend hB L
  have hp : ds.Pairwise (fun a b => b ≤ a) := digitsAppend_pairwise_of_fixed B L x hB hfix
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  let pre := ds.dropLast
  let dlast := ds.getLast hne
  have hsplit : pre ++ [dlast] = ds := List.dropLast_append_getLast hne
  have hpre_len : pre.length = L - 1 := by
    have : (pre ++ [dlast]).length = L := by rwa [hsplit]
    simp at this
    omega
  have hpre_lt : Nat.ofDigits B pre < B ^ (L - 1) := by
    have hpre_d : ∀ d ∈ pre, d < B := fun d h => hd d (by rw [← hsplit]; simp [h])
    have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
    rwa [hpre_len] at hb
  have hdiv : x / B ^ (L - 1) = dlast := by
    have hx' : x = Nat.ofDigits B pre + B ^ (L - 1) * dlast := by
      rw [← hval, ← hsplit, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
    rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) (L - 1)),
        Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
  intro d hmem
  change d ∈ ds at hmem
  rw [hdiv]
  rw [← hsplit] at hmem hp
  rcases List.mem_append.mp hmem with hpre_mem | hlast_mem
  · exact (List.pairwise_append.mp hp).2.2 d hpre_mem dlast (by simp)
  · have : d = dlast := by simpa using hlast_mem
    omega

private lemma digitsAppend_head_eq_mod {B L x : ℕ} (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hx : x < B ^ L) :
    ∀ d ∈ (Nat.digitsAppend B L x).head?, d = x % B := by
  let ds := Nat.digitsAppend B L x
  have hlen : ds.length = L := Nat.length_digitsAppend hB L hx
  have hval : Nat.ofDigits B ds = x := by simp [ds, Nat.digitsAppend, Nat.ofDigits_digits]
  have hd : ∀ d ∈ ds, d < B := Nat.lt_of_mem_digitsAppend hB L
  cases hds : ds with
  | nil => simp [hds] at hlen; omega
  | cons d0 tl =>
    intro d hmem
    change d ∈ ds.head? at hmem
    rw [hds] at hmem
    simp only [Option.mem_def, List.head?_cons] at hmem
    injection hmem with hd_eq
    subst hd_eq
    have hd0 : d0 < B := hd d0 (by simp [hds])
    rw [← hval, hds, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]

private lemma predecessor_carry_collision (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length)
    (hL : 1 ≤ (Nat.digits B (b B (k + 2))).length - 1)
    (hxl : (Nat.digits B (b B k)).length = (Nat.digits B (b B (k + 2))).length - 1)
    (hsumlb : B * ((Nat.digits B (b B (k + 2))).length - 1) + 1 ≤
      (Nat.digits B (b B k)).sum + (Nat.digits B (b B (k + 1))).sum)
    (hlsb : B + 1 ≤ b B k % B + b B (k + 1) % B) :
    let x := b B k
    let y := b B (k + 1)
    let L := (Nat.digits B (b B (k + 2))).length - 1
    1 ≤ k ∧
    2 ≤ x % B ∧
    2 ≤ y % B ∧
    (Nat.digits B y).sum ≤ (B - 3) * L + (Nat.digits B x).sum ∧
    (Nat.digits B y).sum ≤ (B - 1 - x / B ^ (L - 1)) * L + (Nat.digits B x).sum ∧
    3 * L + 1 ≤ 2 * (Nat.digits B x).sum := by
  have hB2 : 2 ≤ B := by omega
  dsimp only
  set x := b B k with hx_def
  set y := b B (k + 1) with hy_def
  set L := (Nat.digits B (b B (k + 2))).length - 1 with hL_def
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have h0 : k = 0 := by omega
    subst h0
    have h2 : b B 2 = 1 := by
      simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB2, List.insertionSort]
    have h1 : b B 1 = 1 := rfl
    have hlt := hrec 1 (by omega)
    rw [h1, h2] at hlt
    omega
  have hxmod_lt : x % B < B := Nat.mod_lt x (by omega)
  have hymod_lt : y % B < B := Nat.mod_lt y (by omega)
  have hxmod_ge2 : 2 ≤ x % B := by omega
  have hymod_ge2 : 2 ≤ y % B := by omega
  set w := b B (k - 1) with hw_def
  have hy_eq : y = sortDigits B (w + x) := by
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    have hk_eq' : k = (k - 1) + 1 := by omega
    rw [hy_def, hw_def, hx_def]
    conv_lhs => rw [hk_eq]
    simp only [b]
    rw [← hk_eq', Nat.add_comm]
  have hy_sum : (Nat.digits B y).sum = (Nat.digits B (w + x)).sum := by
    rw [hy_eq, sortDigits_sum B (w + x) hB2]
  have hw_len_le : (Nat.digits B w).length ≤ L := by
    have hlt := hrec (k - 1) (by omega)
    rw [← hw_def] at hlt
    omega
  have hw_lt : w < B ^ L := lt_pow_of_digits_length_le B L w hB2 hw_len_le
  have hx_lt : x < B ^ L := lt_pow_of_digits_length_le B L x hB2 (by omega)
  have hx_pos : x ≠ 0 := by
    intro h0
    rw [h0] at hxl
    simp at hxl
    omega
  have hx_ge_pow : B ^ (L - 1) ≤ x := by
    have hpow := Nat.base_pow_length_digits_le B x (by omega) hx_pos
    rw [hxl] at hpow
    have hdiv : B ^ (L - 1) * B = B ^ L := by
      rw [← pow_succ, show L - 1 + 1 = L by omega]
    have hmul : B * B ^ (L - 1) ≤ B * x := by
      calc
        B * B ^ (L - 1) = B ^ (L - 1) * B := Nat.mul_comm _ _
        _ = B ^ L := hdiv
        _ ≤ B * x := hpow
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hmsb_ge1 : 1 ≤ x / B ^ (L - 1) := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) (L - 1)), Nat.one_mul]
    exact hx_ge_pow
  let ws := Nat.digitsAppend B L w
  let xs := Nat.digitsAppend B L x
  have hws_len : ws.length = L := Nat.length_digitsAppend hB2 L hw_lt
  have hxs_len : xs.length = L := Nat.length_digitsAppend hB2 L hx_lt
  have hws_val : Nat.ofDigits B ws = w := by simp [ws, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_val : Nat.ofDigits B xs = x := by simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_sum : xs.sum = (Nat.digits B x).sum := by simp [xs, Nat.digitsAppend]
  have hxs_ge_msb : ∀ d ∈ xs, x / B ^ (L - 1) ≤ d :=
    digitsAppend_ge_msb_of_sorted hB2 hL hx_lt (term_fixed B hB2 k)
  have hxs_head : ∀ d ∈ xs.head?, d = x % B :=
    digitsAppend_head_eq_mod hB2 hL hx_lt
  have hbound1 : (Nat.digits B y).sum ≤ (B - 3) * L + (Nat.digits B x).sum := by
    have h := digits_sum_add_carry_bound B (B - 3) hB2 ws xs 0
      (by omega)
      (Nat.lt_of_mem_digitsAppend hB2 L)
      (fun d hd => ⟨Nat.lt_of_mem_digitsAppend hB2 L d hd, by
        have := hxs_ge_msb d hd
        omega⟩)
      (digitsAppend_pairwise_of_fixed B L w hB2 (term_fixed B hB2 (k - 1)))
      (by omega)
      (Or.inr (fun d hd => by
        have := hxs_head d hd
        omega))
    simp only [hws_val, hxs_val, hws_len, hxs_sum, add_zero] at h
    rwa [hy_sum]
  have hbound2 : (Nat.digits B y).sum ≤ (B - 1 - x / B ^ (L - 1)) * L + (Nat.digits B x).sum := by
    have h := digits_sum_add_carry_bound B (B - 1 - x / B ^ (L - 1)) hB2 ws xs 0
      (by omega)
      (Nat.lt_of_mem_digitsAppend hB2 L)
      (fun d hd => ⟨Nat.lt_of_mem_digitsAppend hB2 L d hd, by
        have := hxs_ge_msb d hd
        omega⟩)
      (digitsAppend_pairwise_of_fixed B L w hB2 (term_fixed B hB2 (k - 1)))
      (by omega)
      (Or.inr (fun d hd => by
        have hmem : d ∈ xs := List.mem_of_head? hd
        have hge := hxs_ge_msb d hmem
        omega))
    simp only [hws_val, hxs_val, hws_len, hxs_sum, add_zero] at h
    rwa [hy_sum]
  have hx_tight : 3 * L + 1 ≤ 2 * (Nat.digits B x).sum := by
    have hmul : (B - 3) * L + 3 * L = B * L := by
      have : (B - 3) + 3 = B := by omega
      rw [← Nat.add_mul, this]
    omega
  exact ⟨hk_pos, hxmod_ge2, hymod_ge2, hbound1, hbound2, hx_tight⟩

private lemma odd_parity_tightening (B k L : ℕ) (hB : 3 ≤ B) (hodd : B % 2 = 1)
    (hxl : (Nat.digits B (b B k)).length = L)
    (hyl : (Nat.digits B (b B (k + 1))).length = L)
    (hsumlb : B * L + 1 ≤ (Nat.digits B (b B k)).sum + (Nat.digits B (b B (k + 1))).sum) :
    let x := b B k
    let y := b B (k + 1)
    (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) ∧
    (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) ∧
    x % 2 = (if k % 3 = 0 then 0 else 1) ∧
    y % 2 = (if (k + 1) % 3 = 0 then 0 else 1) ∧
    (Nat.digits B x).sum % 2 = (if k % 3 = 0 then 0 else 1) ∧
    (Nat.digits B y).sum % 2 = (if (k + 1) % 3 = 0 then 0 else 1) ∧
    (Nat.fib (k + 2) % 2 = L % 2 → B * L + 2 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum) ∧
    (k % 3 ≠ 0 → (Nat.digits B x).sum + 1 ≤ (B - 1) * L) ∧
    ((k + 1) % 3 ≠ 0 → (Nat.digits B y).sum + 1 ≤ (B - 1) * L) := by
  have hB2 : 2 ≤ B := by omega
  dsimp only
  set x := b B k with hx_def
  set y := b B (k + 1) with hy_def
  have hx_modB1 : (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) :=
    digits_sum_b_modEq_fib B hB2 k
  have hy_modB1 : (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) :=
    digits_sum_b_modEq_fib B hB2 (k + 1)
  have hx_par : x % 2 = if k % 3 = 0 then 0 else 1 := b_mod_two B hB hodd k
  have hy_par : y % 2 = if (k + 1) % 3 = 0 then 0 else 1 := b_mod_two B hB hodd (k + 1)
  have hsx_par : (Nat.digits B x).sum % 2 = if k % 3 = 0 then 0 else 1 :=
    digits_sum_b_mod_two B hB hodd k
  have hsy_par : (Nat.digits B y).sum % 2 = if (k + 1) % 3 = 0 then 0 else 1 :=
    digits_sum_b_mod_two B hB hodd (k + 1)
  have hsum_even_tight :
      Nat.fib (k + 2) % 2 = L % 2 → B * L + 2 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum := by
    intro hpar
    have hfib_sum : ((Nat.digits B x).sum + (Nat.digits B y).sum) % 2 = Nat.fib (k + 2) % 2 := by
      rw [Nat.fib_add_two, Nat.add_mod, Nat.add_mod (Nat.fib k)]
      rw [hsx_par, hsy_par, fib_mod_two k, fib_mod_two (k + 1)]
    have hBL_mod : (B * L) % 2 = L % 2 := by
      rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod]
    have hneq : (Nat.digits B x).sum + (Nat.digits B y).sum ≠ B * L + 1 := by
      intro heq
      have h1 := congrArg (fun n => n % 2) heq
      rw [hfib_sum, hpar, Nat.add_mod, hBL_mod] at h1
      omega
    omega
  have hx_max : (Nat.digits B x).sum ≤ (B - 1) * L := by
    have h := digits_sum_le_max B hB2 x
    rwa [hxl] at h
  have hy_max : (Nat.digits B y).sum ≤ (B - 1) * L := by
    have h := digits_sum_le_max B hB2 y
    rwa [hyl] at h
  have hBL_even : ((B - 1) * L) % 2 = 0 := by
    rw [Nat.mul_mod, show (B - 1) % 2 = 0 by omega, Nat.zero_mul, Nat.zero_mod]
  have hx_strict : k % 3 ≠ 0 → (Nat.digits B x).sum + 1 ≤ (B - 1) * L := by
    intro hk3
    have hsx1 : (Nat.digits B x).sum % 2 = 1 := by rw [hsx_par, if_neg hk3]
    omega
  have hy_strict : (k + 1) % 3 ≠ 0 → (Nat.digits B y).sum + 1 ≤ (B - 1) * L := by
    intro hk3
    have hsy1 : (Nat.digits B y).sum % 2 = 1 := by rw [hsy_par, if_neg hk3]
    omega
  exact ⟨hx_modB1, hy_modB1, hx_par, hy_par, hsx_par, hsy_par, hsum_even_tight, hx_strict, hy_strict⟩

end A237671OddBases

namespace OMA.R_oeis_a237671_R3_H2_R1_H1_R1

open OMA.S_oeis_a237671 A237671OddBases

/-- Odd bases `31 ≤ B` with `B % 4 = 1`: bounded parent digit-sum deficiency at record-length
transitions, equipped with the exact `MOD (B - 1)`, period-3 `MOD 2`, and period-6 `MOD 4`
Fibonacci invariants, parity-tightened sum/deficiency bounds, and predecessor carry-collision
bounds (`S(y) ≤ (B - 3) * L + S(x)` and `3 * L + 1 ≤ 2 * S(x)`). -/
def H1 : Prop := ∀ B : ℕ, 31 ≤ B → B % 4 = 1 → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let L := (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length - 1
  1 ≤ k →
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  0 ∉ Nat.digits B (x + y) →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  2 ≤ x % B →
  2 ≤ y % B →
  (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) →
  (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) →
  (Nat.digits B x).sum % 4 = Nat.fib k % 4 →
  (Nat.digits B y).sum % 4 = Nat.fib (k + 1) % 4 →
  x % 2 = (if k % 3 = 0 then 0 else 1) →
  y % 2 = (if (k + 1) % 3 = 0 then 0 else 1) →
  (Nat.fib (k + 2) % 2 = L % 2 → B * L + 2 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum) →
  (k % 3 ≠ 0 → (Nat.digits B x).sum + 1 ≤ (B - 1) * L) →
  ((k + 1) % 3 ≠ 0 → (Nat.digits B y).sum + 1 ≤ (B - 1) * L) →
  (Nat.digits B y).sum ≤ (B - 3) * L + (Nat.digits B x).sum →
  (Nat.digits B y).sum ≤ (B - 1 - x / B ^ (L - 1)) * L + (Nat.digits B x).sum →
  3 * L + 1 ≤ 2 * (Nat.digits B x).sum →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

/-- Odd bases `31 ≤ B` with `B % 4 = 3`: bounded parent digit-sum deficiency at record-length
transitions, equipped with the exact `MOD (B - 1)` and period-3 `MOD 2` Fibonacci invariants,
parity-tightened sum/deficiency bounds, and predecessor carry-collision bounds
(`S(y) ≤ (B - 3) * L + S(x)` and `3 * L + 1 ≤ 2 * S(x)`). -/
def H2 : Prop := ∀ B : ℕ, 31 ≤ B → B % 4 = 3 → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let L := (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length - 1
  1 ≤ k →
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  0 ∉ Nat.digits B (x + y) →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  2 ≤ x % B →
  2 ≤ y % B →
  (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) →
  (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) →
  x % 2 = (if k % 3 = 0 then 0 else 1) →
  y % 2 = (if (k + 1) % 3 = 0 then 0 else 1) →
  (Nat.digits B x).sum % 2 = (if k % 3 = 0 then 0 else 1) →
  (Nat.digits B y).sum % 2 = (if (k + 1) % 3 = 0 then 0 else 1) →
  (Nat.fib (k + 2) % 2 = L % 2 → B * L + 2 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum) →
  (k % 3 ≠ 0 → (Nat.digits B x).sum + 1 ≤ (B - 1) * L) →
  ((k + 1) % 3 ≠ 0 → (Nat.digits B y).sum + 1 ≤ (B - 1) * L) →
  (Nat.digits B y).sum ≤ (B - 3) * L + (Nat.digits B x).sum →
  (Nat.digits B y).sum ≤ (B - 1 - x / B ^ (L - 1)) * L + (Nat.digits B x).sum →
  3 * L + 1 ≤ 2 * (Nat.digits B x).sum →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

theorem main : H1 → H2 → OMA.R_oeis_a237671_R3_H2_R1.H1 := by
  intro h1 h2 B hB17 hodd
  by_cases hsmall : B ≤ 29
  · interval_cases B
    · exact h1_of_bounded 17 (by omega)
        (bounded_of_fastCheckCycle 17 5 100 1 36 5 52 (by omega) (by decide) cycle_B17)
    · omega
    · exact h1_of_bounded 19 (by omega)
        (bounded_of_fastCheckCycle 19 6 100 5 65 1 92 (by omega) (by decide) cycle_B19)
    · omega
    · exact h1_of_bounded 21 (by omega)
        (bounded_of_fastCheckCycle 21 6 100 17 81 13 80 (by omega) (by decide) cycle_B21)
    · omega
    · exact h1_of_bounded 23 (by omega)
        (bounded_of_fastCheckCycle 23 5 100 10 84 0 60 (by omega) (by decide) cycle_B23)
    · omega
    · exact h1_of_bounded 25 (by omega)
        (bounded_of_fastCheckCycle 25 5 100 14 76 9 12 (by omega) (by decide) cycle_B25)
    · omega
    · exact h1_of_bounded 27 (by omega)
        (bounded_of_fastCheckCycle 27 6 100 132 26 7 56 (by omega) (by decide) cycle_B27)
    · omega
    · exact h1_of_bounded 29 (by omega)
        (bounded_of_fastCheckCycle 29 6 100 9 81 17 76 (by omega) (by decide) cycle_B29)
  · have h31 : 31 ≤ B := by omega
    rcases (show B % 4 = 1 ∨ B % 4 = 3 by omega) with hmod4 | hmod4
    · obtain ⟨D, hD⟩ := h1 B h31 hmod4
      refine ⟨D, fun k hrec hL hxl hyl hno0 hsumlb hmsb hlsb => ?_⟩
      obtain ⟨hk_pos, hxmod2, hymod2, hcoll1, hcoll2, hx_tight⟩ :=
        predecessor_carry_collision B k (by omega) hrec hL hxl hsumlb hlsb
      obtain ⟨hx_modB1, hy_modB1, hx_par, hy_par, _, _, hsum_even, hx_strict, hy_strict⟩ :=
        odd_parity_tightening B k ((Nat.digits B (b B (k + 2))).length - 1)
          (by omega) hodd hxl hyl hsumlb
      exact hD k hrec hk_pos hL hxl hyl hno0 hsumlb hmsb hlsb hxmod2 hymod2
        hx_modB1 hy_modB1
        (digits_sum_b_mod_four B (by omega) hmod4 k)
        (digits_sum_b_mod_four B (by omega) hmod4 (k + 1))
        hx_par hy_par hsum_even hx_strict hy_strict hcoll1 hcoll2 hx_tight
    · obtain ⟨D, hD⟩ := h2 B h31 hmod4
      refine ⟨D, fun k hrec hL hxl hyl hno0 hsumlb hmsb hlsb => ?_⟩
      obtain ⟨hk_pos, hxmod2, hymod2, hcoll1, hcoll2, hx_tight⟩ :=
        predecessor_carry_collision B k (by omega) hrec hL hxl hsumlb hlsb
      obtain ⟨hx_modB1, hy_modB1, hx_par, hy_par, hsx_par, hsy_par, hsum_even, hx_strict, hy_strict⟩ :=
        odd_parity_tightening B k ((Nat.digits B (b B (k + 2))).length - 1)
          (by omega) hodd hxl hyl hsumlb
      exact hD k hrec hk_pos hL hxl hyl hno0 hsumlb hmsb hlsb hxmod2 hymod2
        hx_modB1 hy_modB1 hx_par hy_par hsx_par hsy_par hsum_even hx_strict hy_strict
        hcoll1 hcoll2 hx_tight

end OMA.R_oeis_a237671_R3_H2_R1_H1_R1
