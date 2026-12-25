import OMAReductions.R_mo_233369_R2

/-!
# Reduction mo-233369.R2.H2.R1: time rescaling, canonical state space `ℕ`, persistence, and diagonal bounds

We reduce `OMA.R_mo_233369_R2.H2` unconditionally in five elementary steps:
1. **Time-rescaling invariance**: for any `c > 0`, `Q u i j := P (c * u) i j` is a transition
   function preserving the diagonal hypothesis, reducing `∀ t > 0` to fixed `t = 1`.
2. **Infinitude and canonical state space `ℕ`**: if `S` were finite, standardness
   `Tendsto (fun t => P t i i) (𝓝[>] 0) (𝓝 1)` would force `3 / 4 < P s i i` uniformly for
   small `s > 0`, contradicting the diagonal hypothesis. Thus `S` is countably infinite, so
   transporting along `S ≃ ℕ` reduces `S` to `ℕ`.
3. **Forward persistence**: by Chapman–Kolmogorov, `P 1 i = P 1 j` implies `P s i = P s j`
   for all `s ≥ 1`.
4. **Diagonal-sum obstruction**: if `i ≠ j` and `P s i = P s j`, then `P s i i + P s j j ≤ 1`.
5. **Strict diagonal positivity**: standardness + Chapman–Kolmogorov give `0 < P s i i` for
   all `s ≥ 0`.

Finally, we split the remaining target at `t = 1` into two exhaustive diagonal regimes:
- `H1`: both diagonals satisfy `P 1 i i ≤ 1 / 2` and `P 1 j j ≤ 1 / 2`;
- `H2`: at least one diagonal exceeds `1 / 2` (`1 / 2 < P 1 i i ∨ 1 / 2 < P 1 j j`).
-/

namespace OMA.R_mo_233369_R2_H2_R1

open OMA.S_mo_233369 Filter Topology

private lemma isTransitionFunction_rescale {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {c : ℝ} (hc : 0 < c) :
    IsTransitionFunction (fun t i j => P (c * t) i j) where
  nonneg t ht i j := hP.nonneg (c * t) (mul_nonneg hc.le ht) i j
  summable t ht i := hP.summable (c * t) (mul_nonneg hc.le ht) i
  stochastic t ht i := hP.stochastic (c * t) (mul_nonneg hc.le ht) i
  initial i j := by simpa [mul_zero] using hP.initial i j
  chapman_kolmogorov s t hs ht i j := by
    rw [mul_add]
    exact hP.chapman_kolmogorov (c * s) (c * t) (mul_nonneg hc.le hs) (mul_nonneg hc.le ht) i j
  standard i := by
    have hmul : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        simpa [mul_zero] using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hc ht
    exact (hP.standard i).comp hmul

private lemma isTransitionFunction_equiv {S T : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) (e : S ≃ T) :
    IsTransitionFunction (fun t i j => P t (e.symm i) (e.symm j)) where
  nonneg t ht i j := hP.nonneg t ht (e.symm i) (e.symm j)
  summable t ht i := (e.symm.summable_iff).mpr (hP.summable t ht (e.symm i))
  stochastic t ht i := by
    rw [e.symm.tsum_eq (fun k => P t (e.symm i) k)]
    exact hP.stochastic t ht (e.symm i)
  initial i j := by
    rw [hP.initial]
    by_cases h : i = j
    · subst h; simp
    · have h' : e.symm i ≠ e.symm j := fun heq => h (e.symm.injective heq)
      simp [h, h']
  chapman_kolmogorov s t hs ht i j := by
    rw [e.symm.tsum_eq (fun k => P s (e.symm i) k * P t k (e.symm j))]
    exact hP.chapman_kolmogorov s t hs ht (e.symm i) (e.symm j)
  standard i := hP.standard (e.symm i)

private lemma infinite_of_diag_hyp {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P)
    (hdiag : ∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ i : S, P s i i < a) :
    Infinite S := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Fintype S := Fintype.ofFinite S
  have h1 : ∀ i : S, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → (3 / 4 : ℝ) < P s i i := by
    intro i
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), (3 / 4 : ℝ) < P s i i :=
      (hP.standard i).eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hmem⟩ := hlt
    refine ⟨δ, hδ, fun s hs hlt_δ => hmem ?_ hs⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hlt_δ
  choose δ hδ_pos hδ_spec using h1
  obtain ⟨i₀, _⟩ := hdiag 1 (by norm_num) (3 / 4) (by norm_num)
  have hne : (Finset.univ : Finset S).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let δ₀ : ℝ := (Finset.univ : Finset S).inf' hne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr (fun i _ => hδ_pos i)
  obtain ⟨i, hi⟩ := hdiag (δ₀ / 2) (by linarith) (3 / 4) (by norm_num)
  have hle : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  have hgt : (3 / 4 : ℝ) < P (δ₀ / 2) i i := hδ_spec i (δ₀ / 2) (by linarith) (by linarith)
  linarith

private lemma rows_eq_mono {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    {i j : S} (heq : P t i = P t j) : P s i = P s j := by
  funext k
  have hs : s = t + (s - t) := by ring
  rw [hs, hP.chapman_kolmogorov t (s - t) ht (sub_nonneg.mpr hts),
    hP.chapman_kolmogorov t (s - t) ht (sub_nonneg.mpr hts), heq]

private lemma diag_sum_le_one_of_rows_eq {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {s : ℝ} (hs : 0 ≤ s) {i j : S} (hij : i ≠ j)
    (heq : P s i = P s j) : P s i i + P s j j ≤ 1 := by
  classical
  have hji : P s i j = P s j j := congrFun heq j
  have hsum : ∑ k ∈ ({i, j} : Finset S), P s i k ≤ ∑' k, P s i k :=
    (hP.summable s hs i).sum_le_tsum ({i, j} : Finset S) (fun k _ => hP.nonneg s hs i k)
  rw [Finset.sum_pair hij, hji, hP.stochastic s hs i] at hsum
  exact hsum

private lemma diag_mul_le {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : S) :
    P u i i * P v i i ≤ P (u + v) i i := by
  rw [hP.chapman_kolmogorov u v hu hv i i]
  have hle : ∀ k, P u i k * P v k i ≤ P u i k := by
    intro k
    have h1 : P v k i ≤ 1 := by
      rw [← hP.stochastic v hv k]
      exact (hP.summable v hv k).le_tsum i (fun m _ => hP.nonneg v hv k m)
    exact mul_le_of_le_one_right (hP.nonneg u hu i k) h1
  have hsum : Summable (fun k => P u i k * P v k i) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hP.nonneg u hu i k) (hP.nonneg v hv k i))
      hle (hP.summable u hu i)
  exact hsum.le_tsum i (fun k _ => mul_nonneg (hP.nonneg u hu i k) (hP.nonneg v hv k i))

private lemma diag_pos {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {s : ℝ} (hs : 0 ≤ s) (i : S) : 0 < P s i i := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [hP.initial, if_pos rfl]
    norm_num
  · have hlt : ∀ᶠ u in 𝓝[>] (0 : ℝ), (0 : ℝ) < P u i i :=
      (hP.standard i).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ, hmem⟩ := hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (s / δ)
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      have : 0 < s / δ := div_pos hs_pos hδ
      linarith
    have hu_pos : 0 < s / (n : ℝ) := div_pos hs_pos (Nat.cast_pos.mpr hn_pos)
    have hu_lt : s / (n : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    have hbase : 0 < P (s / (n : ℝ)) i i := by
      apply hmem _ hu_pos
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact hu_lt
    have hpow : ∀ m : ℕ, 0 < m → (P (s / (n : ℝ)) i i) ^ m ≤ P ((m : ℝ) * (s / (n : ℝ))) i i := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
          rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
          have hstep := diag_mul_le hP (mul_nonneg (Nat.cast_nonneg (m + 1)) hu_pos.le) hu_pos.le i
          exact le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) hbase.le) hstep
    have hfinal := hpow n hn_pos
    have hcancel : (n : ℝ) * (s / (n : ℝ)) = s := mul_div_cancel₀ s (Nat.cast_ne_zero.mpr hn_pos.ne')
    rw [hcancel] at hfinal
    exact lt_of_lt_of_le (pow_pos hbase n) hfinal

/-- Reduced target on `ℕ` at fixed time `t = 1` in the balanced-small diagonal regime
(`P 1 i i ≤ 1 / 2` and `P 1 j j ≤ 1 / 2`). -/
def H1 : Prop :=
  ∀ (P : ℝ → ℕ → ℕ → ℝ), IsTransitionFunction P →
    (∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : ℕ, P s r r < a) →
    ∀ i j : ℕ, i ≠ j →
      ¬ ((∀ s : ℝ, 1 ≤ s → P s i = P s j) ∧
         (∀ s : ℝ, 1 ≤ s → P s i i + P s j j ≤ 1) ∧
         (∀ s : ℝ, 0 ≤ s → 0 < P s i i ∧ 0 < P s j j) ∧
         (P 1 i i ≤ 1 / 2 ∧ P 1 j j ≤ 1 / 2))

/-- Reduced target on `ℕ` at fixed time `t = 1` in the asymmetric-large diagonal regime
(`1 / 2 < P 1 i i` or `1 / 2 < P 1 j j`). -/
def H2 : Prop :=
  ∀ (P : ℝ → ℕ → ℕ → ℝ), IsTransitionFunction P →
    (∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : ℕ, P s r r < a) →
    ∀ i j : ℕ, i ≠ j →
      ¬ ((∀ s : ℝ, 1 ≤ s → P s i = P s j) ∧
         (∀ s : ℝ, 1 ≤ s → P s i i + P s j j ≤ 1) ∧
         (∀ s : ℝ, 0 ≤ s → 0 < P s i i ∧ 0 < P s j j) ∧
         (1 / 2 < P 1 i i ∨ 1 / 2 < P 1 j j))

theorem main : H1 → H2 → OMA.R_mo_233369_R2.H2 := by
  intro h1 h2 S _ P hP hdiag t ht i j hij
  by_contra hno
  push Not at hno
  have heq : P t i = P t j := funext hno
  let P₁ : ℝ → S → S → ℝ := fun u a b => P (t * u) a b
  have hP₁ : IsTransitionFunction P₁ := isTransitionFunction_rescale hP ht
  have hdiag₁ : ∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : S, P₁ s r r < a :=
    fun s hs a ha => hdiag (t * s) (mul_pos ht hs) a ha
  have hinf : Infinite S := infinite_of_diag_hyp hP₁ hdiag₁
  have hcard : Cardinal.mk S = Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk S)
  let e : S ≃ ℕ := Nonempty.some (Cardinal.eq.mp hcard)
  let Q : ℝ → ℕ → ℕ → ℝ := fun u a b => P₁ u (e.symm a) (e.symm b)
  have hQ : IsTransitionFunction Q := isTransitionFunction_equiv hP₁ e
  have hdiagQ : ∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ r : ℕ, Q s r r < a := by
    intro s hs a ha
    obtain ⟨r, hr⟩ := hdiag₁ s hs a ha
    refine ⟨e r, ?_⟩
    simpa [Q] using hr
  have heqQ : Q 1 (e i) = Q 1 (e j) := by
    funext k
    simp only [Q, P₁, mul_one, Equiv.symm_apply_apply]
    exact congrFun heq (e.symm k)
  have hneQ : e i ≠ e j := fun h => hij (e.injective h)
  have hrows : ∀ s : ℝ, 1 ≤ s → Q s (e i) = Q s (e j) :=
    fun s hs => rows_eq_mono hQ (by norm_num) hs heqQ
  have hsum : ∀ s : ℝ, 1 ≤ s → Q s (e i) (e i) + Q s (e j) (e j) ≤ 1 :=
    fun s hs => diag_sum_le_one_of_rows_eq hQ (by linarith) hneQ (hrows s hs)
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < Q s (e i) (e i) ∧ 0 < Q s (e j) (e j) :=
    fun s hs => ⟨diag_pos hQ hs (e i), diag_pos hQ hs (e j)⟩
  by_cases hbal : Q 1 (e i) (e i) ≤ 1 / 2 ∧ Q 1 (e j) (e j) ≤ 1 / 2
  · exact h1 Q hQ hdiagQ (e i) (e j) hneQ ⟨hrows, hsum, hpos, hbal⟩
  · have hasym : 1 / 2 < Q 1 (e i) (e i) ∨ 1 / 2 < Q 1 (e j) (e j) := by
      rcases le_or_gt (Q 1 (e i) (e i)) (1 / 2) with hi | hi
      · rcases le_or_gt (Q 1 (e j) (e j)) (1 / 2) with hj | hj
        · exact False.elim (hbal ⟨hi, hj⟩)
        · exact Or.inr hj
      · exact Or.inl hi
    exact h2 Q hQ hdiagQ (e i) (e j) hneQ ⟨hrows, hsum, hpos, hasym⟩

end OMA.R_mo_233369_R2_H2_R1
