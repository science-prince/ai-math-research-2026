import OMAReductions.R_oeis_a249565_R1
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases

/-! Existence of the connective constant `μ > 0` for `oeis-a249565` via Fekete's subadditive lemma. -/

open OMA.S_oeis_a249565 Filter

private def rot (v : Vertex) : Vertex :=
  (-v.2.1, v.1, v.2.2 + 1)

private def rotInv (v : Vertex) : Vertex :=
  (v.2.1, -v.1, v.2.2 + 3)

private def shift (dx dy : ℤ) (v : Vertex) : Vertex :=
  (v.1 + dx, v.2.1 + dy, v.2.2)

private theorem rot_inj : Function.Injective rot := by
  intro v1 v2 h
  have hinv : rotInv (rot v1) = rotInv (rot v2) := congrArg rotInv h
  rcases v1 with ⟨x1, y1, d1⟩
  rcases v2 with ⟨x2, y2, d2⟩
  dsimp [rot, rotInv] at hinv
  have hd1 : d1 + 1 + 3 = d1 := by fin_cases d1 <;> decide
  have hd2 : d2 + 1 + 3 = d2 := by fin_cases d2 <;> decide
  simp only [neg_neg, hd1, hd2] at hinv
  exact hinv

private theorem shift_inj (dx dy : ℤ) : Function.Injective (shift dx dy) := by
  intro v1 v2 h
  rcases v1 with ⟨x1, y1, d1⟩
  rcases v2 with ⟨x2, y2, d2⟩
  simp only [shift, Prod.mk.injEq] at h
  rcases h with ⟨hx, hy, hd⟩
  have hx' : x1 = x2 := by omega
  have hy' : y1 = y2 := by omega
  subst hx' hy' hd
  rfl

private theorem neighbors_rot (v : Vertex) :
    neighbors (rot v) = (neighbors v).map rot := by
  rcases v with ⟨x, y, d⟩
  fin_cases d <;> simp [neighbors, rot, sub_eq_add_neg, add_comm]

private theorem neighbors_shift (dx dy : ℤ) (v : Vertex) :
    neighbors (shift dx dy v) = (neighbors v).map (shift dx dy) := by
  rcases v with ⟨x, y, d⟩
  fin_cases d <;>
    simp [neighbors, shift, sub_eq_add_neg, add_assoc, add_comm]

private def iso (v : Vertex) : Vertex → Vertex :=
  match v.2.2.val with
  | 0 => shift v.1 v.2.1
  | 1 => shift v.1 v.2.1 ∘ rot
  | 2 => shift v.1 v.2.1 ∘ rot ∘ rot
  | _ => shift v.1 v.2.1 ∘ rot ∘ rot ∘ rot

private theorem iso_zero (v : Vertex) : iso v (0, 0, 0) = v := by
  rcases v with ⟨x, y, d⟩
  fin_cases d <;> simp [iso, shift, rot]

private theorem iso_inj (v : Vertex) : Function.Injective (iso v) := by
  rcases v with ⟨x, y, d⟩
  fin_cases d
  · exact shift_inj x y
  · exact (shift_inj x y).comp rot_inj
  · exact (shift_inj x y).comp (rot_inj.comp rot_inj)
  · exact (shift_inj x y).comp (rot_inj.comp (rot_inj.comp rot_inj))

private theorem neighbors_iso (v u : Vertex) :
    neighbors (iso v u) = (neighbors u).map (iso v) := by
  rcases v with ⟨x, y, d⟩
  fin_cases d
  · simp [iso, neighbors_shift]
  · simp [iso, neighbors_shift, neighbors_rot, List.map_map]
  · simp [iso, neighbors_shift, neighbors_rot, List.map_map]
  · simp [iso, neighbors_shift, neighbors_rot, List.map_map]

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (acc : ℕ) :
    l.foldl (fun total x => total + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, Nat.add_assoc]

private theorem sum_filter_map_le {α : Type*} (l : List α) (p1 p2 : α → Bool) (f1 f2 : α → ℕ)
    (hp : ∀ x ∈ l, p2 x = true → p1 x = true)
    (hf : ∀ x ∈ l, f2 x ≤ f1 x) :
    ((l.filter p2).map f2).sum ≤ ((l.filter p1).map f1).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih
      (fun y hy h => hp y (List.mem_cons_of_mem x hy) h)
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
    have hfx := hf x (List.mem_cons_self)
    cases hp2 : p2 x with
    | true =>
      have hp1 : p1 x = true := hp x (List.mem_cons_self) hp2
      simp only [List.filter_cons, hp2, hp1, ↓reduceIte, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hfx ih'
    | false =>
      simp only [List.filter_cons, hp2, Bool.false_eq_true, ↓reduceIte]
      cases hp1 : p1 x with
      | true =>
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        exact Nat.le_trans ih' (Nat.le_add_left _ _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem countFrom_mono :
    ∀ (n : ℕ) (w : Vertex) (v1 v2 : List Vertex),
      v1 ⊆ v2 → countFrom n w v2 ≤ countFrom n w v1
  | 0, _, _, _, _ => le_rfl
  | n + 1, w, v1, v2, hsub => by
    simp only [countFrom, foldl_add_eq_sum, Nat.zero_add]
    refine sum_filter_map_le (neighbors w) _ _ _ _ ?_ ?_
    · intro u _ hu
      simp only [Bool.not_eq_true'] at hu ⊢
      by_contra h1
      have h1' : v1.contains u = true := Bool.eq_true_of_not_eq_false h1
      have hmem1 : u ∈ v1 := List.contains_iff_mem.mp h1'
      have hmem2 : v2.contains u = true := List.contains_iff_mem.mpr (hsub hmem1)
      rw [hmem2] at hu
      exact Bool.noConfusion hu
    · intro u _
      exact countFrom_mono n u (u :: v1) (u :: v2) (List.cons_subset_cons u hsub)

private theorem contains_map_of_inj {f : Vertex → Vertex} (hf : Function.Injective f)
    (l : List Vertex) (u : Vertex) :
    (l.map f).contains (f u) = l.contains u := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨y, hy, heq⟩
    rwa [← hf heq]
  · intro hu
    exact ⟨u, hu, rfl⟩

private theorem countFrom_map_equiv {f : Vertex → Vertex} (hf_inj : Function.Injective f)
    (hf_nbr : ∀ u, neighbors (f u) = (neighbors u).map f) :
    ∀ (n : ℕ) (v : Vertex) (visited : List Vertex),
      countFrom n (f v) (visited.map f) = countFrom n v visited
  | 0, _, _ => rfl
  | n + 1, v, visited => by
    simp only [countFrom, foldl_add_eq_sum, Nat.zero_add, hf_nbr v, List.filter_map,
      List.map_map]
    have hfilt : (fun x => !(visited.map f).contains x) ∘ f = (fun x => !visited.contains x) := by
      funext u
      simp only [Function.comp_apply, contains_map_of_inj hf_inj]
    have hrec : (fun w => countFrom n w (w :: visited.map f)) ∘ f =
        (fun w => countFrom n w (w :: visited)) := by
      funext u
      simp only [Function.comp_apply]
      exact countFrom_map_equiv hf_inj hf_nbr n u (u :: visited)
    rw [hfilt, hrec]

private theorem sum_map_mul_right {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem countFrom_le_a (n : ℕ) (v : Vertex) (visited : List Vertex) (hv : v ∈ visited) :
    countFrom n v visited ≤ a n := by
  have hsub : [v] ⊆ visited := by
    intro u hu
    simp only [List.mem_singleton] at hu
    rwa [hu]
  have h1 : countFrom n v visited ≤ countFrom n v [v] := countFrom_mono n v [v] visited hsub
  have h2 : countFrom n v [v] = a n := by
    have h := countFrom_map_equiv (iso_inj v) (neighbors_iso v) n (0, 0, 0) [(0, 0, 0)]
    simpa [a, iso_zero] using h
  exact h1.trans_eq h2

private theorem countFrom_add_le :
    ∀ (m n : ℕ) (v : Vertex) (visited : List Vertex),
      v ∈ visited → countFrom (m + n) v visited ≤ countFrom m v visited * a n
  | 0, n, v, visited, hv => by
    simp only [Nat.zero_add, countFrom, Nat.one_mul]
    exact countFrom_le_a n v visited hv
  | m + 1, n, v, visited, _ => by
    rw [Nat.succ_add]
    simp only [countFrom, foldl_add_eq_sum, Nat.zero_add]
    rw [← sum_map_mul_right]
    refine sum_filter_map_le (neighbors v) _ _ _ _ (fun _ _ h => h) ?_
    intro w _
    exact countFrom_add_le m n w (w :: visited) (List.mem_cons_self)

private theorem a_add_le (m n : ℕ) : a (m + n) ≤ a m * a n :=
  countFrom_add_le m n (0, 0, 0) [(0, 0, 0)] (List.mem_cons_self)

private def stair (k : ℕ) : Vertex :=
  let m : ℤ := ↑(k / 4)
  match k % 4 with
  | 0 => (m, m, 0)
  | 1 => (m + 1, m, 2)
  | 2 => (m + 1, m, 1)
  | _ => (m + 1, m + 1, 3)

private theorem stair_inj : Function.Injective stair := by
  intro i j hij
  dsimp [stair] at hij
  have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hi4 with h1 | h1 | h1 | h1 <;> rcases hj4 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2] at hij <;> omega

private theorem stair_succ_mem_neighbors (k : ℕ) :
    stair (k + 1) ∈ neighbors (stair k) := by
  dsimp [stair]
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    simp [h, h1, neighbors]; omega
  · have h1 : (k + 1) % 4 = 2 := by omega
    simp [h, h1, neighbors]; omega
  · have h1 : (k + 1) % 4 = 3 := by omega
    simp [h, h1, neighbors]; omega
  · have h1 : (k + 1) % 4 = 0 := by omega
    simp [h, h1, neighbors]; omega

private theorem le_sum_of_mem {α : Type*} (l : List α) (f : α → ℕ) {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

private theorem one_le_countFrom_stair :
    ∀ (n k : ℕ) (visited : List Vertex),
      visited ⊆ (List.range (k + 1)).map stair →
      1 ≤ countFrom n (stair k) visited
  | 0, _, _, _ => le_rfl
  | n + 1, k, visited, hsub => by
    simp only [countFrom, foldl_add_eq_sum, Nat.zero_add]
    have hmem_nbr : stair (k + 1) ∈ neighbors (stair k) := stair_succ_mem_neighbors k
    have hnot_vis : stair (k + 1) ∉ visited := by
      intro hmem
      have hmem_rng := hsub hmem
      rw [List.mem_map] at hmem_rng
      rcases hmem_rng with ⟨j, hj, hj_eq⟩
      rw [List.mem_range] at hj
      have : j = k + 1 := stair_inj hj_eq
      omega
    have hfilt : stair (k + 1) ∈ (neighbors (stair k)).filter (fun w => !visited.contains w) := by
      rw [List.mem_filter]
      refine ⟨hmem_nbr, ?_⟩
      simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hc
      exact hnot_vis (List.contains_iff_mem.mp hc)
    have hsub' : stair (k + 1) :: visited ⊆ (List.range (k + 2)).map stair := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩
      · have := hsub hu'
        rw [List.mem_map] at this ⊢
        rcases this with ⟨j, hj, hj_eq⟩
        exact ⟨j, List.mem_range.mpr (by rw [List.mem_range] at hj; omega), hj_eq⟩
    exact Nat.le_trans
      (one_le_countFrom_stair n (k + 1) (stair (k + 1) :: visited) hsub')
      (le_sum_of_mem _ (fun w => countFrom n w (w :: visited)) hfilt)

private theorem a_pos (n : ℕ) : 1 ≤ a n := by
  unfold a
  have h0 : stair 0 = (0, 0, 0) := by simp [stair]
  rw [← h0]
  refine one_le_countFrom_stair n 0 [stair 0] ?_
  intro u hu
  simp only [List.mem_singleton] at hu
  rw [hu]
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

theorem OMA.solution : OMA.R_oeis_a249565_R1.H1 := by
  classical
  let u : ℕ → ℝ := fun n => Real.log (OMA.S_oeis_a249565.a n : ℝ)
  have ha_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ (OMA.S_oeis_a249565.a n : ℝ) := fun n =>
    Nat.one_le_cast.mpr (a_pos n)
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < (OMA.S_oeis_a249565.a n : ℝ) := fun n =>
    zero_lt_one.trans_le (ha_ge1 n)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => by
    simpa [u] using Real.log_le_log zero_lt_one (ha_ge1 n)
  have hu_sub : Subadditive u := by
    intro m n
    dsimp [u]
    have hmul : (OMA.S_oeis_a249565.a (m + n) : ℝ) ≤
        (OMA.S_oeis_a249565.a m : ℝ) * (OMA.S_oeis_a249565.a n : ℝ) := by
      exact_mod_cast a_add_le m n
    have hlog := Real.log_le_log (ha_pos (m + n)) hmul
    rwa [Real.log_mul (ha_pos m).ne' (ha_pos n).ne'] at hlog
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
  have htend : Filter.Tendsto (fun n : ℕ => u n / (n : ℝ)) Filter.atTop (nhds hu_sub.lim) :=
    hu_sub.tendsto_lim hbdd
  refine ⟨Real.exp hu_sub.lim, Real.exp_pos hu_sub.lim, ?_⟩
  refine htend.rexp.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩
  dsimp only [u]
  change Real.exp (Real.log (OMA.S_oeis_a249565.a n : ℝ) / (n : ℝ)) = (OMA.S_oeis_a249565.a n : ℝ) ^ (1 / (n : ℝ))
  rw [Real.rpow_def_of_pos (ha_pos n), mul_one_div]
