import OMAReductions.R_oeis_a397501_R1_H1_R1_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Symmetric-difference cancellation for nested indecomposable relations

Suppose two indecomposable balanced `{-1, 0, 1}`-relations `u` (span `[p, q]`)
and `v` (span `[a, b]`) on an odd Pascal row `n = 2*m+1` (`m ≥ 71`) have
strictly nested spans `p < a` and `b < q`, overlap (`O = supp(u) ∩ supp(v) ≠ ∅`),
and never agree in sign on `O`.

Then `v i = -u i` on every `i ∈ O`, so their sum `w := u + v` cancels
completely on `O`:
1. `w` is a `{-1, 0, 1}`-vector with `W w = 0`, support `supp(u) Δ supp(v)`,
   and the exact same span `[p, q]` as `u` (since `v p = 0` and `v q = 0`).
2. By indecomposability of `u`, `supp(v)` cannot be contained in `supp(u)`,
   so `∃ j, u j = 0 ∧ v j ≠ 0`, and the overlap restriction `O.indicator u`
   has nonzero weight `W (O.indicator u) ≠ 0`.
3. Splitting on whether `w = u + v` is decomposable or indecomposable (and in
   the indecomposable case, whether `|O| = 1` or `2 ≤ |O|`) yields three
   genuinely distinct hypotheses:
   - `H1`: No row `m ≥ 71` admits two disjoint nonempty indecomposable
     balanced signed relations (arising whenever `w = u + v` is decomposable).
   - `H2`: Single-index pivot overlap (`|O| = 1`): no nested indecomposable
     pair `(u, v)` cancels at a unique index `c ∈ [a, b]` with indecomposable
     sum `u + v` on `[p, q]`.
   - `H3`: Multi-index overlap (`2 ≤ |O|`): no nested indecomposable pair
     `(u, v)` cancels on at least two indices in `[a, b]` with indecomposable
     sum `u + v` on `[p, q]`.
-/

namespace OMA.R_oeis_a397501_R1_H1_R1_H2_R1_H1_R1
open Finset OMA.R_oeis_a397501_R1_H1_R1_H2_R1

/-- Any nonempty balanced signed relation contains an indecomposable
(minimal-support) nonempty balanced signed relation within its support. -/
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

/-- No odd row `2*m+1` (`m ≥ 71`) admits two disjoint nonempty indecomposable
balanced signed relations. (This handles the case where `u + v` is decomposable.) -/
def H1 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ w₁ w₂ p₁ q₁ p₂ q₂, R w₁ p₁ q₁ → R w₂ p₂ q₂ →
    (∀ i, w₁ i = 0 ∨ w₂ i = 0) → False

/-- Single-index pivot overlap (`|supp(u) ∩ supp(v)| = 1`): no nested
indecomposable pair `(u, v)` cancels at a unique index `c ∈ [a, b]` to yield
an indecomposable sum `u + v` on `[p, q]`. -/
def H2 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b c, R u p q → R v a b → R (u + v) p q →
    p < a → b < q → a ≤ c → c ≤ b →
    u c ≠ 0 → v c = -u c →
    (∃ j, u j = 0 ∧ v j ≠ 0) →
    (∀ i, i ≠ c → u i = 0 ∨ v i = 0) → False

/-- Multi-index overlap (`2 ≤ |supp(u) ∩ supp(v)|`): no nested indecomposable
pair `(u, v)` cancels with opposite signs on at least two indices in `[a, b]`
to yield an indecomposable sum `u + v` on `[p, q]` with nonzero overlap weight. -/
def H3 : Prop := ∀ m : ℕ, 71 ≤ m →
  let n := 2*m+1
  let W (x : Fin (m+1) → ℤ) := ∑ i, x i * (n.choose i : ℤ)
  let R (x : Fin (m+1) → ℤ) (p q : Fin (m+1)) :=
    (∀ i, (x i).natAbs ≤ 1) ∧ W x = 0 ∧
    x p ≠ 0 ∧ x q ≠ 0 ∧ (∀ i, x i ≠ 0 → p ≤ i ∧ i ≤ q) ∧
    (∀ s : Set (Fin (m+1)), W (s.indicator x) = 0 →
      (∀ i ∈ s, x i = 0) ∨ (∀ i ∉ s, x i = 0)) ∧
    n+1 < 3*q.val ∧ (n-p.val ∣ q.val.descFactorial (q.val-p.val)) ∧
    (q.val ∣ (n-p.val).descFactorial (q.val-p.val))
  ∀ u v p q a b, R u p q → R v a b → R (u + v) p q →
    p < a → b < q →
    (∀ i, u i ≠ 0 → v i ≠ 0 → v i = -u i) →
    (∃ j, u j = 0 ∧ v j ≠ 0) →
    W ({i | u i ≠ 0 ∧ v i ≠ 0}.indicator u) ≠ 0 →
    2 ≤ (Finset.univ.filter (fun i => u i ≠ 0 ∧ v i ≠ 0)).card → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397501_R1_H1_R1_H2_R1.H1 := by
  classical
  intro hdisj hpivot hmulti m hm n W R u v p q a b hu hv hpa hbq hover
  by_contra hno
  push Not at hno
  have hopp : ∀ i, u i ≠ 0 → v i ≠ 0 → v i = -u i := by
    intro i hui hvi
    have h1 := hu.1 i
    have h2 := hv.1 i
    have hneq : u i ≠ v i := fun heq => hui (hno i heq)
    omega
  let w : Fin (m+1) → ℤ := u + v
  have hwb : ∀ i, (w i).natAbs ≤ 1 := by
    intro i
    have h1 := hu.1 i
    have h2 := hv.1 i
    change (u i + v i).natAbs ≤ 1
    by_cases hui : u i = 0
    · simp [hui, h2]
    · by_cases hvi : v i = 0
      · simp [hvi, h1]
      · rw [hopp i hui hvi, add_neg_cancel]; decide
  have hw0 : W w = 0 := by
    dsimp [W, w]
    simp only [add_mul, Finset.sum_add_distrib]
    change W u + W v = 0
    rw [hu.2.1, hv.2.1, add_zero]
  have hvp0 : v p = 0 := by
    by_contra hne
    have := (hv.2.2.2.2.1 p hne).1
    omega
  have hvq0 : v q = 0 := by
    by_contra hne
    have := (hv.2.2.2.2.1 q hne).2
    omega
  have hwp : w p ≠ 0 := by
    change u p + v p ≠ 0
    rw [hvp0, add_zero]
    exact hu.2.2.1
  have hwq : w q ≠ 0 := by
    change u q + v q ≠ 0
    rw [hvq0, add_zero]
    exact hu.2.2.2.1
  have hwspan : ∀ i, w i ≠ 0 → p ≤ i ∧ i ≤ q := by
    intro i hi
    change u i + v i ≠ 0 at hi
    by_cases hui : u i = 0
    · have hvi : v i ≠ 0 := by omega
      have hvb := hv.2.2.2.2.1 i hvi
      exact ⟨le_trans hpa.le hvb.1, le_trans hvb.2 hbq.le⟩
    · exact hu.2.2.2.2.1 i hui
  have hv_out : ∃ j, u j = 0 ∧ v j ≠ 0 := by
    by_contra hsub
    push Not at hsub
    have hind_eq : {i | v i ≠ 0}.indicator u = -v := by
      funext i
      by_cases hvi : v i = 0
      · simp [hvi]
      · have hui : u i ≠ 0 := fun h0 => hvi (hsub i h0)
        simp only [Set.indicator_of_mem (show i ∈ {i | v i ≠ 0} from hvi), Pi.neg_apply]
        have := hopp i hui hvi
        omega
    have hW0 : W ({i | v i ≠ 0}.indicator u) = 0 := by
      rw [hind_eq]
      dsimp [W]
      simp only [neg_mul, Finset.sum_neg_distrib]
      change -(W v) = 0
      rw [hv.2.1, neg_zero]
    rcases hu.2.2.2.2.2.1 {i | v i ≠ 0} hW0 with h1 | h2
    · obtain ⟨i, hui, hvi⟩ := hover
      exact hui (h1 i hvi)
    · exact hu.2.2.1 (h2 p (by simp [hvp0]))
  have hwend := endpointRules m w p q hwb hwp hwq hwspan hw0
  by_cases hwind : ∀ s : Set (Fin (m+1)), W (s.indicator w) = 0 →
      (∀ i ∈ s, w i = 0) ∨ (∀ i ∉ s, w i = 0)
  · have hwR : R w p q := ⟨hwb, hw0, hwp, hwq, hwspan, hwind, hwend⟩
    let O := Finset.univ.filter (fun i : Fin (m+1) => u i ≠ 0 ∧ v i ≠ 0)
    have hOne : O.Nonempty := by
      obtain ⟨i, hui, hvi⟩ := hover
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hui, hvi⟩⟩
    have hOpos : 1 ≤ O.card := hOne.card_pos
    rcases eq_or_lt_of_le hOpos with hcard1 | hcard2
    · obtain ⟨c, hcO⟩ := Finset.card_eq_one.mp hcard1.symm
      have hc_mem : c ∈ O := by rw [hcO]; exact mem_singleton_self c
      obtain ⟨huc, hvc⟩ := (mem_filter.mp hc_mem).2
      have hac : a ≤ c := (hv.2.2.2.2.1 c hvc).1
      have hcb : c ≤ b := (hv.2.2.2.2.1 c hvc).2
      have huniq : ∀ i, i ≠ c → u i = 0 ∨ v i = 0 := by
        intro i hic
        by_contra! hboth
        have hiO : i ∈ O := mem_filter.mpr ⟨mem_univ i, hboth.1, hboth.2⟩
        rw [hcO, mem_singleton] at hiO
        exact hic hiO
      exact hpivot m hm u v p q a b c hu hv hwR hpa hbq hac hcb huc (hopp c huc hvc) hv_out huniq
    · have hWt : W ({i | u i ≠ 0 ∧ v i ≠ 0}.indicator u) ≠ 0 := by
        intro hzero
        rcases hu.2.2.2.2.2.1 {i | u i ≠ 0 ∧ v i ≠ 0} hzero with h1 | h2
        · obtain ⟨i, hui, hvi⟩ := hover
          exact hui (h1 i ⟨hui, hvi⟩)
        · exact hu.2.2.1 (h2 p (by simp [hvp0]))
      exact hmulti m hm u v p q a b hu hv hwR hpa hbq hopp hv_out hWt hcard2
  · push Not at hwind
    obtain ⟨s, hs0, ⟨i₁, hi₁, hwi₁⟩, ⟨i₂, hi₂, hwi₂⟩⟩ := hwind
    let Wh : (Fin (m+1) → ℤ) →+ ℤ := {
      toFun := fun x => ∑ i, x i * (n.choose i : ℤ)
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib] }
    let a₁ := s.indicator w
    let a₂ := sᶜ.indicator w
    have ha₁0 : Wh a₁ = 0 := hs0
    have ha₂0 : Wh a₂ = 0 := by
      have hsplit : a₁ + a₂ = w := by
        funext i
        by_cases hi : i ∈ s <;> simp [a₁, a₂, hi]
      have hsum : Wh a₁ + Wh a₂ = Wh w := by rw [← map_add, hsplit]
      have hWw : Wh w = 0 := hw0
      omega
    have ha₁ne : a₁ ≠ 0 := by
      intro h0
      have := congrFun h0 i₁
      simp [a₁, hi₁] at this
      exact hwi₁ this
    have ha₂ne : a₂ ≠ 0 := by
      intro h0
      have := congrFun h0 i₂
      simp [a₂, hi₂] at this
      exact hwi₂ this
    have extract (x : Fin (m+1) → ℤ) (hxb : ∀ i, (x i).natAbs ≤ 1)
        (hx0 : Wh x = 0) (hxne : x ≠ 0) :
        ∃ z p' q', (∀ i, (z i).natAbs ≤ (x i).natAbs) ∧ R z p' q' := by
      obtain ⟨z, hzle, hz0, hzne, hzind⟩ := minimalRelation Wh x hx0 hxne
      have hzb : ∀ i, (z i).natAbs ≤ 1 := fun i => (hzle i).trans (hxb i)
      let D := Finset.univ.filter (fun i : Fin (m+1) => z i ≠ 0)
      have hDne : D.Nonempty := by
        by_contra h0
        apply hzne
        funext i
        by_contra hzi
        exact h0 ⟨i, mem_filter.mpr ⟨mem_univ i, hzi⟩⟩
      let p' := D.min' hDne
      let q' := D.max' hDne
      have hp' : z p' ≠ 0 := (mem_filter.mp (D.min'_mem hDne)).2
      have hq' : z q' ≠ 0 := (mem_filter.mp (D.max'_mem hDne)).2
      have hspan' (i) (hi : z i ≠ 0) : p' ≤ i ∧ i ≤ q' := by
        have hd : i ∈ D := mem_filter.mpr ⟨mem_univ i, hi⟩
        exact ⟨D.min'_le i hd, D.le_max' i hd⟩
      exact ⟨z, p', q', hzle, hzb, hz0, hp', hq', hspan', hzind,
        endpointRules m z p' q' hzb hp' hq' hspan' hz0⟩
    have ha₁b : ∀ i, (a₁ i).natAbs ≤ 1 := by
      intro i; by_cases hi : i ∈ s <;> simp [a₁, hi, hwb i]
    have ha₂b : ∀ i, (a₂ i).natAbs ≤ 1 := by
      intro i; by_cases hi : i ∈ s <;> simp [a₂, hi, hwb i]
    obtain ⟨w₁, p₁, q₁, hw₁le, hw₁R⟩ := extract a₁ ha₁b ha₁0 ha₁ne
    obtain ⟨w₂, p₂, q₂, hw₂le, hw₂R⟩ := extract a₂ ha₂b ha₂0 ha₂ne
    have hwdisj : ∀ i, w₁ i = 0 ∨ w₂ i = 0 := by
      intro i
      have h1 := hw₁le i
      have h2 := hw₂le i
      by_cases hi : i ∈ s
      · right; simp [a₂, hi] at h2; omega
      · left; simp [a₁, hi] at h1; omega
    exact hdisj m hm w₁ w₂ p₁ q₁ p₂ q₂ hw₁R hw₂R hwdisj

end OMA.R_oeis_a397501_R1_H1_R1_H2_R1_H1_R1
