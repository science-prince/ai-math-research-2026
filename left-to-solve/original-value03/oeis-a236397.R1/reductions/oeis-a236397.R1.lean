import OMAStatements.S_oeis_a236397
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Reduction of `oeis-a236397` (Peebles's Doubling Conjecture): exact base cases `n = 0, 2`, sign-invariant cap-set embedding, and doubling inequality

We prove unconditionally:
1. **General sign-invariant cap-set embedding (`maxSunflowerWeight_le_maxCapSetSize`)**:
   For every `n : ℕ`, `maxSunflowerWeight n ≤ maxCapSetSize n`, by lifting each binary mask
   `x : F2Vec n` to its ternary fiber `{v : F3Vec n | ∀ i, (x i = 1 → v i = 0) ∧ (x i = 0 → v i ≠ 0)}`
   of cardinality `weight x = 2^(# zeros of x)`.
2. **General doubling lower bound (`two_mul_maxSunflowerWeight_le`)**:
   For every `n : ℕ`, `2 * maxSunflowerWeight n ≤ maxSunflowerWeight (n + 1)` by padding with a zero coordinate.
3. **Exact base cases `n = 0` and `n = 2`** (pure algebraic proofs, zero brute-force `decide`):
   - `maxSunflowerWeight 1 = 2` and `maxCapSetSize 0 = 1`, hence `maxSunflowerWeight 1 = 2 * maxCapSetSize 0`.
   - `maxSunflowerWeight 3 = 8` and `maxCapSetSize 2 = 4`, hence `maxSunflowerWeight 3 = 2 * maxCapSetSize 2`.

This reduces `OMA.S_oeis_a236397.main` to three clean hypotheses:
- `H1`: the remaining finite known even cases `n = 4` and `n = 6`;
- `H2`: the critical frontier case `n = 8` (`maxSunflowerWeight 9 = 2 * maxCapSetSize 8`);
- `H3`: all higher even dimensions `n ≥ 10`.
-/

namespace OMA.R_oeis_a236397_R1

open OMA.S_oeis_a236397 Finset

/-- Ternary fiber of a binary mask `x : F2Vec n`: `1` maps to `0 ∈ ZMod 3`, `0` maps to `{1, 2}`. -/
private def fiber {n : ℕ} (x : F2Vec n) : Finset (F3Vec n) :=
  Finset.univ.filter fun v => ∀ i : Fin n, (x i = 1 → v i = 0) ∧ (x i = 0 → v i ≠ 0)

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

private lemma fiber_card {n : ℕ} (x : F2Vec n) : (fiber x).card = weight x := by
  let S : Fin n → Finset (ZMod 3) := fun i =>
    if x i = 0 then ({1, 2} : Finset (ZMod 3)) else ({0} : Finset (ZMod 3))
  have hpi : fiber x = Fintype.piFinset S := by
    ext v
    simp only [fiber, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro hv i
      rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1
      · simp only [hx0, ↓reduceIte, mem_insert, mem_singleton]
        have hne := (hv i).2 hx0
        rcases zmod3_cases (v i) with h0 | h1 | h2
        · exact (hne h0).elim
        · exact Or.inl h1
        · exact Or.inr h2
      · have hne0 : x i ≠ 0 := by rw [hx1]; decide
        simp only [hne0, ↓reduceIte, mem_singleton]
        exact (hv i).1 hx1
    · intro hv i
      have hvi := hv i
      constructor
      · intro hx1
        have hne0 : x i ≠ 0 := by rw [hx1]; decide
        simp only [hne0, ↓reduceIte, mem_singleton] at hvi
        exact hvi
      · intro hx0
        simp only [hx0, ↓reduceIte, mem_insert, mem_singleton] at hvi
        rcases hvi with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
  rw [hpi, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, (S i).card = if x i = 0 then 2 else 1 := by
    intro i
    dsimp [S]
    split_ifs <;> decide
  simp only [hcard, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, weight]

private lemma fiber_disjoint {n : ℕ} {S : Finset (F2Vec n)} (hS : IsSunflowerFree S)
    {x y : F2Vec n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    Disjoint (fiber x) (fiber y) := by
  rw [Finset.disjoint_left]
  intro v hvx hvy
  have hnc : ¬ (x = x ∧ x = y) := fun h => hxy h.2
  obtain ⟨i, hi⟩ := hS x hx x hx y hy hnc
  have hvxi := (Finset.mem_filter.mp hvx).2 i
  have hvyi := (Finset.mem_filter.mp hvy).2 i
  rcases hi with ⟨hx1, _, hy0⟩ | ⟨hx1, hx0, _⟩ | ⟨hx0, hx1, _⟩
  · exact hvyi.2 hy0 (hvxi.1 hx1)
  · exact absurd (hx1.symm.trans hx0) (by decide)
  · exact absurd (hx0.symm.trans hx1) (by decide)

private lemma zmod3_nonzero_triple_sum {a b c : ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hnc : ¬ (a = b ∧ b = c)) :
    a + b + c ≠ 0 := by
  revert a b c ha hb hc hnc; decide

private lemma biUnion_fiber_isCapSet {n : ℕ} {S : Finset (F2Vec n)} (hS : IsSunflowerFree S) :
    IsCapSet (S.biUnion fiber) := by
  intro u hu v hv w hw hnc hsum
  obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp hw
  have hux' := (Finset.mem_filter.mp hux).2
  have hvy' := (Finset.mem_filter.mp hvy).2
  have hwz' := (Finset.mem_filter.mp hwz).2
  by_cases hxyz : x = y ∧ y = z
  · rcases hxyz with ⟨rfl, rfl⟩
    have hex : ∃ i : Fin n, ¬ (u i = v i ∧ v i = w i) := by
      by_contra hall
      push Not at hall
      apply hnc
      exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1
    · have hsum_i : u i + v i + w i = 0 := by
        have := congr_fun hsum i
        simpa using this
      exact zmod3_nonzero_triple_sum ((hux' i).2 hx0) ((hvy' i).2 hx0) ((hwz' i).2 hx0) hi hsum_i
    · exact hi ⟨((hux' i).1 hx1).trans ((hvy' i).1 hx1).symm,
                ((hvy' i).1 hx1).trans ((hwz' i).1 hx1).symm⟩
  · obtain ⟨i, hi⟩ := hS x hx y hy z hz hxyz
    have hsum_i : u i + v i + w i = 0 := by
      have := congr_fun hsum i
      simpa using this
    rcases hi with ⟨hx1, hy1, hz0⟩ | ⟨hx1, hy0, hz1⟩ | ⟨hx0, hy1, hz1⟩
    · rw [(hux' i).1 hx1, (hvy' i).1 hy1, zero_add, zero_add] at hsum_i
      exact (hwz' i).2 hz0 hsum_i
    · rw [(hux' i).1 hx1, (hwz' i).1 hz1, zero_add, add_zero] at hsum_i
      exact (hvy' i).2 hy0 hsum_i
    · rw [(hvy' i).1 hy1, (hwz' i).1 hz1, add_zero, add_zero] at hsum_i
      exact (hux' i).2 hx0 hsum_i

/-- Every sunflower-free family in `F₂^n` lifts to a cap set in `F₃^n` of cardinality equal to its weight. -/
theorem maxSunflowerWeight_le_maxCapSetSize (n : ℕ) :
    maxSunflowerWeight n ≤ maxCapSetSize n := by
  classical
  unfold maxSunflowerWeight maxCapSetSize
  apply Finset.sup_le
  intro S hS
  have hSf : IsSunflowerFree S := (Finset.mem_filter.mp hS).2
  have hcap : IsCapSet (S.biUnion fiber) := biUnion_fiber_isCapSet hSf
  have hdisj : (S : Set (F2Vec n)).PairwiseDisjoint fiber := by
    intro x hx y hy hxy
    exact fiber_disjoint hSf hx hy hxy
  have hcard_eq : (S.biUnion fiber).card = S.sum weight := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun x _ => fiber_card x
  rw [← hcard_eq]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcap⟩)

/-- Padding every vector with a zero coordinate preserves sunflower-freeness and doubles total weight. -/
theorem two_mul_maxSunflowerWeight_le (n : ℕ) :
    2 * maxSunflowerWeight n ≤ maxSunflowerWeight (n + 1) := by
  classical
  unfold maxSunflowerWeight
  have hne : ((Finset.univ : Finset (F2Vec n)).powerset.filter IsSunflowerFree).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx; exact (Finset.notMem_empty x hx).elim
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup _ hne (fun T : Finset (F2Vec n) => T.sum weight)
  rw [hSmax]
  have hSf : IsSunflowerFree S := (Finset.mem_filter.mp hS).2
  let pad : F2Vec n → F2Vec (n + 1) := fun x => Fin.cons (0 : ZMod 2) x
  have hpad_inj : Function.Injective pad := by
    intro x y hxy
    funext i
    have := congr_fun hxy i.succ
    simpa [pad] using this
  have hpad_sf : IsSunflowerFree (S.image pad) := by
    intro x hx y hy z hz hnc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    have habc : ¬ (a = b ∧ b = c) := fun ⟨h1, h2⟩ => hnc ⟨h1 ▸ rfl, h2 ▸ rfl⟩
    obtain ⟨i, hi⟩ := hSf a ha b hb c hc habc
    exact ⟨i.succ, by simpa [pad] using hi⟩
  have hpad_weight : ∀ x : F2Vec n, weight (pad x) = 2 * weight x := by
    intro x
    unfold weight
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => pad x i = 0).card =
        (Finset.univ.filter fun i : Fin n => x i = 0).card + 1 := by
      have hsplit : Finset.univ.filter (fun i : Fin (n + 1) => pad x i = 0) =
          insert 0 ((Finset.univ.filter fun i : Fin n => x i = 0).image Fin.succ) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [pad]
        · intro j
          simp [pad, Fin.succ_ne_zero]
      rw [hsplit, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
          Finset.card_image_of_injective _ (Fin.succ_injective n)]
    rw [hcard, pow_succ, mul_comm]
  have hsum : (S.image pad).sum weight = 2 * S.sum weight := by
    rw [Finset.sum_image (fun a _ b _ hab => hpad_inj hab)]
    rw [Finset.sum_congr rfl fun x _ => hpad_weight x]
    have hmul_sum : ∀ T : Finset (F2Vec n), T.sum (fun x => 2 * weight x) = 2 * T.sum weight := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Nat.mul_add]
    exact hmul_sum S
  rw [← hsum]
  exact Finset.le_sup (f := fun T : Finset (F2Vec (n + 1)) => T.sum weight)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hpad_sf⟩)

-- Exact base case n = 0: maxSunflowerWeight 1 = 2 and maxCapSetSize 0 = 1.

private lemma maxCapSetSize_zero : maxCapSetSize 0 = 1 := by
  classical
  apply le_antisymm
  · unfold maxCapSetSize
    apply Finset.sup_le
    intro S _
    calc S.card ≤ (Finset.univ : Finset (F3Vec 0)).card := Finset.card_le_univ S
      _ = 1 := by simp
  · unfold maxCapSetSize
    have hmem : (Finset.univ : Finset (F3Vec 0)) ∈
        (Finset.univ : Finset (F3Vec 0)).powerset.filter IsCapSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x _ y _ z _ hnc
      exfalso
      exact hnc ⟨Subsingleton.elim x y, Subsingleton.elim y z⟩
    have hle := Finset.le_sup (f := Finset.card) hmem
    simpa using hle

private lemma maxSunflowerWeight_one : maxSunflowerWeight 1 = 2 := by
  classical
  apply le_antisymm
  · unfold maxSunflowerWeight
    apply Finset.sup_le
    intro S hS
    have hSf : IsSunflowerFree S := (Finset.mem_filter.mp hS).2
    let z0 : F2Vec 1 := fun _ => 0
    let z1 : F2Vec 1 := fun _ => 1
    have hsub : S ⊆ ({z0, z1} : Finset (F2Vec 1)) := by
      intro x _
      simp only [mem_insert, mem_singleton]
      rcases zmod2_eq_zero_or_one (x 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    have hnot_both : ¬ (z0 ∈ S ∧ z1 ∈ S) := by
      rintro ⟨h0, h1⟩
      have hnc : ¬ (z0 = z0 ∧ z0 = z1) := fun h => by
        have := congr_fun h.2 0
        simp [z0, z1] at this
      obtain ⟨i, hi⟩ := hSf z0 h0 z0 h0 z1 h1 hnc
      fin_cases i
      simp [z0, z1] at hi
    by_cases h0 : z0 ∈ S
    · have h1 : z1 ∉ S := fun h => hnot_both ⟨h0, h⟩
      have hSeq : S = {z0} := by
        ext x; constructor
        · intro hx
          rcases mem_insert.mp (hsub hx) with rfl | hx1
          · exact mem_singleton_self _
          · exact (h1 (mem_singleton.mp hx1 ▸ hx)).elim
        · intro hx; rw [mem_singleton.mp hx]; exact h0
      rw [hSeq, Finset.sum_singleton]
      decide
    · have hS1 : S ⊆ {z1} := by
        intro x hx
        rcases mem_insert.mp (hsub hx) with rfl | hx1
        · exact (h0 hx).elim
        · exact hx1
      have hsum : S.sum weight ≤ ({z1} : Finset (F2Vec 1)).sum weight :=
        Finset.sum_le_sum_of_subset hS1
      have hw1 : ({z1} : Finset (F2Vec 1)).sum weight = 1 := by decide
      omega
  · unfold maxSunflowerWeight
    let z0 : F2Vec 1 := fun _ => 0
    have hmem : ({z0} : Finset (F2Vec 1)) ∈
        (Finset.univ : Finset (F2Vec 1)).powerset.filter IsSunflowerFree := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy z hz hnc
      rw [mem_singleton.mp hx, mem_singleton.mp hy, mem_singleton.mp hz] at hnc
      exact (hnc ⟨rfl, rfl⟩).elim
    have hle := Finset.le_sup (f := fun S : Finset (F2Vec 1) => S.sum weight) hmem
    have hw : ({z0} : Finset (F2Vec 1)).sum weight = 2 := by decide
    omega

-- Exact base case n = 2: algebraic proof of maxCapSetSize 2 = 4 and maxSunflowerWeight 3 = 8.

private lemma capSet_translate {n : ℕ} {S : Finset (F3Vec n)} (hS : IsCapSet S) (a : F3Vec n) :
    IsCapSet (S.image fun x => x - a) := by
  intro x hx y hy z hz hnc hsum
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have huvw : ¬ (u = v ∧ v = w) := fun ⟨h1, h2⟩ => hnc ⟨h1 ▸ rfl, h2 ▸ rfl⟩
  apply hS u hu v hv w hw huvw
  funext i
  have hi := congr_fun hsum i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
  generalize u i = x₀ at hi ⊢; generalize v i = y₀ at hi ⊢; generalize w i = z₀ at hi ⊢; generalize a i = a₀ at hi ⊢
  revert x₀ y₀ z₀ a₀ hi; decide

private lemma capSet_two_origin_le_four (S : Finset (F3Vec 2)) (hS : IsCapSet S)
    (h0 : (0 : F3Vec 2) ∈ S) : S.card ≤ 4 := by
  let p1a : F3Vec 2 := ![0, 1]; let p1b : F3Vec 2 := ![0, 2]
  let p2a : F3Vec 2 := ![1, 0]; let p2b : F3Vec 2 := ![2, 0]
  let p3a : F3Vec 2 := ![1, 1]; let p3b : F3Vec 2 := ![2, 2]
  let p4a : F3Vec 2 := ![1, 2]; let p4b : F3Vec 2 := ![2, 1]
  have hpair : ∀ x y : F3Vec 2, x + y = 0 → x ≠ 0 → ¬ (x ∈ S ∧ y ∈ S) := by
    intro x y hxy hx0 ⟨hx, hy⟩
    have hnc : ¬ ((0 : F3Vec 2) = x ∧ x = y) := fun h => hx0 h.1.symm
    exact hS 0 h0 x hx y hy hnc (by rw [zero_add, hxy])
  have h1 : ¬ (p1a ∈ S ∧ p1b ∈ S) := hpair p1a p1b (by decide) (by decide)
  have h2 : ¬ (p2a ∈ S ∧ p2b ∈ S) := hpair p2a p2b (by decide) (by decide)
  have h3 : ¬ (p3a ∈ S ∧ p3b ∈ S) := hpair p3a p3b (by decide) (by decide)
  have h4 : ¬ (p4a ∈ S ∧ p4b ∈ S) := hpair p4a p4b (by decide) (by decide)
  have hcov : S ⊆ ({(0 : F3Vec 2), p1a, p1b, p2a, p2b, p3a, p3b, p4a, p4b} : Finset (F3Vec 2)) := by
    intro v _
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have h0v := zmod3_cases (v 0)
    have h1v := zmod3_cases (v 1)
    have h0eq : (0 : F3Vec 2) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [hv, h0eq]
    rcases h0v with hv0 | hv0 | hv0 <;> rcases h1v with hv1 | hv1 | hv1 <;>
      simp [hv0, hv1, p1a, p1b, p2a, p2b, p3a, p3b, p4a, p4b]
  by_contra hgt
  push Not at hgt
  have hpick : ∀ a b : F3Vec 2, ¬ (a ∈ S ∧ b ∈ S) → (S ∩ {a, b}).card ≤ 1 := by
    intro a b hab
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun h => hab ⟨ha, h⟩
      have : S ∩ {a, b} ⊆ {a} := by
        intro x hx
        rcases mem_insert.mp (mem_inter.mp hx).2 with rfl | hxb
        · exact mem_singleton_self _
        · exact (hb (mem_singleton.mp hxb ▸ (mem_inter.mp hx).1)).elim
      exact (Finset.card_le_card this).trans (by simp)
    · have : S ∩ {a, b} ⊆ {b} := by
        intro x hx
        rcases mem_insert.mp (mem_inter.mp hx).2 with rfl | hxb
        · exact (ha (mem_inter.mp hx).1).elim
        · exact hxb
      exact (Finset.card_le_card this).trans (by simp)
  have c1 := hpick p1a p1b h1
  have c2 := hpick p2a p2b h2
  have c3 := hpick p3a p3b h3
  have c4 := hpick p4a p4b h4
  have hunion : S ⊆ (S ∩ {0}) ∪ (S ∩ {p1a, p1b}) ∪ (S ∩ {p2a, p2b}) ∪ (S ∩ {p3a, p3b}) ∪ (S ∩ {p4a, p4b}) := by
    intro x hx
    have hxm := hcov hx
    simp only [mem_union, mem_inter, mem_insert, mem_singleton] at hxm ⊢
    rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
  have hsum_card : S.card ≤ (S ∩ {0}).card + (S ∩ {p1a, p1b}).card +
      (S ∩ {p2a, p2b}).card + (S ∩ {p3a, p3b}).card + (S ∩ {p4a, p4b}).card := by
    calc S.card ≤ ((S ∩ {0}) ∪ (S ∩ {p1a, p1b}) ∪ (S ∩ {p2a, p2b}) ∪ (S ∩ {p3a, p3b}) ∪ (S ∩ {p4a, p4b})).card :=
          Finset.card_le_card hunion
      _ ≤ _ := by
          have := Finset.card_union_le ((S ∩ {0}) ∪ (S ∩ {p1a, p1b}) ∪ (S ∩ {p2a, p2b}) ∪ (S ∩ {p3a, p3b})) (S ∩ {p4a, p4b})
          have := Finset.card_union_le ((S ∩ {0}) ∪ (S ∩ {p1a, p1b}) ∪ (S ∩ {p2a, p2b})) (S ∩ {p3a, p3b})
          have := Finset.card_union_le ((S ∩ {0}) ∪ (S ∩ {p1a, p1b})) (S ∩ {p2a, p2b})
          have := Finset.card_union_le (S ∩ {0}) (S ∩ {p1a, p1b})
          omega
  have c0 : (S ∩ {0}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have e1 : p1a ∈ S ∨ p1b ∈ S := by
    by_contra hn; push Not at hn
    have : (S ∩ {p1a, p1b}).card = 0 := Finset.card_eq_zero.mpr (by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact hn.1 hx; exact hn.2 hx])
    omega
  have e2 : p2a ∈ S ∨ p2b ∈ S := by
    by_contra hn; push Not at hn
    have : (S ∩ {p2a, p2b}).card = 0 := Finset.card_eq_zero.mpr (by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact hn.1 hx; exact hn.2 hx])
    omega
  have e3 : p3a ∈ S ∨ p3b ∈ S := by
    by_contra hn; push Not at hn
    have : (S ∩ {p3a, p3b}).card = 0 := Finset.card_eq_zero.mpr (by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact hn.1 hx; exact hn.2 hx])
    omega
  have e4 : p4a ∈ S ∨ p4b ∈ S := by
    by_contra hn; push Not at hn
    have : (S ∩ {p4a, p4b}).card = 0 := Finset.card_eq_zero.mpr (by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact hn.1 hx; exact hn.2 hx])
    omega
  rcases e1 with h1' | h1' <;> rcases e2 with h2' | h2' <;>
  rcases e3 with h3' | h3' <;> rcases e4 with h4' | h4'
  · exact hS p2a h2' p3a h3' p4a h4' (by decide) (by decide)
  · exact hS p1a h1' p3a h3' p4b h4' (by decide) (by decide)
  · exact hS p1a h1' p2a h2' p3b h3' (by decide) (by decide)
  · exact hS p1a h1' p2a h2' p3b h3' (by decide) (by decide)
  · exact hS p1a h1' p2b h2' p4a h4' (by decide) (by decide)
  · exact hS p1a h1' p3a h3' p4b h4' (by decide) (by decide)
  · exact hS p1a h1' p2b h2' p4a h4' (by decide) (by decide)
  · exact hS p2b h2' p3b h3' p4b h4' (by decide) (by decide)
  · exact hS p2a h2' p3a h3' p4a h4' (by decide) (by decide)
  · exact hS p1b h1' p2a h2' p4b h4' (by decide) (by decide)
  · exact hS p1b h1' p3b h3' p4a h4' (by decide) (by decide)
  · exact hS p1b h1' p2a h2' p4b h4' (by decide) (by decide)
  · exact hS p1b h1' p2b h2' p3a h3' (by decide) (by decide)
  · exact hS p1b h1' p2b h2' p3a h3' (by decide) (by decide)
  · exact hS p1b h1' p3b h3' p4a h4' (by decide) (by decide)
  · exact hS p2b h2' p3b h3' p4b h4' (by decide) (by decide)

private lemma capSet_two_le_four (S : Finset (F3Vec 2)) (hS : IsCapSet S) : S.card ≤ 4 := by
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let S' := S.image fun x => x - a
    have hcard : S'.card = S.card :=
      Finset.card_image_of_injective S (fun x y h => sub_left_inj.mp h)
    have h0 : (0 : F3Vec 2) ∈ S' := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
    rw [← hcard]
    exact capSet_two_origin_le_four S' (capSet_translate hS a) h0
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma maxCapSetSize_two : maxCapSetSize 2 = 4 := by
  classical
  apply le_antisymm
  · unfold maxCapSetSize
    exact Finset.sup_le fun S hS => capSet_two_le_four S (Finset.mem_filter.mp hS).2
  · unfold maxCapSetSize
    let C : Finset (F3Vec 2) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
    have hcap : IsCapSet C := by
      intro x hx y hy z hz hnc
      simp only [C, mem_insert, mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl
      all_goals first | exact (hnc ⟨rfl, rfl⟩).elim | decide
    have hcard : C.card = 4 := by decide
    have hle := Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hcap⟩)
    omega

private lemma sunflower_three_le_eight (S : Finset (F2Vec 3)) (hS : IsSunflowerFree S) :
    S.sum weight ≤ 8 := by
  let v0 : F2Vec 3 := ![0, 0, 0]
  let e0 : F2Vec 3 := ![1, 0, 0]
  let e1 : F2Vec 3 := ![0, 1, 0]
  let e2 : F2Vec 3 := ![0, 0, 1]
  let f01 : F2Vec 3 := ![1, 1, 0]
  let f02 : F2Vec 3 := ![1, 0, 1]
  let f12 : F2Vec 3 := ![0, 1, 1]
  let v1 : F2Vec 3 := ![1, 1, 1]
  have hcov : S ⊆ ({v0, e0, e1, e2, f01, f02, f12, v1} : Finset (F2Vec 3)) := by
    intro x _
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx]
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
    rcases zmod2_eq_zero_or_one (x 2) with hx2 | hx2 <;>
      simp [hx0, hx1, hx2, v0, e0, e1, e2, f01, f02, f12, v1]
  have hno_le : ∀ x y : F2Vec 3, x ≠ y → (∀ i : Fin 3, x i = 1 → y i = 1) → ¬ (x ∈ S ∧ y ∈ S) := by
    rintro x y hxy hle ⟨hx, hy⟩
    have hnc : ¬ (x = x ∧ x = y) := fun h => hxy h.2
    obtain ⟨i, hi⟩ := hS x hx x hx y hy hnc
    rcases hi with ⟨h1, _, h0⟩ | ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
    · exact absurd ((hle i h1).symm.trans h0) (by decide)
    · exact absurd (h1.symm.trans h0) (by decide)
    · exact absurd (h0.symm.trans h1) (by decide)
  by_cases hv0 : v0 ∈ S
  · have hSeq : S = {v0} := by
      ext x; constructor
      · intro hx
        by_contra hne
        have hne' : v0 ≠ x := fun h => hne (mem_singleton.mpr h.symm)
        exact hno_le v0 x hne' (fun i h => by fin_cases i <;> simp [v0] at h) ⟨hv0, hx⟩
      · intro hx; rw [mem_singleton.mp hx]; exact hv0
    rw [hSeq, Finset.sum_singleton]
    decide
  · have hno_all3 : ¬ (e0 ∈ S ∧ e1 ∈ S ∧ e2 ∈ S) := by
      rintro ⟨h0, h1, h2⟩
      obtain ⟨i, hi⟩ := hS e0 h0 e1 h1 e2 h2 (by decide)
      fin_cases i <;> simp [e0, e1, e2] at hi
    by_cases he0 : e0 ∈ S
    · have hf01 : f01 ∉ S := fun h => hno_le e0 f01 (by decide) (by decide) ⟨he0, h⟩
      have hf02 : f02 ∉ S := fun h => hno_le e0 f02 (by decide) (by decide) ⟨he0, h⟩
      have hv1 : v1 ∉ S := fun h => hno_le e0 v1 (by decide) (by decide) ⟨he0, h⟩
      by_cases he1 : e1 ∈ S
      · have he2 : e2 ∉ S := fun h => hno_all3 ⟨he0, he1, h⟩
        have hf12 : f12 ∉ S := fun h => hno_le e1 f12 (by decide) (by decide) ⟨he1, h⟩
        have hsub : S ⊆ {e0, e1} := by
          intro x hx
          have hxm := hcov hx
          simp only [mem_insert, mem_singleton] at hxm ⊢
          rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
        exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
      · by_cases he2 : e2 ∈ S
        · have hf12 : f12 ∉ S := fun h => hno_le e2 f12 (by decide) (by decide) ⟨he2, h⟩
          have hsub : S ⊆ {e0, e2} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
        · have hsub : S ⊆ {e0, f12} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
    · by_cases he1 : e1 ∈ S
      · have hf01 : f01 ∉ S := fun h => hno_le e1 f01 (by decide) (by decide) ⟨he1, h⟩
        have hf12 : f12 ∉ S := fun h => hno_le e1 f12 (by decide) (by decide) ⟨he1, h⟩
        have hv1 : v1 ∉ S := fun h => hno_le e1 v1 (by decide) (by decide) ⟨he1, h⟩
        by_cases he2 : e2 ∈ S
        · have hf02 : f02 ∉ S := fun h => hno_le e2 f02 (by decide) (by decide) ⟨he2, h⟩
          have hsub : S ⊆ {e1, e2} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
        · have hsub : S ⊆ {e1, f02} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
      · by_cases he2 : e2 ∈ S
        · have hf02 : f02 ∉ S := fun h => hno_le e2 f02 (by decide) (by decide) ⟨he2, h⟩
          have hf12 : f12 ∉ S := fun h => hno_le e2 f12 (by decide) (by decide) ⟨he2, h⟩
          have hv1 : v1 ∉ S := fun h => hno_le e2 v1 (by decide) (by decide) ⟨he2, h⟩
          have hsub : S ⊆ {e2, f01} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
        · have hsub : S ⊆ {f01, f02, f12, v1} := by
            intro x hx
            have hxm := hcov hx
            simp only [mem_insert, mem_singleton] at hxm ⊢
            rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)

private lemma maxSunflowerWeight_three : maxSunflowerWeight 3 = 8 := by
  classical
  apply le_antisymm
  · unfold maxSunflowerWeight
    exact Finset.sup_le fun S hS => sunflower_three_le_eight S (Finset.mem_filter.mp hS).2
  · unfold maxSunflowerWeight
    let z0 : F2Vec 3 := fun _ => 0
    have hmem : ({z0} : Finset (F2Vec 3)) ∈
        (Finset.univ : Finset (F2Vec 3)).powerset.filter IsSunflowerFree := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy z hz hnc
      rw [mem_singleton.mp hx, mem_singleton.mp hy, mem_singleton.mp hz] at hnc
      exact (hnc ⟨rfl, rfl⟩).elim
    have hle := Finset.le_sup (f := fun S : Finset (F2Vec 3) => S.sum weight) hmem
    have hw : ({z0} : Finset (F2Vec 3)).sum weight = 8 := by decide
    omega

/-- Hypothesis H1: The remaining finite known even cases `n = 4` and `n = 6`. -/
def H1 : Prop :=
  maxSunflowerWeight 5 = 2 * maxCapSetSize 4 ∧ maxSunflowerWeight 7 = 2 * maxCapSetSize 6

/-- Hypothesis H2: The critical frontier case `n = 8`. -/
def H2 : Prop :=
  maxSunflowerWeight 9 = 2 * maxCapSetSize 8

/-- Hypothesis H3: All higher even dimensions `n ≥ 10`. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 10 ≤ n → maxSunflowerWeight (n + 1) = 2 * maxCapSetSize n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236397.main := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨k, rfl⟩ := hn
  match k with
  | 0 =>
    change maxSunflowerWeight 1 = 2 * maxCapSetSize 0
    rw [maxSunflowerWeight_one, maxCapSetSize_zero]
  | 1 =>
    change maxSunflowerWeight 3 = 2 * maxCapSetSize 2
    rw [maxSunflowerWeight_three, maxCapSetSize_two]
  | 2 =>
    rw [show (2 + 2 : ℕ) = 4 by rfl]
    exact h₁.1
  | 3 =>
    rw [show (3 + 3 : ℕ) = 6 by rfl]
    exact h₁.2
  | 4 =>
    rw [show (4 + 4 : ℕ) = 8 by rfl]
    exact h₂
  | k + 5 => exact h₃ (k + 5 + (k + 5)) ⟨k + 5, rfl⟩ (by omega)

end OMA.R_oeis_a236397_R1
