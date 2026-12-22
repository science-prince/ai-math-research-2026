import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace A007030.CubicNine

open Function

/-- A cyclic order through the entire vertex set, in permutation form. -/
def OneOrbit {V : Type*} (p : Equiv.Perm V) : Prop :=
  ∀ x y : V, ∃ k : ℕ, ((p : V → V)^[k]) x = y

/-- The left shore may have arbitrary internal edges. The right shore is
independent; `I i a` is incidence between the mark `i` and vertex `a`. -/
def adj {n : ℕ} (C I : Fin n → Fin n → Prop) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl a, .inl b => C a b
  | .inl a, .inr i => I i a
  | .inr i, .inl a => I i a
  | .inr _, .inr _ => False

private theorem alternates {n : ℕ} (p : Equiv.Perm (Fin n ⊕ Fin n))
    (h : ∀ i j : Fin n, p (.inr i) ≠ .inr j) :
    ∃ l r : Equiv.Perm (Fin n),
      (∀ a, p (.inl a) = .inr (l a)) ∧ (∀ i, p (.inr i) = .inl (r i)) := by
  classical
  have hR : ∀ i : Fin n, ∃ a : Fin n, p (.inr i) = .inl a := by
    intro i
    cases e : p (.inr i) with
    | inl a => exact ⟨a, rfl⟩
    | inr j => exact (h i j e).elim
  let rF : Fin n → Fin n := fun i => Classical.choose (hR i)
  have hr : ∀ i, p (.inr i) = .inl (rF i) := fun i => Classical.choose_spec (hR i)
  have hrI : Injective rF := by
    intro a b hAB
    apply Sum.inr.inj
    apply p.injective
    rw [hr, hr, hAB]
  let r := Equiv.ofBijective rF ⟨hrI, Finite.surjective_of_injective hrI⟩
  have hL : ∀ a : Fin n, ∃ i : Fin n, p (.inl a) = .inr i := by
    intro a
    cases e : p (.inl a) with
    | inl b =>
      obtain ⟨j, hj⟩ := r.surjective b
      have bad := (hr j).trans (congrArg Sum.inl hj)
      have hb := p.injective (e.trans bad.symm)
      cases hb
    | inr i => exact ⟨i, rfl⟩
  let lF : Fin n → Fin n := fun a => Classical.choose (hL a)
  have hl : ∀ a, p (.inl a) = .inr (lF a) := fun a => Classical.choose_spec (hL a)
  have hlI : Injective lF := by
    intro a b hAB
    apply Sum.inl.inj
    apply p.injective
    rw [hl, hl, hAB]
  exact ⟨Equiv.ofBijective lF ⟨hlI, Finite.surjective_of_injective hlI⟩, r, hl, hr⟩

private theorem iterate_even {n : ℕ} {p : Equiv.Perm (Fin n ⊕ Fin n)}
    {l r : Equiv.Perm (Fin n)} (hl : ∀ a, p (.inl a) = .inr (l a))
    (hr : ∀ i, p (.inr i) = .inl (r i)) (a : Fin n) (k : ℕ) :
    ((p : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n))^[2*k]) (.inl a) =
      .inl (((l.trans r : Fin n → Fin n)^[k]) a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2*k by omega, Function.iterate_add_apply, ih]
    change p (p (.inl (((l.trans r : Fin n → Fin n)^[k]) a))) = _
    rw [hl, hr, Function.iterate_succ_apply']
    rfl

private theorem iterate_odd {n : ℕ} {p : Equiv.Perm (Fin n ⊕ Fin n)}
    {l r : Equiv.Perm (Fin n)} (hl : ∀ a, p (.inl a) = .inr (l a))
    (hr : ∀ i, p (.inr i) = .inl (r i)) (a : Fin n) (k : ℕ) :
    ((p : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n))^[2*k+1]) (.inl a) =
      .inr (l (((l.trans r : Fin n → Fin n)^[k]) a)) := by
  rw [Function.iterate_succ_apply', iterate_even hl hr a k]
  exact hl _

/-- Optional deletion of all left-left edges never changes the
existence of a spanning cycle. More precisely, a spanning cycle
exists exactly when a cyclic order on the left can assign one distinct
mark per step, incident to both endpoints. -/
theorem cycle_iff_mark_assignment {n : ℕ} (C I : Fin n → Fin n → Prop) :
    (∃ p : Equiv.Perm (Fin n ⊕ Fin n), OneOrbit p ∧ ∀ v, adj C I v (p v)) ↔
      (∃ q l : Equiv.Perm (Fin n), OneOrbit q ∧
        ∀ a, I (l a) a ∧ I (l a) (q a)) := by
  constructor
  · rintro ⟨p,hO,hA⟩
    have hB : ∀ i j : Fin n, p (.inr i) ≠ .inr j := by
      intro i j h
      simpa [h, adj] using hA (.inr i)
    obtain ⟨l,r,hl,hr⟩ := alternates p hB
    refine ⟨l.trans r, l, ?_, ?_⟩
    · intro a b
      obtain ⟨k,hk⟩ := hO (.inl a) (.inl b)
      have hk' : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
      rcases hk' with he | ho
      · rw [he, iterate_even hl hr] at hk
        exact ⟨k/2, Sum.inl.inj hk⟩
      · rw [ho, iterate_odd hl hr] at hk
        cases hk
    · intro a
      constructor
      · simpa [hl, adj] using hA (.inl a)
      · simpa [hr, adj] using hA (.inr (l a))
  · rintro ⟨q,l,hO,hA⟩
    let r : Equiv.Perm (Fin n) := l.symm.trans q
    let p : Equiv.Perm (Fin n ⊕ Fin n) := (Equiv.sumCongr l r).trans (Equiv.sumComm _ _)
    have hl : ∀ a, p (.inl a) = .inr (l a) := by intro a; rfl
    have hr : ∀ i, p (.inr i) = .inl (r i) := by intro i; rfl
    have hqr : l.trans r = q := by
      ext x; simp [r]
    have reach : ∀ a : Fin n, ∀ y : Fin n ⊕ Fin n,
        ∃ k : ℕ, ((p : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n))^[k]) (.inl a) = y := by
      intro a y
      cases y with
      | inl b =>
        obtain ⟨k,hk⟩ := hO a b
        exact ⟨2*k, by rw [iterate_even hl hr a k,hqr,hk]⟩
      | inr i =>
        obtain ⟨k,hk⟩ := hO a (l.symm i)
        exact ⟨2*k+1, by rw [iterate_odd hl hr a k,hqr,hk]; simp⟩
    refine ⟨p, ?_, ?_⟩
    · intro x y
      cases x with
      | inl a => exact reach a y
      | inr i =>
        obtain ⟨k,hk⟩ := reach (r i) y
        exact ⟨k+1, by rw [Function.iterate_succ_apply, hr]; exact hk⟩
    · intro v
      cases v with
      | inl a =>
        rw [hl]
        exact (hA a).1
      | inr i =>
        rw [hr]
        simpa [adj,r] using (hA (l.symm i)).2

private theorem no_fixed {n : ℕ} (hn : 2 ≤ n) {q : Equiv.Perm (Fin n)}
    (hq : OneOrbit q) (a : Fin n) : q a ≠ a := by
  intro h
  let b : Fin n := ⟨if (a : ℕ) = 0 then 1 else 0, by split <;> omega⟩
  have hab : a ≠ b := by
    intro e
    have ee := congrArg Fin.val e
    change (a : ℕ) = (if (a : ℕ) = 0 then 1 else 0) at ee
    split at ee <;> omega
  obtain ⟨k,hk⟩ := hq a b
  exact hab ((Function.iterate_fixed h k).symm.trans hk)

/-- For triangular marks, the order in the left shore is a genuine
core cycle. The extra projected-edge clause is not assumed. -/
theorem cycle_iff_core_with_marks {n : ℕ} (hn : 3 ≤ n)
    (C I : Fin n → Fin n → Prop)
    (htri : ∀ i a b, a ≠ b → I i a → I i b → C a b) :
    (∃ p : Equiv.Perm (Fin n ⊕ Fin n), OneOrbit p ∧ ∀ v, adj C I v (p v)) ↔
      (∃ q l : Equiv.Perm (Fin n), OneOrbit q ∧
        ∀ a, C a (q a) ∧ I (l a) a ∧ I (l a) (q a)) := by
  rw [cycle_iff_mark_assignment]
  constructor
  · rintro ⟨q,l,hq,h⟩
    exact ⟨q,l,hq,fun a => ⟨htri _ _ _ (Ne.symm (no_fixed (by omega) hq a)) (h a).1 (h a).2,h a⟩⟩
  · rintro ⟨q,l,hq,h⟩
    exact ⟨q,l,hq,fun a => (h a).2⟩

section
open Finset
variable {n m : ℕ}
variable (C : Fin n → Fin n → Prop) (I : Fin m → Fin n → Prop)

def Independent (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ C a b

noncomputable def blockedMarks (s : Finset (Fin n)) : Finset (Fin m) :=
  open Classical in univ.filter (fun i => ∃ a ∈ s, I i a)

private theorem mem_blockedMarks {s : Finset (Fin n)} {i : Fin m} :
    i ∈ blockedMarks I s ↔ ∃ a ∈ s, I i a := by
  classical
  simp [blockedMarks]

/-- The exact check for `α ≤ m` when there are `m` independent
marks: every independent set in the core must block at least its own
cardinality of marks. Quantification is over all core subsets. -/
theorem bound_independence_iff :
    (∀ (s : Finset (Fin n)) (t : Finset (Fin m)),
      Independent C s → (∀ i ∈ t, ∀ a ∈ s, ¬ I i a) → s.card+t.card ≤ m) ↔
    (∀ s : Finset (Fin n), Independent C s → s.card ≤ (blockedMarks I s).card) := by
  classical
  constructor
  · intro h s hs
    let t := (blockedMarks I s)ᶜ
    have ht : ∀ i ∈ t, ∀ a ∈ s, ¬ I i a := by
      intro i hi a ha hIA
      exact (Finset.mem_compl.mp hi) ((mem_blockedMarks I).2 ⟨a,ha,hIA⟩)
    have hst := h s t hs ht
    have hcard : t.card = m-(blockedMarks I s).card := by simp [t,Finset.card_compl]
    have hb : (blockedMarks I s).card ≤ m := by
      simpa using Finset.card_le_univ (blockedMarks I s)
    omega
  · intro h s t hs ht
    have hsub : t ⊆ (blockedMarks I s)ᶜ := by
      intro i hi
      apply Finset.mem_compl.2
      intro hb
      obtain ⟨a,ha,hIA⟩ := (mem_blockedMarks I).1 hb
      exact ht i hi a ha hIA
    have hcard := Finset.card_le_card hsub
    simp [Finset.card_compl] at hcard
    have hsc := h s hs
    have hb : (blockedMarks I s).card ≤ m := by
      simpa using Finset.card_le_univ (blockedMarks I s)
    omega

end

end A007030.CubicNine
