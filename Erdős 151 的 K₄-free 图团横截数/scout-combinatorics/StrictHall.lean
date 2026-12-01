import ForestCertificate
import Mathlib.Combinatorics.Hall.Finite

/-!
# Strict Hall expansion gives a nonmonochromatic coloring

Draft created on 2026-11-30. Current compilation and axiom-audit evidence is
recorded separately by the central runner under topic14/verification/.
The central runner builds standalone modules by source stem in its own overlay.

Public interface: `Erdos151Scout.coloring_of_strict_hall`, with exactly the
Finset hypothesis requested by the parent. No finiteness assumption on the
ambient variable type is necessary. Only the clause family is finite.

The proof uses Mathlib's finite Hall SDR theorem, proves that all dependency
vertices reach an unmatched variable, takes the least escape length, and
calls the existing `forest_coloring`. No new axioms or proof placeholders.
-/

namespace Erdos151Scout

/-- Escape in exactly k dependency steps, ending at an unmatched variable.
The step is allowed to use any point of the owner's clause, including the
owner; shortest length will automatically discard such useless self steps.
-/
private def escapeAt {ι α : Type*} [DecidableEq α]
    (A : Finset α) (r : ι → α) (t : ι → Finset α) : ℕ → α → Prop
  | 0, x => x ∉ A
  | k + 1, x => x ∉ A ∨
      ∃ i : ι, r i = x ∧ ∃ y : α, y ∈ t i ∧ escapeAt A r t k y

/-- Strict Hall expansion of a finite indexed family supplies a finite
parent/rank certificate. This is the combinatorial part of the proof; the
Boolean coloring is provided separately by `forest_coloring`.
-/
theorem rank_parent_of_strict_hall_indexed
    {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ι → Finset α)
    (hstrict : ∀ S : Finset ι, S.Nonempty → S.card < (S.biUnion t).card) :
    ∃ (A : Finset α) (parent : α → α) (rank : α → ℕ),
      (∀ x ∈ A, rank (parent x) < rank x) ∧
      ∀ i : ι, ∃ x ∈ A, x ∈ t i ∧ parent x ∈ t i := by
  classical
  have hhall : ∀ S : Finset ι, S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · exact Nat.le_of_lt (hstrict S hS)
    · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [hzero]
  obtain ⟨r, hrinj, hrmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let A : Finset α := Finset.univ.image r
  have hrA : ∀ i : ι, r i ∈ A := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

  -- A nonempty set of nonescaping owners would contain the union of its
  -- equally numerous owned clauses, contradicting strict Hall expansion.
  have hreach : ∀ x : α, ∃ k : ℕ, escapeAt A r t k x := by
    intro x
    by_contra hx
    let Z : Finset α := A.filter (fun z => ¬ ∃ k : ℕ, escapeAt A r t k z)
    have hbadmem : ∀ z : α,
        (¬ ∃ k : ℕ, escapeAt A r t k z) → z ∈ Z := by
      intro z hz
      have hzA : z ∈ A := by
        by_contra hzA
        exact hz ⟨0, hzA⟩
      exact Finset.mem_filter.mpr ⟨hzA, hz⟩
    have hxZ : x ∈ Z := hbadmem x hx
    let S : Finset ι := Finset.univ.filter (fun i => r i ∈ Z)
    have himage : S.image r = Z := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hi).2
      · intro hz
        have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
        obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hzA
        refine Finset.mem_image.mpr ⟨i, ?_, hiz⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ i, ?_⟩
        rw [hiz]
        exact hz
    have hSnonempty : S.Nonempty := by
      have hximage : x ∈ S.image r := by rw [himage]; exact hxZ
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hximage
      exact ⟨i, hi⟩
    have hcard : S.card = Z.card := by
      calc
        S.card = (S.image r).card :=
          (Finset.card_image_of_injective S hrinj).symm
        _ = Z.card := congrArg Finset.card himage
    have hclosed : S.biUnion t ⊆ Z := by
      intro z hz
      obtain ⟨i, hiS, hzi⟩ := Finset.mem_biUnion.mp hz
      have hriZ : r i ∈ Z := (Finset.mem_filter.mp hiS).2
      have hriBad : ¬ ∃ k : ℕ, escapeAt A r t k (r i) :=
        (Finset.mem_filter.mp hriZ).2
      apply hbadmem z
      rintro ⟨k, hzk⟩
      apply hriBad
      refine ⟨k + 1, ?_⟩
      exact Or.inr ⟨i, rfl, z, hzi, hzk⟩
    have hlt : S.card < (S.biUnion t).card := hstrict S hSnonempty
    have hle : (S.biUnion t).card ≤ Z.card := Finset.card_le_card hclosed
    omega

  let rank : α → ℕ := fun x => Nat.find (hreach x)
  have hparent_exists : ∀ x ∈ A,
      ∃ y : α, (∃ i : ι, r i = x ∧ y ∈ t i) ∧ rank y < rank x := by
    intro x hxA
    have hs : escapeAt A r t (rank x) x := Nat.find_spec (hreach x)
    cases hn : rank x with
    | zero =>
        have hxnot : x ∉ A := by simpa only [hn, escapeAt] using hs
        exact False.elim (hxnot hxA)
    | succ k =>
        have hs' : x ∉ A ∨
            ∃ i : ι, r i = x ∧ ∃ y : α, y ∈ t i ∧ escapeAt A r t k y := by
          simpa only [hn, escapeAt] using hs
        rcases hs' with hxnot | ⟨i, hri, y, hyt, hy⟩
        · exact False.elim (hxnot hxA)
        · have hle : rank y ≤ k := Nat.find_min' (hreach y) hy
          refine ⟨y, ⟨i, hri, hyt⟩, ?_⟩
          omega
  let parent : α → α := fun x =>
    if hx : x ∈ A then Classical.choose (hparent_exists x hx) else x
  have hparent_spec : ∀ x ∈ A,
      (∃ i : ι, r i = x ∧ parent x ∈ t i) ∧ rank (parent x) < rank x := by
    intro x hx
    have hp := Classical.choose_spec (hparent_exists x hx)
    simpa only [parent, dif_pos hx] using hp
  refine ⟨A, parent, rank, ?_, ?_⟩
  · intro x hx
    exact (hparent_spec x hx).2
  · intro i
    refine ⟨r i, hrA i, hrmem i, ?_⟩
    obtain ⟨j, hji, hpj⟩ := (hparent_spec (r i) (hrA i)).1
    have heq : j = i := hrinj hji
    subst j
    exact hpj

/-- A finite indexed family with strict Hall expansion has Property B.
There is no fixed clause-size assumption in this theorem.
-/
theorem coloring_of_strict_hall_indexed
    {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ι → Finset α)
    (hstrict : ∀ S : Finset ι, S.Nonempty → S.card < (S.biUnion t).card) :
    ∃ c : α → Bool, ∀ i : ι, ∃ x ∈ t i, ∃ y ∈ t i, c x ≠ c y := by
  obtain ⟨A, parent, rank, hdecrease, howned⟩ :=
    rank_parent_of_strict_hall_indexed t hstrict
  obtain ⟨c, hc⟩ := forest_coloring A parent rank hdecrease
  refine ⟨c, ?_⟩
  intro i
  obtain ⟨x, hxA, hxt, hpt⟩ := howned i
  exact ⟨x, hxt, parent x, hpt, hc x hxA⟩

/-- Public interface requested by the parent. Strict Hall expansion of every
nonempty subfamily of clauses yields a coloring making each clause contain
two differently colored points. The ambient type α need not be finite.
-/
theorem coloring_of_strict_hall
    {α : Type*} [DecidableEq α] (clauses : Finset (Finset α))
    (hstrict : ∀ S : Finset (Finset α), S ⊆ clauses → S.Nonempty →
      S.card < (S.biUnion id).card) :
    ∃ c : α → Bool, ∀ C ∈ clauses, ∃ x ∈ C, ∃ y ∈ C, c x ≠ c y := by
  classical
  let t : clauses → Finset α := fun i => i.val
  have hindexed : ∀ s : Finset clauses,
      s.Nonempty → s.card < (s.biUnion t).card := by
    intro s hs
    let S : Finset (Finset α) := s.image (fun i : clauses => i.val)
    have hSsub : S ⊆ clauses := by
      intro C hC
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      exact i.property
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨i.val, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    have hcard : S.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hunion : S.biUnion id = s.biUnion t := by
      ext x
      constructor
      · intro hx
        obtain ⟨C, hCS, hxC⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨i, his, hiC⟩ := Finset.mem_image.mp hCS
        apply Finset.mem_biUnion.mpr
        refine ⟨i, his, ?_⟩
        change x ∈ C at hxC
        change x ∈ i.val
        rw [hiC]
        exact hxC
      · intro hx
        obtain ⟨i, his, hxi⟩ := Finset.mem_biUnion.mp hx
        refine Finset.mem_biUnion.mpr ⟨i.val, ?_, hxi⟩
        exact Finset.mem_image.mpr ⟨i, his, rfl⟩
    have h := hstrict S hSsub hSne
    rw [hcard, hunion] at h
    exact h
  obtain ⟨c, hc⟩ := coloring_of_strict_hall_indexed t hindexed
  refine ⟨c, ?_⟩
  intro C hC
  exact hc ⟨C, hC⟩

end Erdos151Scout
