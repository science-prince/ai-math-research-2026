import Mathlib.Data.Finset.Lattice.Fold
import Lean.Elab.Tactic.Omega

/-!
# Coloring a rank-directed forest certificate

Draft created on 2026-11-30. Current compilation and axiom-audit evidence is
recorded separately by the central runner under topic14/verification/.

This file supplies only the certificate-to-coloring implication. The Hall
matching and the construction of the certificate are proved mathematically in
report.md and are NOT claimed to have been formalized here.

The ambient type need not be finite: finiteness of A is enough. In particular
the statements apply to the finite ambient types requested by the parent.

There are no `sorry`, `admit`, or new axioms in the declarations below.
-/

namespace Erdos151Scout

/-- At stage k, color every directed constraint whose source has rank < k.
Sources of rank exactly k are simultaneously recolored at the next stage.
The strict rank decrease guarantees that all their parents keep their colors.
-/
theorem forest_coloring_below
    {α : Type*} (A : Finset α) (parent : α → α) (rank : α → ℕ)
    (hdecrease : ∀ x ∈ A, rank (parent x) < rank x) (k : ℕ) :
    ∃ c : α → Bool,
      ∀ x ∈ A, rank x < k → c x ≠ c (parent x) := by
  classical
  induction k with
  | zero =>
      refine ⟨fun _ => false, ?_⟩
      intro x hx hlt
      omega
  | succ k ih =>
      obtain ⟨old, hold⟩ := ih
      let updated : α → Bool := fun x =>
        if x ∈ A ∧ rank x = k then !(old (parent x)) else old x
      refine ⟨updated, ?_⟩
      intro x hx hlt
      have hparent : rank (parent x) < rank x := hdecrease x hx
      by_cases htop : rank x = k
      · have hp : rank (parent x) ≠ k := by omega
        have hnew : updated x = !(old (parent x)) := by
          simp [updated, hx, htop]
        have hkeep : updated (parent x) = old (parent x) := by
          simp [updated, hp]
        rw [hnew, hkeep]
        cases old (parent x) <;> decide
      · have hxk : rank x < k := by omega
        have hp : rank (parent x) ≠ k := by omega
        have hkeepx : updated x = old x := by
          simp [updated, htop]
        have hkeepp : updated (parent x) = old (parent x) := by
          simp [updated, hp]
        rw [hkeepx, hkeepp]
        exact hold x hx hxk

/-- A finite set of sources with a strictly rank-decreasing parent map has a
Boolean coloring separating every source from its parent.

Only ranks on A are used in the final bound, so no Fintype assumption on α is
needed. Finiteness, Hall matching, and distinct representatives are not part of
the hypotheses beyond the finiteness of A itself.
-/
theorem forest_coloring
    {α : Type*} (A : Finset α) (parent : α → α) (rank : α → ℕ)
    (hdecrease : ∀ x ∈ A, rank (parent x) < rank x) :
    ∃ c : α → Bool, ∀ x ∈ A, c x ≠ c (parent x) := by
  classical
  obtain ⟨c, hc⟩ :=
    forest_coloring_below A parent rank hdecrease (A.sup rank + 1)
  refine ⟨c, ?_⟩
  intro x hx
  apply hc x hx
  have hbound : rank x ≤ A.sup rank := Finset.le_sup (f := rank) hx
  omega

/-- Any finite collection of clauses is nonmonochromatic if every clause
contains a source in A together with its parent.

In the application α is the graph-edge type, clauses are the three-edge sets
of graph triangles, and distinct Hall representatives define A and parent.
The cardinality-three assumption is unnecessary for this implication.
-/
theorem clause_coloring_of_forest
    {α : Type*} (clauses : Finset (Finset α))
    (A : Finset α) (parent : α → α) (rank : α → ℕ)
    (hdecrease : ∀ x ∈ A, rank (parent x) < rank x)
    (howned : ∀ C ∈ clauses, ∃ x ∈ A, x ∈ C ∧ parent x ∈ C) :
    ∃ c : α → Bool,
      ∀ C ∈ clauses, ∃ x ∈ C, ∃ y ∈ C, c x ≠ c y := by
  obtain ⟨c, hc⟩ := forest_coloring A parent rank hdecrease
  refine ⟨c, ?_⟩
  intro C hC
  obtain ⟨x, hxA, hxC, hpC⟩ := howned C hC
  exact ⟨x, hxC, parent x, hpC, hc x hxA⟩

/-- A version with an explicit chosen owner for every clause. The owner map
need not be injective here; consistency is carried by the single parent map.
An injective Hall representative map is one way to build this data.
-/
theorem clause_coloring_of_owned_parent
    {α : Type*} (clauses : Finset (Finset α))
    (A : Finset α) (parent : α → α) (rank : α → ℕ)
    (owner : Finset α → α)
    (hdecrease : ∀ x ∈ A, rank (parent x) < rank x)
    (hownerA : ∀ C ∈ clauses, owner C ∈ A)
    (hownerC : ∀ C ∈ clauses, owner C ∈ C)
    (hparentC : ∀ C ∈ clauses, parent (owner C) ∈ C) :
    ∃ c : α → Bool,
      ∀ C ∈ clauses, ∃ x ∈ C, ∃ y ∈ C, c x ≠ c y := by
  apply clause_coloring_of_forest clauses A parent rank hdecrease
  intro C hC
  exact ⟨owner C, hownerA C hC, hownerC C hC, hparentC C hC⟩

end Erdos151Scout
