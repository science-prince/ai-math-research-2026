import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-! Deterministic verification bundle of the eight local result files.
This file contains partial results only; the universal conjecture is not asserted.
See verification/bundle-inputs.json for the exact source hashes. -/


/- Source: Progress.lean -/
section


/-! Triangle-coloring reductions for Erdős 151. The two comparison lemmas below
are adapted from the public R1 reduction by dk8827, Apache-2.0.
The original universal conjecture is not asserted. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Topic14

theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := by
    change sSup sizes ∈ sizes
    exact hnonempty.csSup_mem hfinite
  exact hmem F hF

theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩

/-- If deleting `B` removes all monochromatic triangles, its size bounds
the additive error in the exact Erdős 151 inequality. This is a sufficient
condition, not an assertion that such a small set always exists. -/
theorem transversal_of_defective_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (c : Fin n → Fin n → Bool)
    (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, x ∉ B → y ∉ B → z ∉ B →
      G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n + B.card := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ x ∉ B ∧ y ∉ B ∧
      (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1,
      h.2.2.2.elim (fun h => Or.inl ((hs _ _).trans h))
        (fun h => Or.inr (fun ⟨w, hw, hw'⟩ => h ⟨w, hw', hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.2.1 hxy.2.2.1 hxz.2.2.1 hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.2.2.resolve_right (fun h => h ⟨z, hxz.1, hyz.1⟩),
        hxz.2.2.2.resolve_right (fun h => h ⟨y, hxy.1, hyz.1.symm⟩),
        hyz.2.2.2.resolve_right (fun h => h ⟨x, hxy.1.symm, hxz.1.symm⟩)⟩
  obtain ⟨I, hI⟩ := H_attained F hF
  let J := I \ B
  have hhit : G.IsCliqueTransversal Jᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ J := by simpa using h x hx
    have hIin {x : Fin n} (hx : x ∈ t) : x ∈ I := (mem_sdiff.mp (hIn hx)).1
    have hBout {x : Fin n} (hx : x ∈ t) : x ∉ B := (mem_sdiff.mp (hIn hx)).2
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIin hx) (hIin hy) hxy.ne
          ⟨hxy, hBout hx, hBout hy, Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u, hu, huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy, huC⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z (hBout hx) (hBout hy) (hBout hz) hxy hxz hyz false
        ⟨hNo hx hy hxy, hNo hx hz hxz, hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x, y, hxy, htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w, hwx, hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIin hx) (hIin hy) hxy
      ⟨hAdj, hBout hx, hBout hy, Or.inr hN⟩
  have hbound : G.cliqueTransversalNumber ≤ Jᶜ.card :=
    csInf_le' ⟨Jᶜ, hhit, rfl⟩
  have hJcard : J.card + B.card ≥ I.card := by
    have hsplit := card_sdiff_add_card_inter I B
    have hsub : (I ∩ B).card ≤ B.card := card_le_card inter_subset_right
    dsimp [J]
    omega
  have hHle : Erdos151.H n ≤ n := by
    simpa [hI.card_eq] using card_le_univ I
  have hJle : J.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ J
  rw [card_compl, Fintype.card_fin] at hbound
  rw [hI.card_eq] at hJcard
  omega

/-- The usual Ramsey coloring of the five color classes. -/
def pentagonColor (x y : Fin 5) : Bool :=
  decide ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)

private theorem pentagon_symmetric :
    ∀ x y : Fin 5, pentagonColor x y = pentagonColor y x := by
  decide +kernel

private theorem pentagon_no_mono :
    ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      ∀ b : Bool, ¬ (pentagonColor x y = b ∧ pentagonColor x z = b ∧
        pentagonColor y z = b) := by
  decide +kernel

/-- The full original inequality holds for any graph with a proper coloring
in five colors. This familiar sufficient condition does not require K₄-freeness. -/
theorem transversal_of_five_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hcolor : G.Colorable 5) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨f⟩ := hcolor
  apply transversal_of_edge_coloring G (fun x y => pentagonColor (f x) (f y))
    (fun x y => pentagon_symmetric (f x) (f y))
  intro x y z hxy hxz hyz
  exact pentagon_no_mono (f x) (f y) (f z)
    (f.valid hxy) (f.valid hxz) (f.valid hyz)

/-- A partial five-coloring with `B` as the exceptional set has an explicit
additive cost in the original Ramsey-threshold bound. -/
theorem transversal_of_five_colorable_off_set {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (f : Fin n → Fin 5)
    (hproper : ∀ x y, x ∉ B → y ∉ B → G.Adj x y → f x ≠ f y) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n + B.card := by
  apply transversal_of_defective_edge_coloring G B
    (fun x y => pentagonColor (f x) (f y))
    (fun x y => pentagon_symmetric (f x) (f y))
  intro x y z hx hy hz hxy hxz hyz
  exact pentagon_no_mono (f x) (f y) (f z)
    (hproper x y hx hy hxy) (hproper x z hx hz hxz) (hproper y z hy hz hyz)

/-- A counterexample to the original statement cannot be five-colorable. -/
theorem counterexample_not_five_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ¬ G.Colorable 5 := fun h => hfail (transversal_of_five_colorable G h)

end Erdos151Topic14



end


/- Source: scout-combinatorics/ForestCertificate.lean -/
section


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


end


/- Source: ForestToTransversal.lean -/
section


/-!
A rank-directed certificate on actual unordered graph edges gives the exact
Erdős 151 bound. Constructing such a certificate from the subcubic Hall
condition is a separate, written argument in scout-combinatorics/report.md;
the hypotheses below are explicit data, not asserted for arbitrary graphs.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Topic14

/-- An acyclic choice of two differently colored edges in each triangle
suffices for the original bound, with no K₄-freeness assumption needed. -/
theorem transversal_of_triangle_forest_certificate {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n)))
    (parent : Sym2 (Fin n) → Sym2 (Fin n)) (rank : Sym2 (Fin n) → ℕ)
    (hdecrease : ∀ e ∈ A, rank (parent e) < rank e)
    (howned : ∀ x y z : Fin n, G.Adj x y → G.Adj x z → G.Adj y z →
      ∃ e ∈ A, e ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))) ∧
        parent e ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n)))) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨q, hq⟩ := Erdos151Scout.forest_coloring A parent rank hdecrease
  apply transversal_of_edge_coloring G (fun x y => q s(x, y))
    (fun x y => congrArg q (Sym2.eq_swap))
  intro x y z hxy hxz hyz b hmono
  obtain ⟨e, heA, he, hp⟩ := howned x y z hxy hxz hyz
  have hsame : ∀ f ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))),
      q f = b := by
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact hmono.1
    · exact hmono.2.1
    · exact hmono.2.2
  exact hq e heA ((hsame e he).trans (hsame (parent e) hp).symm)

end Erdos151Topic14


end


/- Source: scout-combinatorics/StrictHall.lean -/
section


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


end


/- Source: StrictHallToTransversal.lean -/
section


/-!
An explicit Hall surplus condition on the triangle incidence hypergraph
implies the exact Erdős 151 inequality. The surplus condition is a sufficient
condition; it is not asserted for every K₄-free graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Topic14

/-- Each graph triangle contributes its three unordered edges as a clause. -/
noncomputable def triangleClauses {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).image
    (fun t => {s(t.1, t.2.1), s(t.1, t.2.2), s(t.2.1, t.2.2)})

theorem triangleClause_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (x y z : Fin n) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))) ∈ triangleClauses G := by
  classical
  apply mem_image.mpr
  exact ⟨(x, y, z), mem_filter.mpr ⟨mem_univ _, hxy, hxz, hyz⟩, rfl⟩

/-- Every nonempty family of triangles has more participating graph edges
than triangles. This explicit finite hypothesis suffices for the root bound. -/
theorem transversal_of_triangle_strict_hall {n : ℕ} (G : SimpleGraph (Fin n))
    (hstrict : ∀ S : Finset (Finset (Sym2 (Fin n))),
      S ⊆ triangleClauses G → S.Nonempty → S.card < (S.biUnion id).card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  obtain ⟨q, hq⟩ := Erdos151Scout.coloring_of_strict_hall (triangleClauses G) hstrict
  apply transversal_of_edge_coloring G (fun x y => q s(x, y))
    (fun x y => congrArg q Sym2.eq_swap)
  intro x y z hxy hxz hyz b hmono
  obtain ⟨e, he, f, hf, hne⟩ := hq _ (triangleClause_mem G x y z hxy hxz hyz)
  have hsame : ∀ a ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))),
      q a = b := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hmono.1
    · exact hmono.2.1
    · exact hmono.2.2
  exact hne ((hsame e he).trans (hsame f hf).symm)

end Erdos151Topic14


end


/- Source: scout-obstruction/Witness.lean -/
section


/-!
# A ten-edge, eight-vertex obstruction to Bool adaptability

The graph and mask 361 are copied as explicit data from the first minimal
graph (`G?Ce^_`) in `topic14/scout-local/classification.json`.  That exploratory
classification is not an assumption of any theorem here.  In particular this
file proves neither completeness of that classification nor a minimum edge
count among all eight-vertex graphs.  It imports no topic12 or scout-local file.

There are four internally disjoint paths from 6 to 7, of lengths 2, 2, 3, 3.
Their edge colours exclude the four possible pairs of colours at 6 and 7.
The formal obstruction below directly eliminates the eight Bool variables.

For each single-edge deletion an explicit near-bipartite vertex colouring has
at most one monochromatic edge.  The elementary global-colour-swap argument
then proves adaptability for every symmetric Bool edge colouring.  Thus every
proper spanning subgraph is adaptable, not just extendable for the fixed mask.

The cone on `Fin 9`, with vertex 8 as hub, is K4-free and has a clique
transversal of size one.  This is a local extension obstruction, not a claimed
counterexample to Erdős 151.

Finite checks use `decide +kernel`.  Compilation is reserved to the central
runner; this source is not itself a record of a successful kernel check.
-/

namespace Erdos151SparseEight

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Edge order used for mask 361, least-significant bit first. -/
def edgeOrder : Fin 10 → Fin 8 × Fin 8 :=
  ![(3, 4), (2, 5), (0, 6), (1, 6), (4, 6),
    (5, 6), (0, 7), (1, 7), (2, 7), (3, 7)]

/-- An explicit unordered edge table; no dependence on an external graph file. -/
def edgeTable : Finset (Sym2 (Fin 8)) :=
  {s(3, 4), s(2, 5), s(0, 6), s(1, 6), s(4, 6),
   s(5, 6), s(0, 7), s(1, 7), s(2, 7), s(3, 7)}

def graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))

instance : DecidableRel graph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))).Adj)

theorem edgeTable_spec :
    ∀ u v : Fin 8, s(u, v) ∈ edgeTable ↔ graph.Adj u v := by
  decide +kernel

/-- Every table edge has an index in the stated mask order. -/
theorem edgeTable_index :
    ∀ e : Sym2 (Fin 8), e ∈ edgeTable →
      ∃ i : Fin 10, e = s((edgeOrder i).1, (edgeOrder i).2) := by
  decide +kernel

/-- The table describes exactly the actual unordered graph edges. -/
theorem edgeFinset_eq : graph.edgeFinset = edgeTable := by
  ext e
  obtain ⟨u, v⟩ := e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (edgeTable_spec u v).symm

theorem graph_has_ten_edges : graph.edgeFinset.card = 10 := by
  rw [edgeFinset_eq]
  decide +kernel

private theorem no_triangle :
    ∀ u v w : Fin 8, ¬(graph.Adj u v ∧ graph.Adj u w ∧ graph.Adj v w) := by
  decide +kernel

/-- Triangle-freeness in the standard SimpleGraph predicate. -/
theorem graph_cliqueFree_three : graph.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact no_triangle u v w ⟨huv, huw, hvw⟩

/-- The five true-coloured unordered edges of mask 361. -/
def trueEdges : Finset (Sym2 (Fin 8)) :=
  {s(3, 4), s(1, 6), s(5, 6), s(0, 7), s(2, 7)}

/-- A total symmetric Bool table, false on all unlisted pairs, including loops. -/
def c (x y : Fin 8) : Bool := decide (s(x, y) ∈ trueEdges)

theorem c_symmetric : ∀ x y : Fin 8, c x y = c y x := by
  decide +kernel

theorem c_mask361 :
    ∀ i : Fin 10, c (edgeOrder i).1 (edgeOrder i).2 = (361 : ℕ).testBit i.val := by
  decide +kernel

/-- The exact local extension condition. -/
def Extends (L : SimpleGraph (Fin 8)) (col : Fin 8 → Fin 8 → Bool)
    (d : Fin 8 → Bool) : Prop :=
  ∀ x y, L.Adj x y → ¬(d x = col x y ∧ d y = col x y)

/-- Adaptability quantifies over every symmetric Bool edge-colour table. -/
def BoolAdaptable (L : SimpleGraph (Fin 8)) : Prop :=
  ∀ col : Fin 8 → Fin 8 → Bool, (∀ x y, col x y = col y x) →
    ∃ d : Fin 8 → Bool, Extends L col d

/-- Ten endpoint conflicts, in precisely `edgeOrder` order. -/
def Conflict (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Prop :=
  (b3 = true  ∧ b4 = true)  ∨ (b2 = false ∧ b5 = false) ∨
  (b0 = false ∧ b6 = false) ∨ (b1 = true  ∧ b6 = true)  ∨
  (b4 = false ∧ b6 = false) ∨ (b5 = true  ∧ b6 = true)  ∨
  (b0 = true  ∧ b7 = true)  ∨ (b1 = false ∧ b7 = false) ∨
  (b2 = true  ∧ b7 = true)  ∨ (b3 = false ∧ b7 = false)

instance (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Decidable (Conflict b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold Conflict
  infer_instance

/-- Direct elimination of all eight Bool vertex values, with kernel evaluation
only at the resulting closed leaves. -/
theorem eight_bool_conflict (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Conflict b0 b1 b2 b3 b4 b5 b6 b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide +kernel

/-- Every Bool vertex assignment has an actual graph edge with both endpoints
equal to that edge's prescribed colour. -/
theorem every_vertex_coloring_bad (d : Fin 8 → Bool) :
    ∃ x y : Fin 8, graph.Adj x y ∧ d x = c x y ∧ d y = c x y := by
  have h := eight_bool_conflict (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)
  unfold Conflict at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨3, 4, by decide +kernel, h⟩
  · exact ⟨2, 5, by decide +kernel, h⟩
  · exact ⟨0, 6, by decide +kernel, h⟩
  · exact ⟨1, 6, by decide +kernel, h⟩
  · exact ⟨4, 6, by decide +kernel, h⟩
  · exact ⟨5, 6, by decide +kernel, h⟩
  · exact ⟨0, 7, by decide +kernel, h⟩
  · exact ⟨1, 7, by decide +kernel, h⟩
  · exact ⟨2, 7, by decide +kernel, h⟩
  · exact ⟨3, 7, by decide +kernel, h⟩

theorem no_extension : ¬∃ d : Fin 8 → Bool, Extends graph c d := by
  rintro ⟨d, hd⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := every_vertex_coloring_bad d
  exact hd x y hxy ⟨hx, hy⟩

theorem graph_not_boolAdaptable : ¬BoolAdaptable graph := by
  intro h
  exact no_extension (h c c_symmetric)

/-- In particular, a universal triangle-free eight-link extension lemma fails. -/
theorem not_every_triangleFree_eight_adaptable :
    ¬(∀ L : SimpleGraph (Fin 8), L.CliqueFree 3 → BoolAdaptable L) := by
  intro h
  exact graph_not_boolAdaptable (h graph graph_cliqueFree_three)

/-- Delete edge `i` in the explicit ten-edge order. -/
def edgeDeleted (i : Fin 10) : SimpleGraph (Fin 8) :=
  graph.deleteEdges ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))

instance (i : Fin 10) : DecidableRel (edgeDeleted i).Adj :=
  inferInstanceAs (DecidableRel
    (graph.deleteEdges
      ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))).Adj)

/-- Vertex masks for direct extensions of the fixed mask after each deletion. -/
def deletionMasks : Fin 10 → ℕ := ![31, 192, 176, 78, 15, 224, 177, 76, 196, 23]

def deletionColor (i : Fin 10) (v : Fin 8) : Bool := (deletionMasks i).testBit v.val

theorem deletionColor_valid :
    ∀ (i : Fin 10) (x y : Fin 8), (edgeDeleted i).Adj x y →
      ¬(deletionColor i x = c x y ∧ deletionColor i y = c x y) := by
  decide +kernel

theorem every_edge_deletion_extends (i : Fin 10) :
    ∃ d : Fin 8 → Bool, Extends (edgeDeleted i) c d :=
  ⟨deletionColor i, deletionColor_valid i⟩

/-- Vertex masks with at most one monochromatic surviving edge. -/
def nearMasks : Fin 10 → ℕ := ![31, 47, 77, 78, 15, 15, 76, 76, 43, 23]

def nearColor (i : Fin 10) (v : Fin 8) : Bool := (nearMasks i).testBit v.val

/-- Index of the only possible monochromatic edge for each near-colouring. -/
def exceptionIndex : Fin 10 → Fin 10 := ![5, 4, 7, 6, 5, 4, 7, 6, 4, 5]

theorem nearColor_spec :
    ∀ (i : Fin 10) (x y : Fin 8), (edgeDeleted i).Adj x y →
      nearColor i x = nearColor i y →
      s(x, y) = s((edgeOrder (exceptionIndex i)).1,
                    (edgeOrder (exceptionIndex i)).2) := by
  decide +kernel

/-- A colouring with at most one monochromatic unordered edge implies
adaptability.  This is the global Bool-swap argument, not a finite search. -/
theorem adaptable_of_nearColor (L : SimpleGraph (Fin 8)) (b : Fin 8 → Bool)
    (hb : ∀ x y u v : Fin 8, L.Adj x y → L.Adj u v →
      b x = b y → b u = b v → s(x, y) = s(u, v)) : BoolAdaptable L := by
  intro col hc
  by_cases hW : ∃ u v : Fin 8, L.Adj u v ∧ b u = b v ∧ b u = col u v
  · obtain ⟨u, v, huv, hcuv, hcu⟩ := hW
    refine ⟨fun z => !b z, ?_⟩
    rintro x y hxy ⟨h1, h2⟩
    have hxy' : b x = b y := Bool.not_inj (h1.trans h2.symm)
    rcases Sym2.eq_iff.mp (hb x y u v hxy huv hxy' hcuv) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hcu] at h1
      exact (Bool.not_eq_self _).mp h1
    · rw [hc, ← hcu, hcuv] at h1
      exact (Bool.not_eq_self _).mp h1
  · refine ⟨b, ?_⟩
    rintro x y hxy ⟨h1, h2⟩
    exact hW ⟨x, y, hxy, h1.trans h2.symm, h1⟩

/-- Strong deletion minimality: every single-edge deletion works for every
symmetric Bool edge colouring, not merely for mask 361. -/
theorem every_edge_deletion_adaptable (i : Fin 10) : BoolAdaptable (edgeDeleted i) := by
  apply adaptable_of_nearColor (edgeDeleted i) (nearColor i)
  intro x y u v hxy huv hxy' huv'
  exact (nearColor_spec i x y hxy hxy').trans (nearColor_spec i u v huv huv').symm

theorem boolAdaptable_mono {H L : SimpleGraph (Fin 8)} (hHL : H ≤ L)
    (hL : BoolAdaptable L) : BoolAdaptable H := by
  intro col hc
  obtain ⟨d, hd⟩ := hL col hc
  exact ⟨d, fun x y hxy => hd x y (hHL hxy)⟩

/-- Every proper spanning subgraph is adaptable.  No catalogue completeness
or global minimum-edge assertion is used. -/
theorem every_proper_subgraph_adaptable (H : SimpleGraph (Fin 8))
    (hH : H < graph) : BoolAdaptable H := by
  classical
  have hle : H ≤ graph := le_of_lt hH
  have hmissing : ∃ u v : Fin 8, graph.Adj u v ∧ ¬H.Adj u v := by
    by_contra hmissing
    apply not_le_of_gt hH
    intro u v huv
    by_contra hnot
    exact hmissing ⟨u, v, huv, hnot⟩
  obtain ⟨u, v, huv, hnot⟩ := hmissing
  obtain ⟨i, hi⟩ := edgeTable_index s(u, v) ((edgeTable_spec u v).mpr huv)
  have hsub : H ≤ edgeDeleted i := by
    intro x y hxy
    change (graph.deleteEdges
      ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))).Adj x y
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hle hxy, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    exact hnot ((H.adj_congr_of_sym2 (heq.trans hi.symm)).mp hxy)
  exact boolAdaptable_mono hsub (every_edge_deletion_adaptable i)

theorem edge_minimal_nonadaptable :
    ¬BoolAdaptable graph ∧
      ∀ H : SimpleGraph (Fin 8), H < graph → BoolAdaptable H :=
  ⟨graph_not_boolAdaptable, every_proper_subgraph_adaptable⟩

/-- The sparse link together with its eight hub edges, on vertices 0,...,8. -/
def coneEdgeTable : Finset (Sym2 (Fin 9)) :=
  {s(3, 4), s(2, 5), s(0, 6), s(1, 6), s(4, 6),
   s(5, 6), s(0, 7), s(1, 7), s(2, 7), s(3, 7),
   s(0, 8), s(1, 8), s(2, 8), s(3, 8),
   s(4, 8), s(5, 8), s(6, 8), s(7, 8)}

def cone : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet (coneEdgeTable : Set (Sym2 (Fin 9)))

instance : DecidableRel cone.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (coneEdgeTable : Set (Sym2 (Fin 9)))).Adj)

def linkVertex (v : Fin 8) : Fin 9 := ⟨v.val, lt_trans v.isLt (by decide : 8 < 9)⟩

/-- The induced link on vertices 0,...,7 is exactly the obstruction graph. -/
theorem cone_link :
    ∀ u v : Fin 8, cone.Adj (linkVertex u) (linkVertex v) ↔ graph.Adj u v := by
  decide +kernel

theorem cone_hub_adj : ∀ v : Fin 9, cone.Adj 8 v ↔ v ≠ 8 := by
  decide +kernel

private theorem cone_no_four : ∀ t : Finset (Fin 9), ¬cone.IsNClique 4 t := by
  decide +kernel

theorem cone_cliqueFree_four : cone.CliqueFree 4 := cone_no_four

/-- Every maximal clique contains the universal hub, including singleton
maximal cliques if there were any. -/
theorem cone_hub_mem_of_maximal {s : Finset (Fin 9)}
    (hs : Maximal (fun t : Finset (Fin 9) => cone.IsClique (t : Set (Fin 9))) s) :
    (8 : Fin 9) ∈ s := by
  have hins : cone.IsClique ((insert 8 s : Finset (Fin 9)) : Set (Fin 9)) := by
    rw [Finset.coe_insert]
    apply hs.1.insert
    intro b _ hne
    exact (cone_hub_adj b).mpr hne.symm
  have hsub : insert 8 s ⊆ s := hs.2 hins (Finset.subset_insert 8 s)
  exact hsub (Finset.mem_insert_self 8 s)

theorem cone_hub_transversal : cone.IsCliqueTransversal {(8 : Fin 9)} := by
  intro s hs
  exact ⟨8, cone_hub_mem_of_maximal hs.1, by simp⟩

/-- The cone has a clique transversal of size at most one in the standard
FormalConjecturesForMathlib definition. -/
theorem cone_cliqueTransversalNumber_le_one : cone.cliqueTransversalNumber ≤ 1 := by
  unfold SimpleGraph.cliqueTransversalNumber
  exact csInf_le' ⟨{(8 : Fin 9)}, cone_hub_transversal, by simp⟩

/-- Main local obstruction and its harmless cone, bundled for audit. -/
theorem sparse_obstruction_certificate :
    Fintype.card (Fin 8) = 8 ∧ graph.edgeFinset.card = 10 ∧ graph.CliqueFree 3 ∧
      (∀ x y : Fin 8, c x y = c y x) ∧
      (¬∃ d : Fin 8 → Bool, Extends graph c d) ∧
      (∀ H : SimpleGraph (Fin 8), H < graph → BoolAdaptable H) ∧
      cone.CliqueFree 4 ∧ cone.cliqueTransversalNumber ≤ 1 :=
  ⟨rfl, graph_has_ten_edges, graph_cliqueFree_three, c_symmetric, no_extension,
    every_proper_subgraph_adaptable, cone_cliqueFree_four,
    cone_cliqueTransversalNumber_le_one⟩

end Erdos151SparseEight


end


/- Source: scout-obstruction/Paley17.lean -/
section


/-!
# The standard Paley graph on seventeen vertices

This is the concrete graph and edge colouring in section 5 of
`topic14/scout-literature/report.md`.  It is a known example, with no novelty
claim or new numerical search.  All definitions are copied explicitly here;
neither the report nor `Witness.lean` is a Lean dependency.

Vertices are `Fin 17`, with arithmetic modulo 17.  The allowed differences are
`{1,2,4,8,9,13,15,16} = {±1,±2,±4,±8}`.  An edge is red precisely for
differences `{1,4,13,16} = {±1,±4}`; its remaining differences `{±2,±8}` are
blue.  The red difference set is sum-free modulo 17 and the blue set is its
image under multiplication by 2.  `edgeColor_no_mono` certifies the resulting
absence of monochromatic triangles directly on vertex triples.

Every neighbourhood is explicitly enumerated by a `Fin 8` injection, in the
order `v + [1,2,4,8,16,15,13,9]`.  Its adjacency table is exactly the Wagner
graph `C8` with opposite chords.  Its triangle-freeness rules out a four-clique
in the seventeen-vertex graph.  This avoids enumerating all finite subsets of
`Fin 17` and avoids a closed seventeen-to-the-fourth vertex enumeration.

The exact Erdős 151 inequality is obtained solely from the established
`Erdos151Topic14.transversal_of_edge_coloring` theorem imported from `Progress`.
Multiplication by 3 exchanges adjacency and nonadjacency on distinct
vertices.  This also proves that every independent set has size at most 3,
so five independent colour classes cannot cover seventeen vertices.

Only the central runner is to compile this source.  The presence of closed
`decide +kernel` proofs below is not a successful central verification verdict.
-/

namespace Erdos151Paley17

open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Quadratic residues modulo 17, written as the eight signed powers of two. -/
def differences : Finset (Fin 17) := {1, 2, 4, 8, 9, 13, 15, 16}

def differenceAdj (x y : Fin 17) : Prop := y - x ∈ differences

instance : DecidableRel differenceAdj :=
  fun x y => inferInstanceAs (Decidable (y - x ∈ differences))

private theorem differenceAdj_symm :
    ∀ x y : Fin 17, differenceAdj x y → differenceAdj y x := by
  decide +kernel

private theorem differenceAdj_irrefl : ∀ x : Fin 17, ¬differenceAdj x x := by
  decide +kernel

/-- The actual seventeen-vertex simple graph, not merely an adjacency array. -/
def graph : SimpleGraph (Fin 17) where
  Adj := differenceAdj
  symm := ⟨differenceAdj_symm⟩
  loopless := ⟨differenceAdj_irrefl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel differenceAdj)

theorem graph_adj_iff (x y : Fin 17) : graph.Adj x y ↔ y - x ∈ differences := Iff.rfl

/-- Every vertex has degree eight in Mathlib's graph degree definition. -/
theorem degree_eight : ∀ v : Fin 17, graph.degree v = 8 := by
  decide +kernel

/-- Cyclic order of the eight neighbours of zero. -/
def neighborOrder : Fin 8 → Fin 17 := ![1, 2, 4, 8, 16, 15, 13, 9]

def linkVertex (v : Fin 17) (i : Fin 8) : Fin 17 := v + neighborOrder i

theorem linkVertex_injective : ∀ v : Fin 17, Function.Injective (linkVertex v) := by
  decide +kernel

/-- The eight indexed vertices are precisely the neighbours, with no extras. -/
theorem neighbor_iff :
    ∀ v w : Fin 17, graph.Adj v w ↔ ∃ i : Fin 8, linkVertex v i = w := by
  decide +kernel

/-- The standard Wagner graph: the eight-cycle plus four opposite chords. -/
def wagnerEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(0, 7),
   s(0, 4), s(1, 5), s(2, 6), s(3, 7)}

def wagner : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (wagnerEdges : Set (Sym2 (Fin 8)))

instance : DecidableRel wagner.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (wagnerEdges : Set (Sym2 (Fin 8)))).Adj)

/-- Every vertex link is exactly Wagner, under the complete injective indexing. -/
theorem link_adj_iff :
    ∀ (v : Fin 17) (i j : Fin 8),
      graph.Adj (linkVertex v i) (linkVertex v j) ↔ wagner.Adj i j := by
  decide +kernel

private theorem wagner_no_triangle :
    ∀ i j k : Fin 8, ¬(wagner.Adj i j ∧ wagner.Adj i k ∧ wagner.Adj j k) := by
  decide +kernel

theorem wagner_cliqueFree_three : wagner.CliqueFree 3 := by
  intro t ht
  obtain ⟨i, j, k, hij, hik, hjk, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact wagner_no_triangle i j k ⟨hij, hik, hjk⟩

/-- A putative four-clique gives a triangle in one of the certified links. -/
theorem no_four (x y z w : Fin 17) :
    ¬(graph.Adj x y ∧ graph.Adj x z ∧ graph.Adj x w ∧
      graph.Adj y z ∧ graph.Adj y w ∧ graph.Adj z w) := by
  rintro ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
  obtain ⟨i, rfl⟩ := (neighbor_iff x y).mp hxy
  obtain ⟨j, rfl⟩ := (neighbor_iff x z).mp hxz
  obtain ⟨k, rfl⟩ := (neighbor_iff x w).mp hxw
  exact wagner_no_triangle i j k
    ⟨(link_adj_iff x i j).mp hyz, (link_adj_iff x i k).mp hyw,
      (link_adj_iff x j k).mp hzw⟩

/-- Standard K4-freeness, obtained without finite-subset enumeration. -/
theorem graph_cliqueFree_four : graph.CliqueFree 4 := by
  intro t ht
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ :=
    Finset.card_eq_four.mp ht.card_eq
  exact no_four x y z w
    ⟨ht.isClique (by simp) (by simp) hxy,
      ht.isClique (by simp) (by simp) hxz,
      ht.isClique (by simp) (by simp) hxw,
      ht.isClique (by simp) (by simp) hyz,
      ht.isClique (by simp) (by simp) hyw,
      ht.isClique (by simp) (by simp) hzw⟩

/-- Red differences: plus or minus 1 and plus or minus 4. -/
def redDifferences : Finset (Fin 17) := {1, 4, 13, 16}

/-- Blue differences: plus or minus 2 and plus or minus 8. -/
def blueDifferences : Finset (Fin 17) := {2, 8, 9, 15}

/-- True denotes red.  Nonedges have color false, whose values are immaterial. -/
def edgeColor (x y : Fin 17) : Bool := decide (y - x ∈ redDifferences)

theorem edgeColor_symmetric : ∀ x y : Fin 17, edgeColor x y = edgeColor y x := by
  decide +kernel

theorem edgeColor_red_iff :
    ∀ x y : Fin 17, edgeColor x y = true ↔ y - x ∈ redDifferences := by
  decide +kernel

theorem edgeColor_blue_iff :
    ∀ x y : Fin 17, graph.Adj x y →
      (edgeColor x y = false ↔ y - x ∈ blueDifferences) := by
  decide +kernel

/-- The prescribed red/blue edge colouring has no monochromatic triangle.
The closed check ranges over triples of seventeen vertices and one Bool. -/
theorem edgeColor_no_mono :
    ∀ x y z : Fin 17, graph.Adj x y → graph.Adj x z → graph.Adj y z →
      ∀ b : Bool, ¬(edgeColor x y = b ∧ edgeColor x z = b ∧ edgeColor y z = b) := by
  decide +kernel

/-- The exact original inequality, specialized to this explicit graph.
No theorem asserting the universal open conjecture is used. -/
theorem exact_root_inequality :
    graph.cliqueTransversalNumber ≤ 17 - Erdos151.H 17 :=
  Erdos151Topic14.transversal_of_edge_coloring graph edgeColor
    edgeColor_symmetric edgeColor_no_mono

/-- The whole vertex set already violates the seven-degree deletion condition. -/
theorem not_seven_degree_elimination :
    ¬(∀ S : Finset (Fin 17), S.Nonempty →
      ∃ v ∈ S, (S.filter (graph.Adj v)).card ≤ 7) := by
  intro h
  obtain ⟨v, _, hv⟩ := h Finset.univ ⟨0, Finset.mem_univ 0⟩
  have hcount : ∀ x : Fin 17, (Finset.univ.filter (graph.Adj x)).card = 8 := by
    decide +kernel
  rw [hcount v] at hv
  omega

/-- Multiplication by the nonresidue 3 exchanges edges and nonedges. -/
theorem multiply_three_adj_iff :
    ∀ x y : Fin 17, graph.Adj (3 * x) (3 * y) ↔ x ≠ y ∧ ¬graph.Adj x y := by
  decide +kernel

/-- Every independent set has at most three vertices, using the explicit
self-complementation map and the proved K4 exclusion. -/
theorem independent_card_le_three (s : Finset (Fin 17))
    (hs : graph.IsIndepSet (s : Set (Fin 17))) : s.card ≤ 3 := by
  by_contra! hlarge
  obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card from by omega)
  have hadj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → graph.Adj (3 * u) (3 * v) := by
    intro u hu v hv hne
    exact (multiply_three_adj_iff u v).mpr ⟨hne, hs (hts hu) (hts hv) hne⟩
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ :=
    Finset.card_eq_four.mp ht4
  exact no_four (3 * x) (3 * y) (3 * z) (3 * w)
    ⟨hadj x (by simp) y (by simp) hxy,
      hadj x (by simp) z (by simp) hxz,
      hadj x (by simp) w (by simp) hxw,
      hadj y (by simp) z (by simp) hyz,
      hadj y (by simp) w (by simp) hyw,
      hadj z (by simp) w (by simp) hzw⟩

/-- Five color classes contain at most fifteen vertices, so the graph lies
outside the five-colorability sufficient condition. -/
theorem not_five_colorable : ¬graph.Colorable 5 := by
  rintro ⟨f⟩
  let fiber (b : Fin 5) : Finset (Fin 17) := Finset.univ.filter (fun v => f v = b)
  have hsmall : ∀ b : Fin 5, (fiber b).card ≤ 3 := by
    intro b
    apply independent_card_le_three
    intro x hx y hy _ hxy
    have hx' : f x = b := (Finset.mem_filter.mp hx).2
    have hy' : f y = b := (Finset.mem_filter.mp hy).2
    exact f.valid hxy (hx'.trans hy'.symm)
  have hcount : (∑ b : Fin 5, (fiber b).card) = 17 := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 17)))
        (t := (Finset.univ : Finset (Fin 5))) (f := fun v => f v)
        (by intro v _; exact Finset.mem_univ (f v))).symm
  have hcap : (∑ b : Fin 5, (fiber b).card) ≤ 15 := by
    calc
      _ ≤ ∑ _b : Fin 5, (3 : ℕ) := Finset.sum_le_sum (fun b _ => hsmall b)
      _ = 15 := by norm_num
  omega

theorem chromaticNumber_gt_five : (5 : ℕ∞) < graph.chromaticNumber := by
  apply lt_of_not_ge
  intro h
  exact not_five_colorable ((SimpleGraph.chromaticNumber_le_iff_colorable (n := 5)).mp h)

/-- Concrete example beyond both seven-degree elimination and five colors,
with the exact desired transversal bound nonetheless proved. -/
theorem paley17_certificate :
    Fintype.card (Fin 17) = 17 ∧ graph.CliqueFree 4 ∧
      (∀ v : Fin 17, graph.degree v = 8) ∧
      (∀ x y : Fin 17, edgeColor x y = edgeColor y x) ∧
      (∀ x y z : Fin 17, graph.Adj x y → graph.Adj x z → graph.Adj y z →
        ∀ b : Bool, ¬(edgeColor x y = b ∧ edgeColor x z = b ∧ edgeColor y z = b)) ∧
      (¬graph.Colorable 5) ∧
      graph.cliqueTransversalNumber ≤ 17 - Erdos151.H 17 :=
  ⟨rfl, graph_cliqueFree_four, degree_eight, edgeColor_symmetric,
    edgeColor_no_mono, not_five_colorable, exact_root_inequality⟩

end Erdos151Paley17


end
