import FormalConjectures.ErdosProblems.«151»
import Mathlib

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

