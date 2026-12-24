import Mathlib.Data.Finset.Card
import Std.Tactic

namespace BoundaryShore628

theorem triangle_retain_budget {t d p u r : Nat}
    (ht : t = r + 3) (hd : d + p = t) (hu : 3 ≤ p + u) (hud : u ≤ d) :
    d - u ≤ r := by omega

theorem triangle_clique_general {t d p q u r : Nat}
    (ht : t = r + q) (hd : d + p = t) (hu : q ≤ p + u) (hud : u ≤ d) :
    d - u ≤ r := by omega

theorem three_fresh_suffice {a r h s : Nat}
    (ha : 4 ≤ a) (hs : s + 1 = a) (hh : h = r + s) : r + 3 ≤ h := by omega

theorem defect_free_labels {t d p r s beta : Nat}
    (ht : t = r + 3) (hd : d + p = t) (hβ : beta ≤ s) (hp : 3 ≤ p) :
    d + beta ≤ r + s := by omega

theorem small_a_defect_phase {t d p r beta : Nat}
    (ht : t = r + 3) (hd : d + p = t) (hcap : d ≤ r + 2)
    (hreg : r + 2 < d + beta) (hβ : beta ≤ 2) :
    (p = 1 ∧ 1 ≤ beta) ∨ (p = 2 ∧ beta = 2) := by omega

theorem remove_edge_defect {t d p r : Nat}
    (ht : t = r + 3) (hd : d + p + 2 = t) (hcap : d ≤ r) (hp : p ≤ 1) :
    p = 1 := by omega

theorem remove_vertex_defect {t d p r : Nat}
    (ht : t = r + 3) (hd : d + p + 1 = t) (hcap : d ≤ r) (hp : p ≤ 2) :
    p = 2 := by omega

theorem singleton_quantity {t u m p b : Nat}
    (ht : t = b + 2) (hpart : u + m + p = t) (hm : m ≤ p) (hp : p ≤ 2) :
    b - 2 ≤ u := by omega

theorem sharp_color_caps {r h β δ u d : Nat}
    (hh : h = r + 2) (hβ : β ≤ 2) (hd : d = r + 2 - δ)
    (hkept : δ + u ≥ 2) (hu : u ≤ d) :
    β + (d-u) ≤ h := by omega

def Ind {V : Type} (F : V → V → Prop) (W : Finset V) : Prop :=
  ∀ ⦃u v⦄, u ∈ W → v ∈ W → u ≠ v → ¬ F u v

noncomputable def boundaryNeighbors {V : Type} (F : V → V → Prop)
    (I W : Finset V) : Finset V := by
  classical
  exact I.filter (fun i => ∃ w ∈ W, F i w)

/-- Maximum independent set exchange: an independent outside packet has
at least as many distinct neighbors in the fixed maximum independent set. -/
theorem independentPacketHall {V : Type} (F : V → V → Prop)
    (sym : ∀ ⦃x y⦄, F x y → F y x)
    (I W : Finset V) (hI : Ind F I) (hW : Ind F W)
    (hdis : Disjoint I W)
    (hmax : ∀ J : Finset V, Ind F J → J.card ≤ I.card) :
    W.card ≤ (boundaryNeighbors F I W).card := by
  classical
  let N := boundaryNeighbors F I W
  have hN : N ⊆ I := Finset.filter_subset _ _
  have hed : Disjoint (I \ N) W := hdis.mono_left Finset.sdiff_subset
  have hM : Ind F ((I \ N) ∪ W) := by
    intro u v hu hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hI (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv
    · intro hF
      exact (Finset.mem_sdiff.mp hu).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, v, hv, hF⟩)
    · intro hF
      exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, u, hu, sym hF⟩)
    · exact hW hu hv huv
  have h := hmax _ hM
  rw [Finset.card_union_of_disjoint hed, Finset.card_sdiff_of_subset hN] at h
  have hNle := Finset.card_le_card hN
  change W.card ≤ N.card
  omega

theorem exclusiveOutsideClique {V : Type} (F : V → V → Prop)
    (sym : ∀ ⦃x y⦄, F x y → F y x)
    (I : Finset V) (hI : Ind F I)
    (hmax : ∀ J : Finset V, Ind F J → J.card ≤ I.card)
    {p x y : V} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y)
    (h1 : ∀ i ∈ I, F i x → i = p) (h2 : ∀ i ∈ I, F i y → i = p) :
    F x y := by
  classical
  by_contra h
  let W : Finset V := {x,y}
  have hW : Ind F W := by
    intro u v hu hv huv
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · contradiction
    · exact h
    · exact fun hF => h (sym hF)
    · contradiction
  have hdis : Disjoint I W := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx hu
    · exact hy hu
  have hN : boundaryNeighbors F I W ⊆ ({p} : Finset V) := by
    intro i hi
    obtain ⟨hii, w, hw, hiw⟩ := Finset.mem_filter.mp hi
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simpa using h1 i hii hiw
    · simpa using h2 i hii hiw
  have hcard : W.card = 2 := by simp [W,hxy]
  have hcontra := (independentPacketHall F sym I W hI hW hdis hmax).trans
    (Finset.card_le_card hN)
  simp [hcard] at hcontra

section Cover

variable {V : Type} (F : V → V → Prop)
variable (sym : ∀ ⦃u v⦄, F u v → F v u) (irr : ∀ u, ¬ F u u)

def CoverTwo (F : V → V → Prop) (p q : V) :=
  ∀ ⦃u v⦄, u ≠ p → u ≠ q → v ≠ p → v ≠ q → ¬ F u v

def offPair (p q : V) (v : V) := v ≠ p ∧ v ≠ q

include sym irr

theorem cover_from_unique_hub {p q z : V}
    (rows : ∀ ⦃v u⦄, offPair p q v → v ≠ z → F v u → u = z) :
    CoverTwo F p z := by
  intro u v hup huz hvp hvz e
  by_cases huq : u = q
  · by_cases hvq : v = q
    · exact irr q (by simpa [huq,hvq] using e)
    · exact huz (rows ⟨hvp,hvq⟩ hvz (sym e))
  · exact hvz (rows ⟨hup,huq⟩ huz e)

/-- The degree-union restriction on graph edges off the repeated pair
forces a two-point vertex-cover of the entire complement. -/
theorem defectOneImpliesCover {p q : V}
    (hsmall : ∀ ⦃x y u v⦄, offPair p q x → offPair p q y →
      x ≠ y → ¬ F x y → (F x u ∨ F y u) → (F x v ∨ F y v) → u = v)
    (hasEdge : ∃ x y, offPair p q x ∧ offPair p q y ∧ x ≠ y ∧ ¬ F x y) :
    ∃ u v, CoverTwo F u v := by
  classical
  obtain ⟨x,y,hx,hy,hxy,hnxy⟩ := hasEdge
  let active := fun u => ∃ v, offPair p q v ∧ u ≠ v ∧ ¬ F u v
  by_cases hActive : ∀ u, offPair p q u → active u
  · have deg (u v w : V) (hu : offPair p q u) (e : F u v) (f : F u w) :
        v = w := by
      obtain ⟨z,hz,huz,hnuz⟩ := hActive u hu
      exact hsmall hu hz huz hnuz (.inl e) (.inl f)
    by_cases he : ∃ u v, offPair p q u ∧ offPair p q v ∧ F u v
    · obtain ⟨u,v,hu,hv,e⟩ := he
      refine ⟨p,u,cover_from_unique_hub F sym irr (q := q) ?_⟩
      intro w z hw hwu f
      by_cases hwv : w = v
      · subst w
        exact deg v z u hv f (sym e)
      · have hnu : ¬ F u w := fun g => hwv (deg u w v hu g e)
        have hzv := hsmall hu hw hwu.symm hnu (.inr f) (.inl e)
        subst z
        exact False.elim (hwu (deg v w u hv (sym f) (sym e)))
    · refine ⟨p,q,?_⟩
      intro u v hup huq hvp hvq f
      exact he ⟨u,v,⟨hup,huq⟩,⟨hvp,hvq⟩,f⟩
  · have hi : ∃ z, offPair p q z ∧ ¬ active z := by
      by_contra hi
      exact hActive (fun z hz => by_contra (fun hh => hi ⟨z,hz,hh⟩))
    obtain ⟨z,hz,haz⟩ := hi
    have ez (w : V) (hw : offPair p q w) (hwz : w ≠ z) : F w z := by
      exact sym (by_contra (fun hn => haz ⟨w,hw,hwz.symm,hn⟩))
    have hxz : x ≠ z := by
      intro eq
      subst x
      exact hnxy (sym (ez y hy hxy.symm))
    have hyz : y ≠ z := by
      intro eq
      subst y
      exact hnxy (ez x hx hxy)
    have act (w : V) (hw : offPair p q w) (hwz : w ≠ z) : active w := by
      by_cases hwx : w = x
      · subst w
        exact ⟨y,hy,hxy,hnxy⟩
      · by_cases hwy : w = y
        · subst w
          exact ⟨x,hx,hxy.symm,fun f => hnxy (sym f)⟩
        · by_contra hn
          have fx : F x w := sym (by_contra fun h => hn ⟨x,hx,hwx,h⟩)
          have fz := ez x hx hxz
          exact hwz (hsmall hx hy hxy hnxy (.inl fx) (.inl fz))
    refine ⟨p,z,cover_from_unique_hub F sym irr (q := q) ?_⟩
    intro w u hw hwz f
    obtain ⟨v,hv,hwv,hnwv⟩ := act w hw hwz
    exact hsmall hw hv hwv hnwv (.inl f) (.inl (ez w hw hwz))

end Cover

def IsCover {V : Type} (F : V → V → Prop) (D : Finset V) : Prop :=
  ∀ ⦃u v⦄, F u v → u ∈ D ∨ v ∈ D

theorem minimumCoverNeedsOutsideNeighbors {V : Type} (F : V → V → Prop)
    (sym : ∀ ⦃x y⦄, F x y → F y x) (irr : ∀ x, ¬ F x x)
    (D : Finset V) (hD : IsCover F D)
    (hmin : ∀ C, IsCover F C → D.card ≤ C.card)
    {x : V} (hx : x ∈ D) :
    ∃ z, z ∉ D ∧ F x z := by
  classical
  by_contra hzero
  have hall : ∀ z, F x z → z ∈ D := by
    intro z hz
    by_contra hn
    exact hzero ⟨z,hn,hz⟩
  have hc : IsCover F (D.erase x) := by
    intro u v huv
    by_cases hux : u = x
    · subst u
      exact .inr (Finset.mem_erase.mpr ⟨fun h => irr x (by simpa [h] using huv), hall v huv⟩)
    by_cases hvx : v = x
    · subst v
      exact .inl (Finset.mem_erase.mpr ⟨hux,hall u (sym huv)⟩)
    rcases hD huv with hu | hv
    · exact .inl (Finset.mem_erase.mpr ⟨hux,hu⟩)
    · exact .inr (Finset.mem_erase.mpr ⟨hvx,hv⟩)
  have h := hmin _ hc
  rw [Finset.card_erase_of_mem hx] at h
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨x,hx⟩
  omega

/-- At a minimum covering packet, either augmentation discharges a blocker
that touches one of the old pair endpoints, or it is isolated. -/
theorem stableBlockerMissesPairEnd {V : Type} (F : V → V → Prop)
    (sym : ∀ ⦃x y⦄, F x y → F y x) (irr : ∀ x, ¬ F x x)
    (D : Finset V) (hD : IsCover F D)
    (hmin : ∀ C, IsCover F C → D.card ≤ C.card)
    {w x y : V} (hy : y ∈ D)
    (noTriple : F w x → F w y → False)
    (noPath : ∀ z, z ∉ D → z ≠ w → F w x → F y z → False) :
    ¬ F w x := by
  classical
  intro hwx
  obtain ⟨z,hz,hyz⟩ := minimumCoverNeedsOutsideNeighbors F sym irr D hD hmin hy
  by_cases h : z = w
  · subst z
    exact noTriple hwx (sym hyz)
  · exact noPath z hz h hwx hyz



theorem spare_saves_after_group {d loss rank limit out : Nat}
    (hcount : out + (d-1) = rank + loss)
    (hbound : rank + loss ≤ (d-1)+limit) : out ≤ limit := by omega

theorem join_y_class_two_retained {d lossX outX outY : Nat}
    (hx : outX + (d-1) = 2 + lossX)
    (hy : outY + (d-1) = 3)
    (d2 : 2 ≤ d) (saved : lossX ≤ d-2) : outX ≤ 1 ∧ outY ≤ 2 := by omega

theorem triple_case_gain {lost : Nat} (few : lost ≤ 1) : 4 ≤ 3-lost+2 := by omega


theorem mixed_groups_charge {d lossX outX outY : Nat}
    (hx : outX + d = 2 + lossX)
    (hy : outY + d = 3 + 1)
    (d2 : 2 ≤ d) (saved : lossX ≤ d-1) : outX ≤ 1 ∧ outY ≤ 2 := by omega

theorem same_boundary_color_sides {r b t dX dY : Nat}
    (hb : b = r + 1) (ht : t = r + 3)
    (hx : r+1 ≤ dX) (hx' : dX ≤ b) (hy : r ≤ dY) (hy' : dY ≤ r) :
    dX + 2 = t ∧ dY + 3 = t := by omega

theorem two_light_sides_fit {r b a h : Nat}
    (hb : b = r+1) (ha : a = 3) (hh : h+1+1 = a+b) : r+2 = h := by omega

end BoundaryShore628

#print axioms BoundaryShore628.triangle_retain_budget
#print axioms BoundaryShore628.triangle_clique_general
#print axioms BoundaryShore628.three_fresh_suffice
#print axioms BoundaryShore628.defect_free_labels
#print axioms BoundaryShore628.small_a_defect_phase
#print axioms BoundaryShore628.remove_edge_defect
#print axioms BoundaryShore628.remove_vertex_defect
#print axioms BoundaryShore628.singleton_quantity
#print axioms BoundaryShore628.sharp_color_caps
#print axioms BoundaryShore628.independentPacketHall
#print axioms BoundaryShore628.exclusiveOutsideClique
#print axioms BoundaryShore628.cover_from_unique_hub
#print axioms BoundaryShore628.defectOneImpliesCover
#print axioms BoundaryShore628.minimumCoverNeedsOutsideNeighbors
#print axioms BoundaryShore628.stableBlockerMissesPairEnd
#print axioms BoundaryShore628.spare_saves_after_group
#print axioms BoundaryShore628.join_y_class_two_retained
#print axioms BoundaryShore628.triple_case_gain
#print axioms BoundaryShore628.mixed_groups_charge
#print axioms BoundaryShore628.same_boundary_color_sides
#print axioms BoundaryShore628.two_light_sides_fit
