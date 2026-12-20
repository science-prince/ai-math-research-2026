import StarCover

/-! An exact `l+1` path theorem for the canonical rim/hub/star graph on `2*l+2` vertices. -/
namespace E583

set_option maxHeartbeats 2500000

def RimEdge (l a b : Nat) : Prop := a < 2*l ∧ b < 2*l ∧ a ≠ b
def HubEdge (l a b : Nat) : Prop := ∃ c, c < 2*l ∧ Pair a b (2*l) c
def Mark (l d c : Nat) : Prop := (c < l ∧ c < d) ∨ (l < c ∧ c ≤ d)
def StarEdge (l d a b : Nat) : Prop := ∃ c, Mark l d c ∧ Pair a b (2*l+1) c
def GraphEdge (l d a b : Nat) : Prop := RimEdge l a b ∨ HubEdge l a b ∨ StarEdge l d a b

theorem hub_iff {l i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) :
    Hub l i a b ↔ ∃ c, c < 2*l ∧ (c=i ∨ (i=l ∧ c=0) ∨ (i<l ∧ c=i+l)) ∧
      Pair a b (2*l) c := by
  have hl : 1 ≤ l := by omega
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨i,by omega,Or.inl rfl,h⟩
    · by_cases hh : i < l
      · exact ⟨i+l,by omega,Or.inr (Or.inr ⟨hh,rfl⟩),
          by simpa only [z_last_interior hi hh] using h⟩
      · have hh' : i = l := by omega
        exact ⟨0,by omega,Or.inr (Or.inl ⟨hh',rfl⟩),
          by simpa only [hh',z_last_wrap hl] using h⟩
  · rintro ⟨c,_,hc,h⟩
    rcases hc with (rfl | ⟨hh,rfl⟩ | ⟨hh,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa only [hh,z_last_wrap hl] using h)
    · exact Or.inr (by simpa only [z_last_interior hi hh] using h)

theorem hub_sound {l i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (h : Hub l i a b) :
    HubEdge l a b := by
  obtain ⟨c,hc,_,he⟩ := (hub_iff hi hil).mp h
  exact ⟨c,hc,he⟩

theorem hub_cover {l a b : Nat} (h : HubEdge l a b) :
    ∃ i, 1 ≤ i ∧ i ≤ l ∧ Hub l i a b := by
  obtain ⟨c,hc,he⟩ := h
  by_cases h0 : c=0
  · exact ⟨l,by omega,Nat.le_refl _,(hub_iff (by omega : 1 ≤ l) (Nat.le_refl _)).mpr
      ⟨c,hc,Or.inr (Or.inl ⟨rfl,h0⟩),he⟩⟩
  · by_cases h1 : c≤l
    · exact ⟨c,by omega,h1,(hub_iff (by omega : 1 ≤ c) h1).mpr
        ⟨c,hc,Or.inl rfl,he⟩⟩
    · let i := c-l
      have hi : 1 ≤ i := by dsimp [i]; omega
      have hil : i ≤ l := by dsimp [i]; omega
      exact ⟨i,hi,hil,(hub_iff hi hil).mpr ⟨c,hc,Or.inr (Or.inr
        ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩),he⟩⟩

theorem hub_unique {l i j a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (hj : 1 ≤ j) (hjl : j ≤ l) (h : Hub l i a b) (h' : Hub l j a b) : i = j := by
  obtain ⟨c,hc,hI,he⟩ := (hub_iff hi hil).mp h
  obtain ⟨c',hc',hJ,he'⟩ := (hub_iff hj hjl).mp h'
  have hE := pair_sum he
  have hE' := pair_sum he'
  omega

theorem port_iff {l d i a b : Nat} :
    Port l d i a b ↔ ∃ c, ((i ≤ d ∧ c=i-1) ∨ (i ≤ d-l ∧ c=i+l)) ∧
      Pair a b (2*l+1) c := by
  constructor
  · rintro (⟨hi,h⟩ | ⟨hi,h⟩)
    · exact ⟨i-1,Or.inl ⟨hi,rfl⟩,h⟩
    · exact ⟨i+l,Or.inr ⟨hi,rfl⟩,h⟩
  · rintro ⟨_,(⟨hi,rfl⟩ | ⟨hi,rfl⟩),h⟩
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr ⟨hi,h⟩

theorem port_sound {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (h : Port l d i a b) :
    StarEdge l d a b := by
  obtain ⟨c,hc,he⟩ := port_iff.mp h
  exact ⟨c,by unfold Mark; omega,he⟩

theorem port_cover {l d a b : Nat} (hd : d ≤ 2*l-1) (h : StarEdge l d a b) :
    ∃ i, 1 ≤ i ∧ i ≤ l ∧ Port l d i a b := by
  obtain ⟨c,hc,he⟩ := h
  rcases hc with h | h
  · exact ⟨c+1,by omega,by omega,port_iff.mpr ⟨c,
      Or.inl ⟨by omega,by omega⟩,he⟩⟩
  · exact ⟨c-l,by omega,by omega,port_iff.mpr ⟨c,
      Or.inr ⟨by omega,by omega⟩,he⟩⟩

theorem port_unique {l d i j a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (hj : 1 ≤ j) (hjl : j ≤ l) (h : Port l d i a b) (h' : Port l d j a b) : i = j := by
  obtain ⟨c,hI,he⟩ := port_iff.mp h
  obtain ⟨c',hJ,he'⟩ := port_iff.mp h'
  have hE := pair_sum he
  have hE' := pair_sum he'
  omega

theorem rim_hub_disjoint {l a b : Nat} (h : RimEdge l a b) (he : HubEdge l a b) : False := by
  obtain ⟨c,hc,he⟩ := he
  unfold RimEdge Pair at *
  omega

theorem rim_star_disjoint {l d a b : Nat} (h : RimEdge l a b) (he : StarEdge l d a b) : False := by
  obtain ⟨c,hc,he⟩ := he
  unfold RimEdge Pair at *
  omega

theorem hub_star_disjoint {l d a b : Nat} (h : HubEdge l a b) (h' : StarEdge l d a b) : False := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨c',_,he'⟩ := h'
  unfold Pair at *
  omega

theorem row_sound {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : (row l d i).Uses a b) : GraphEdge l d a b := by
  rcases (row_uses_iff hi hil hd).mp h with h | h | h
  · exact Or.inl (step_vertices hi hil (kept_step h))
  · exact Or.inr (Or.inl (hub_sound hi hil h))
  · exact Or.inr (Or.inr (port_sound hi hil h))

theorem row_unique {l d i j a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (hj : 1 ≤ j) (hjl : j ≤ l) (hd : d ≤ 2*l-1)
    (h : (row l d i).Uses a b) (h' : (row l d j).Uses a b) : i = j := by
  rcases (row_uses_iff hi hil hd).mp h with h | h | h <;>
    rcases (row_uses_iff hj hjl hd).mp h' with h' | h' | h'
  · exact step_unique_row hi hil hj hjl (kept_step h) (kept_step h')
  · exact (rim_hub_disjoint (step_vertices hi hil (kept_step h)) (hub_sound hj hjl h')).elim
  · exact (rim_star_disjoint (step_vertices hi hil (kept_step h)) (port_sound hj hjl h')).elim
  · exact (rim_hub_disjoint (step_vertices hj hjl (kept_step h')) (hub_sound hi hil h)).elim
  · exact hub_unique hi hil hj hjl h h'
  · exact (hub_star_disjoint (hub_sound hi hil h) (port_sound hj hjl h')).elim
  · exact (rim_star_disjoint (step_vertices hj hjl (kept_step h')) (port_sound hi hil h)).elim
  · exact (hub_star_disjoint (hub_sound hj hjl h') (port_sound hi hil h)).elim
  · exact port_unique hi hil hj hjl h h'

theorem spare_sound {l d a b : Nat} (hl : 1 ≤ l) (hd : d ≤ 2*l-1)
    (h : (spare l d).Uses a b) : RimEdge l a b := by
  obtain ⟨i,hi,hil,hc⟩ := (spare_uses_iff hl hd).mp h
  exact step_vertices hi hil (cut_step hi hil hd hc)

theorem row_spare_disjoint {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : (row l d i).Uses a b) (h' : (spare l d).Uses a b) : False := by
  have hl : 1 ≤ l := by omega
  rcases (row_uses_iff hi hil hd).mp h with h | h | h
  · obtain ⟨j,hj,hjl,hc⟩ := (spare_uses_iff hl hd).mp h'
    have he := step_unique_row hi hil hj hjl (kept_step h) (cut_step hj hjl hd hc)
    subst j
    exact kept_cut_disjoint hi hil hd h hc
  · exact rim_hub_disjoint (spare_sound hl hd h') (hub_sound hi hil h)
  · exact rim_star_disjoint (spare_sound hl hd h') (port_sound hi hil h)

theorem graph_cover {l d a b : Nat} (hl : 1 ≤ l) (hd : d ≤ 2*l-1) (h : GraphEdge l d a b) :
    (∃ i, 1 ≤ i ∧ i ≤ l ∧ (row l d i).Uses a b) ∨ (spare l d).Uses a b := by
  rcases h with h | h | h
  · obtain ⟨i,hi,hil,hs⟩ := step_covers h.1 h.2.1 h.2.2
    rcases step_kept_or_cut hi hil hd hs with hK | hC
    · exact Or.inl ⟨i,hi,hil,(row_uses_iff hi hil hd).mpr (Or.inl hK)⟩
    · exact Or.inr ((spare_uses_iff hl hd).mpr ⟨i,hi,hil,hC⟩)
  · obtain ⟨i,hi,hil,he⟩ := hub_cover h
    exact Or.inl ⟨i,hi,hil,(row_uses_iff hi hil hd).mpr (Or.inr (Or.inl he))⟩
  · obtain ⟨i,hi,hil,he⟩ := port_cover hd h
    exact Or.inl ⟨i,hi,hil,(row_uses_iff hi hil hd).mpr (Or.inr (Or.inr he))⟩

/-- A finite indexed decomposition into nonempty vertex-simple paths.
    It is stated at the unordered-edge level, independently of Mathlib imports. -/
def Decomposition (n q : Nat) (adj : Nat → Nat → Prop) : Prop :=
  ∃ P : Fin q → Path,
    (∀ i, 0 < (P i).last ∧ (P i).Simple n) ∧
    (∀ a b, adj a b ↔ ∃ i, (P i).Uses a b) ∧
    ∀ i j a b, (P i).Uses a b → (P j).Uses a b → i = j

def starRows (l d : Nat) (k : Fin (l+1)) : Path :=
  if k.val < l then row l d (k.val+1) else spare l d

theorem star_decomposition (l d : Nat) (hl : 1 ≤ l) (hd : d ≤ 2*l-1) :
    Decomposition (2*l+2) (l+1) (GraphEdge l d) := by
  refine ⟨starRows l d,?_,?_,?_⟩
  · intro k
    unfold starRows
    split
    · refine ⟨?_,row_simple (by omega : 1 ≤ k.val+1) (by omega) hd⟩
      unfold row rowPos Path.map
      split <;> (try split) <;> simp <;> omega
    · exact ⟨by change 0 < l+(d-l); omega,spare_simple hl hd⟩
  · intro a b
    constructor
    · intro h
      rcases graph_cover hl hd h with ⟨i,hi,hil,he⟩ | he
      · let k : Fin (l+1) := ⟨i-1,by omega⟩
        have hki : k.val+1 = i := by dsimp [k]; omega
        have hkl : k.val < l := by dsimp [k]; omega
        exact ⟨k,by simpa only [starRows,hkl,if_true,hki] using he⟩
      · let k : Fin (l+1) := ⟨l,by omega⟩
        have hkl : ¬ k.val < l := by dsimp [k]; omega
        exact ⟨k,by simpa only [starRows,hkl,if_false] using he⟩
    · rintro ⟨k,he⟩
      unfold starRows at he
      split at he
      · exact row_sound (by omega : 1 ≤ k.val+1) (by omega) hd he
      · exact Or.inl (spare_sound hl hd he)
  · intro k j a b h h'
    have hk := k.isLt
    have hj := j.isLt
    unfold starRows at h h'
    split at h <;> split at h'
    · have he := row_unique (by omega : 1 ≤ k.val+1) (by omega)
          (by omega : 1 ≤ j.val+1) (by omega) hd h h'
      exact Fin.ext (by omega)
    · exact (row_spare_disjoint (by omega : 1 ≤ k.val+1) (by omega) hd h h').elim
    · exact (row_spare_disjoint (by omega : 1 ≤ j.val+1) (by omega) hd h' h).elim
    · exact Fin.ext (by omega)

#print axioms star_decomposition
end E583
