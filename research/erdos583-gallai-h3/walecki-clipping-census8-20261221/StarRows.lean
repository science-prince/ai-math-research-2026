import WaleckiCore

/-! Exact vertex-distinct path layout for the two-cut and one-cut star augmentation. -/
namespace E583

set_option maxHeartbeats 2000000

structure Path where
  last : Nat
  vertex : Nat → Nat

def Path.Uses (p : Path) (a b : Nat) : Prop :=
  ∃ t, t < p.last ∧ Pair a b (p.vertex t) (p.vertex (t+1))

def Path.Simple (p : Path) (n : Nat) : Prop :=
  (∀ t, t ≤ p.last → p.vertex t < n) ∧
  ∀ t u, t ≤ p.last → u ≤ p.last → p.vertex t = p.vertex u → t = u

def Path.map (f : Nat → Nat) (p : Path) : Path := ⟨p.last, fun t => f (p.vertex t)⟩

def rowLabel (l i t : Nat) : Nat := if t < 2*l then z l i t else t

theorem label_bound {l i t : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (ht : t < 2*l+2) :
    rowLabel l i t < 2*l+2 := by
  unfold rowLabel
  split
  · have := z_bound hi hil ‹t < 2*l›
    omega
  · exact ht

theorem label_inj {l i t u : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (he : rowLabel l i t = rowLabel l i u) : t = u := by
  unfold rowLabel at he
  split at he <;> split at he
  · exact z_inj hi hil (by assumption) (by assumption) he
  · have := z_bound hi hil ‹t < 2*l›
    omega
  · have := z_bound hi hil ‹u < 2*l›
    omega
  · exact he

/-- Double cut: `0, hub, lastRim, x, 1, 2, …, penultimateRim`. -/
def doublePos (l t : Nat) : Nat :=
  if t = 0 then 0 else
  if t = 1 then 2*l else
  if t = 2 then 2*l-1 else
  if t = 3 then 2*l+1 else t-3

/-- Single cut with port: `x, 1, 2, …, lastRim, hub, 0`. -/
def singlePos (l t : Nat) : Nat :=
  if t = 0 then 2*l+1 else if t ≤ 2*l then t else 0

def rowPos (l d i : Nat) : Path :=
  if i ≤ d-l then ⟨2*l+1, doublePos l⟩
  else if i ≤ d then ⟨2*l+1, singlePos l⟩
  else ⟨2*l, fun t => singlePos l (t+1)⟩

def row (l d i : Nat) : Path := (rowPos l d i).map (rowLabel l i)

theorem double_simple {l : Nat} (hl : 2 ≤ l) :
    (Path.mk (2*l+1) (doublePos l)).Simple (2*l+2) := by
  constructor
  · intro t ht
    change t ≤ 2*l+1 at ht
    change doublePos l t < 2*l+2
    unfold doublePos
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro t u ht hu h
    change doublePos l t = doublePos l u at h
    unfold doublePos at h
    simp only at ht hu
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega

theorem single_simple {l : Nat} :
    (Path.mk (2*l+1) (singlePos l)).Simple (2*l+2) := by
  constructor
  · intro t ht
    change singlePos l t < 2*l+2
    unfold singlePos
    split <;> (try split) <;> omega
  · intro t u ht hu h
    change singlePos l t = singlePos l u at h
    unfold singlePos at h
    simp only at ht hu
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega

theorem tail_simple {l : Nat} :
    (Path.mk (2*l) (fun t => singlePos l (t+1))).Simple (2*l+2) := by
  constructor
  · intro t ht
    change t ≤ 2*l at ht
    change singlePos l (t+1) < 2*l+2
    exact single_simple.1 (t+1) (by simp only; omega)
  · intro t u ht hu h
    change t ≤ 2*l at ht
    change u ≤ 2*l at hu
    change singlePos l (t+1) = singlePos l (u+1) at h
    have he := single_simple.2 (t+1) (u+1) (by simp only; omega) (by simp only; omega) h
    omega

theorem rowPos_simple {l d i : Nat} (hi : 1 ≤ i) (hd : d ≤ 2*l-1) :
    (rowPos l d i).Simple (2*l+2) := by
  unfold rowPos
  split
  · exact double_simple (by omega)
  · split
    · exact single_simple
    · exact tail_simple

theorem row_simple {l d i : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1) :
    (row l d i).Simple (2*l+2) := by
  have h := rowPos_simple hi hd
  constructor
  · intro t ht
    exact label_bound hi hil (h.1 t ht)
  · intro t u ht hu htue
    exact h.2 t u ht hu (label_inj hi hil htue)

/-- The permitted edges of a transformed row, before relabeling.
    The ordered pair domain is symmetric by the `Pair` tests. -/
def PosEdges (l d i u v : Nat) : Prop :=
  (1 ≤ u ∧ u+1 = v ∧ v < 2*l ∧ (i ≤ d-l → v < 2*l-1)) ∨
  (1 ≤ v ∧ v+1 = u ∧ u < 2*l ∧ (i ≤ d-l → u < 2*l-1)) ∨
  Pair u v (2*l) 0 ∨ Pair u v (2*l) (2*l-1) ∨
  (i ≤ d ∧ Pair u v (2*l+1) 1) ∨
  (i ≤ d-l ∧ Pair u v (2*l+1) (2*l-1))

private theorem double_pos_late {l t : Nat} (h : 4 ≤ t) :
    doublePos l t = t-3 := by
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h2 : t ≠ 2 := by omega
  have h3 : t ≠ 3 := by omega
  simp [doublePos,h0,h1,h2,h3]

private theorem single_pos_inside {l t : Nat} (h : 1 ≤ t) (h' : t ≤ 2*l) :
    singlePos l t = t := by
  have h0 : t ≠ 0 := by omega
  simp [singlePos,h0,h']

private theorem single_pos_after {l t : Nat} (h : 2*l < t) :
    singlePos l t = 0 := by
  have h0 : t ≠ 0 := by omega
  have h' : ¬ t ≤ 2*l := by omega
  simp [singlePos,h0,h']

private theorem single_pos_step {l d i t u v : Nat}
    (hl : 1 ≤ l) (hn : ¬ i ≤ d-l) (ht : t < 2*l+1)
    (hc : t = 0 → i ≤ d) (he : Pair u v (singlePos l t) (singlePos l (t+1))) :
    PosEdges l d i u v := by
  by_cases h0 : t=0
  · subst t
    rw [single_pos_inside (by omega : 1 ≤ 0+1) (by omega : 0+1 ≤ 2*l)] at he
    change Pair u v (2*l+1) 1 at he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc rfl,he⟩))))
  · by_cases hend : t=2*l
    · subst t
      rw [single_pos_inside (by omega : 1 ≤ 2*l) (Nat.le_refl _),
        single_pos_after (by omega : 2*l < 2*l+1)] at he
      exact Or.inr (Or.inr (Or.inl he))
    · by_cases hlast : t+1 = 2*l
      · rw [single_pos_inside (by omega : 1 ≤ t) (by omega : t ≤ 2*l),
          single_pos_inside (by omega : 1 ≤ t+1) (by omega : t+1 ≤ 2*l),
          hlast, show t=2*l-1 by omega] at he
        exact Or.inr (Or.inr (Or.inr (Or.inl (pair_flip_right.mp he))))
      · rw [single_pos_inside (by omega : 1 ≤ t) (by omega : t ≤ 2*l),
          single_pos_inside (by omega : 1 ≤ t+1) (by omega : t+1 ≤ 2*l)] at he
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨by omega,rfl,by omega,by omega⟩
        · exact Or.inr (Or.inl ⟨by omega,rfl,by omega,by omega⟩)

theorem rowPos_sound {l d i u v : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (_hd : d ≤ 2*l-1)
    (h : (rowPos l d i).Uses u v) : PosEdges l d i u v := by
  unfold rowPos at h
  split at h
  · rename_i hD
    obtain ⟨t,ht,h⟩ := h
    change t < 2*l+1 at ht
    change Pair u v (doublePos l t) (doublePos l (t+1)) at h
    by_cases h0 : t=0
    · subst t
      exact Or.inr (Or.inr (Or.inl (pair_flip_right.mp h)))
    · by_cases h1 : t=1
      · subst t
        exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases h2 : t=2
        · subst t
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hD,pair_flip_right.mp h⟩))))
        · by_cases h3 : t=3
          · subst t
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))))
          · rw [double_pos_late (by omega : 4 ≤ t), double_pos_late (by omega : 4 ≤ t+1),
               show t+1-3 = t-3+1 by omega] at h
            rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact Or.inl ⟨by omega,rfl,by omega,by omega⟩
            · exact Or.inr (Or.inl ⟨by omega,rfl,by omega,by omega⟩)
  · rename_i hD
    split at h
    · rename_i hS
      obtain ⟨t,ht,h⟩ := h
      exact single_pos_step (by omega) hD ht (fun _ => hS) h
    · obtain ⟨t,ht,h⟩ := h
      change t < 2*l at ht
      exact single_pos_step (by omega) hD (by omega : t+1 < 2*l+1) (by omega) h

theorem rowPos_complete {l d i u v : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : PosEdges l d i u v) : (rowPos l d i).Uses u v := by
  unfold rowPos
  split
  · rename_i hD
    have hL : 2 ≤ l := by omega
    rcases h with H | H | H | H | H | H
    · refine ⟨u+3,by simp only; omega,?_⟩
      change Pair u v (doublePos l (u+3)) (doublePos l (u+3+1))
      unfold doublePos Pair
      split <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · refine ⟨v+3,by simp only; omega,?_⟩
      change Pair u v (doublePos l (v+3)) (doublePos l (v+3+1))
      unfold doublePos Pair
      split <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · exact ⟨0,by simp only; omega,pair_flip_right.mp H⟩
    · exact ⟨1,by simp only; omega,H⟩
    · exact ⟨3,by simp only; omega,H.2⟩
    · exact ⟨2,by simp only; omega,pair_flip_right.mp H.2⟩
  · rename_i hD
    split
    · rename_i hS
      rcases h with H | H | H | H | H | H
      · refine ⟨u,by simp only; omega,?_⟩
        change Pair u v (singlePos l u) (singlePos l (u+1))
        unfold singlePos Pair
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨v,by simp only; omega,?_⟩
        change Pair u v (singlePos l v) (singlePos l (v+1))
        unfold singlePos Pair
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*l,by simp only; omega,?_⟩
        change Pair u v (singlePos l (2*l)) (singlePos l (2*l+1))
        unfold singlePos Pair at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*l-1,by simp only; omega,?_⟩
        change Pair u v (singlePos l (2*l-1)) (singlePos l (2*l-1+1))
        unfold singlePos Pair at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨0,by simp only; omega,?_⟩
        change Pair u v (singlePos l 0) (singlePos l (0+1))
        unfold singlePos Pair at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · exact (hD H.1).elim
    · rename_i hS
      rcases h with H | H | H | H | H | H
      · refine ⟨u-1,by simp only; omega,?_⟩
        change Pair u v (singlePos l (u-1+1)) (singlePos l (u-1+1+1))
        unfold singlePos Pair
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨v-1,by simp only; omega,?_⟩
        change Pair u v (singlePos l (v-1+1)) (singlePos l (v-1+1+1))
        unfold singlePos Pair
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*l-1,by simp only; omega,?_⟩
        change Pair u v (singlePos l (2*l-1+1)) (singlePos l (2*l-1+1+1))
        unfold singlePos Pair at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*l-2,by simp only; omega,?_⟩
        change Pair u v (singlePos l (2*l-2+1)) (singlePos l (2*l-2+1+1))
        unfold singlePos Pair at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · exact (hS H.1).elim
      · exact (hD H.1).elim

end E583
