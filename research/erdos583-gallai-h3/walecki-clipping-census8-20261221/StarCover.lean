import StarRows

/-! Kernel-checked cover and disjointness in the exact unordered edge relation. -/
namespace E583

set_option maxHeartbeats 2500000

theorem pair_map_right {a b u v x y : Nat} (f : Nat → Nat)
    (h : Pair a b (f u) (f v)) (h' : Pair u v x y) : Pair a b (f x) (f y) := by
  rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact pair_flip_right.mp h

theorem label_rim {l i t : Nat} (h : t < 2*l) : rowLabel l i t = z l i t := by
  simp only [rowLabel,h,if_true]
theorem label_hub (l i : Nat) : rowLabel l i (2*l) = 2*l := by simp [rowLabel]
theorem label_x (l i : Nat) : rowLabel l i (2*l+1) = 2*l+1 := by
  exact if_neg (by omega)
theorem label_first {l i : Nat} (hl : 1 ≤ l) : rowLabel l i 0 = i := by
  rw [label_rim (by omega : 0 < 2*l), z_first]
theorem label_second {l i : Nat} (hi : 1 ≤ i) (hil : i ≤ l) :
    rowLabel l i 1 = i-1 := by
  rw [label_rim (by omega : 1 < 2*l), z_second hi]
theorem label_last {l i : Nat} (hl : 1 ≤ l) :
    rowLabel l i (2*l-1) = z l i (2*l-1) := label_rim (by omega)

def Kept (l d i a b : Nat) : Prop :=
  ∃ t, 1 ≤ t ∧ t+1 < 2*l ∧ (i ≤ d-l → t+1 < 2*l-1) ∧
    Pair a b (z l i t) (z l i (t+1))
def Hub (l i a b : Nat) : Prop :=
  Pair a b (2*l) i ∨ Pair a b (2*l) (z l i (2*l-1))
def Port (l d i a b : Nat) : Prop :=
  (i ≤ d ∧ Pair a b (2*l+1) (i-1)) ∨
  (i ≤ d-l ∧ Pair a b (2*l+1) (i+l))
def Cut (l d i a b : Nat) : Prop :=
  Pair a b (i-1) i ∨ (i ≤ d-l ∧ Pair a b (i+l-1) (i+l))

theorem rowUsesPos {l d i a b u v : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (hpos : PosEdges l d i u v)
    (he : Pair a b (rowLabel l i u) (rowLabel l i v)) :
    (row l d i).Uses a b := by
  have hw := rowPos_complete hi hil hd hpos
  obtain ⟨t,ht,hh⟩ := hw
  refine ⟨t,ht,?_⟩
  change Pair a b (rowLabel l i ((rowPos l d i).vertex t))
    (rowLabel l i ((rowPos l d i).vertex (t+1)))
  exact pair_map_right (rowLabel l i) he hh


theorem row_uses_iff {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1) :
    (row l d i).Uses a b ↔ Kept l d i a b ∨ Hub l i a b ∨ Port l d i a b := by
  have hl : 1 ≤ l := by omega
  constructor
  · rintro ⟨t,ht,he⟩
    let u := (rowPos l d i).vertex t
    let v := (rowPos l d i).vertex (t+1)
    change Pair a b (rowLabel l i u) (rowLabel l i v) at he
    have hp : (rowPos l d i).Uses u v := ⟨t,ht,Or.inl ⟨rfl,rfl⟩⟩
    rcases rowPos_sound hi hil hd hp with H | H | H | H | H | H
    · have hz : u < 2*l := by omega
      have hz' : v < 2*l := by omega
      refine Or.inl ⟨u,H.1,by omega,by omega,?_⟩
      rw [label_rim hz,label_rim hz',← H.2.1] at he
      exact he
    · have hz : u < 2*l := by omega
      have hz' : v < 2*l := by omega
      refine Or.inl ⟨v,H.1,by omega,by omega,?_⟩
      rw [label_rim hz,label_rim hz',← H.2.1] at he
      exact pair_flip_right.mp he
    · refine Or.inr (Or.inl (Or.inl ?_))
      simpa only [label_hub,label_first hl] using pair_map_right (rowLabel l i) he H
    · refine Or.inr (Or.inl (Or.inr ?_))
      simpa only [label_hub,label_last hl] using pair_map_right (rowLabel l i) he H
    · refine Or.inr (Or.inr (Or.inl ⟨H.1,?_⟩))
      simpa only [label_x,label_second hi hil] using pair_map_right (rowLabel l i) he H.2
    · refine Or.inr (Or.inr (Or.inr ⟨H.1,?_⟩))
      have hh : i < l := by omega
      simpa only [label_x,label_last hl,z_last_interior hi hh] using
        pair_map_right (rowLabel l i) he H.2
  · intro h
    rcases h with ⟨t,ht,ht',ht'',he⟩ | (he | he) | (⟨hh,he⟩ | ⟨hh,he⟩)
    · apply rowUsesPos hi hil hd (Or.inl ⟨ht,rfl,ht',ht''⟩)
      simpa only [label_rim (by omega : t < 2*l), label_rim ht'] using he
    · apply rowUsesPos hi hil hd (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))))
      simpa only [label_hub,label_first hl] using he
    · apply rowUsesPos hi hil hd (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)))))
      simpa only [label_hub,label_last hl] using he
    · apply rowUsesPos hi hil hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh,Or.inl ⟨rfl,rfl⟩⟩)))))
      simpa only [label_x,label_second hi hil] using he
    · apply rowUsesPos hi hil hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh,Or.inl ⟨rfl,rfl⟩⟩)))))
      have hn : i < l := by omega
      simpa only [label_x,label_last hl,z_last_interior hi hn] using he

theorem kept_step {l d i a b : Nat} (h : Kept l d i a b) : Step l i a b := by
  obtain ⟨t,_,ht,_,he⟩ := h
  exact ⟨t,ht,he⟩

theorem cut_step {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : Cut l d i a b) : Step l i a b := by
  have hl : 1 ≤ l := by omega
  rcases h with h | ⟨hh,h⟩
  · refine ⟨0,by omega,?_⟩
    simpa only [z_first,z_second hi] using pair_flip_right.mp h
  · have hh' : i < l := by omega
    have ht : 2*l-2+1 = 2*l-1 := by omega
    refine ⟨2*l-2,by omega,?_⟩
    simpa only [ht,z_penultimate hl,z_last_interior hi hh'] using h

theorem step_kept_or_cut {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : Step l i a b) : Kept l d i a b ∨ Cut l d i a b := by
  have hl : 1 ≤ l := by omega
  obtain ⟨t,ht,he⟩ := h
  by_cases hz : t = 0
  · subst t
    exact Or.inr (Or.inl (by
      simpa only [z_first,z_second hi] using pair_flip_right.mp he))
  · by_cases hdbl : i ≤ d-l ∧ t+1 = 2*l-1
    · have hn : i < l := by omega
      have ht' : t = 2*l-2 := by omega
      refine Or.inr (Or.inr ⟨hdbl.1,?_⟩)
      simpa only [ht', show 2*l-2+1 = 2*l-1 by omega,z_penultimate hl,z_last_interior hi hn] using he
    · exact Or.inl ⟨t,by omega,ht,by omega,he⟩

theorem kept_cut_disjoint {l d i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l) (hd : d ≤ 2*l-1)
    (h : Kept l d i a b) (hc : Cut l d i a b) : False := by
  have hl : 1 ≤ l := by omega
  obtain ⟨t,ht,ht',hcond,he⟩ := h
  rcases hc with hc | ⟨hh,hc⟩
  · have h' : Pair a b (z l i 0) (z l i (0+1)) := by
      simpa only [z_first,z_second hi] using pair_flip_right.mp hc
    have hh := step_unique_position hi hil ht' (by omega) he h'
    omega
  · have hn : i < l := by omega
    have h' : Pair a b (z l i (2*l-2)) (z l i (2*l-2+1)) := by
      simpa only [show 2*l-2+1 = 2*l-1 by omega,z_penultimate hl,z_last_interior hi hn] using hc
    have hp := step_unique_position hi hil ht' (by omega) he h'
    have := hcond hh
    omega

def spare (l d : Nat) : Path := ⟨l+(d-l), id⟩

theorem spare_simple {l d : Nat} (hl : 1 ≤ l) (hd : d ≤ 2*l-1) :
    (spare l d).Simple (2*l+2) := by
  constructor
  · intro t ht
    change t ≤ l+(d-l) at ht
    change t < 2*l+2
    omega
  · intro t u _ _ h
    exact h

theorem spare_uses_iff {l d a b : Nat} (hl : 1 ≤ l) (hd : d ≤ 2*l-1) :
    (spare l d).Uses a b ↔ ∃ i, 1 ≤ i ∧ i ≤ l ∧ Cut l d i a b := by
  constructor
  · rintro ⟨t,ht,he⟩
    change t < l+(d-l) at ht
    change Pair a b t (t+1) at he
    by_cases htl : t < l
    · exact ⟨t+1,by omega,by omega,Or.inl (by simpa only [show t+1-1=t by omega] using he)⟩
    · let i := t+1-l
      have h1 : i+l-1 = t := by dsimp [i]; omega
      have h2 : i+l = t+1 := by dsimp [i]; omega
      exact ⟨i,by dsimp [i]; omega,by dsimp [i]; omega,Or.inr ⟨by dsimp [i]; omega,
        by rw [h1,h2]; exact he⟩⟩
  · rintro ⟨i,hi,hil,h⟩
    rcases h with h | ⟨hh,h⟩
    · exact ⟨i-1,by change i-1 < l+(d-l); omega,by
        change Pair a b (i-1) (i-1+1)
        simpa only [show i-1+1 = i by omega] using h⟩
    · exact ⟨i+l-1,by change i+l-1 < l+(d-l); omega,by
        change Pair a b (i+l-1) (i+l-1+1)
        simpa only [show i+l-1+1 = i+l by omega] using h⟩

end E583
