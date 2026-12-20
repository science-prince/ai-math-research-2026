import Lean

/-! Direct arithmetic verification of the Walecki rim on (2l) vertices.
    This deliberately uses Lean core only. -/
namespace E583

def Pair (a b u v : Nat) : Prop := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

theorem pair_flip {a b u v : Nat} : Pair a b u v ↔ Pair b a u v := by
  unfold Pair
  constructor <;> intro h <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩

theorem pair_flip_right {a b u v : Nat} : Pair a b u v ↔ Pair a b v u := by
  exact or_comm

theorem pair_sum {a b u v : Nat} (h : Pair a b u v) : a + b = u + v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem pair_trans {a b u v x y : Nat} (h : Pair a b u v) (h' : Pair a b x y) :
    Pair u v x y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h'
  · exact pair_flip.mp h'

/-- The zigzag row `i,i−1,i+1,i−2,…,i+l−1,i+l`, with the odd positions reduced modulo `2*l`. -/
def z (l i t : Nat) : Nat :=
  if t % 2 = 0 then i + t/2
  else if t/2 < i then i - 1 - t/2 else 2*l + i - 1 - t/2

theorem z_bound {l i t : Nat} (hi : 1 ≤ i) (hl : i ≤ l) (ht : t < 2*l) :
    z l i t < 2*l := by
  unfold z
  split
  · omega
  · split <;> omega

theorem z_inj {l i t u : Nat} (hi : 1 ≤ i) (hl : i ≤ l)
    (ht : t < 2*l) (hu : u < 2*l) (he : z l i t = z l i u) : t = u := by
  unfold z at he
  split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> omega

theorem z_first (l i : Nat) : z l i 0 = i := by simp [z]
theorem z_second {l i : Nat} (hi : 1 ≤ i) : z l i 1 = i-1 := by
  have h : i ≠ 0 := by omega
  simp [z,h]
theorem z_penultimate {l i : Nat} (hl : 1 ≤ l) : z l i (2*l-2) = i+l-1 := by
  have hm : (2*l-2)%2 = 0 := by omega
  simp only [z, hm, if_true]
  omega
theorem z_last_interior {l i : Nat} (hi : 1 ≤ i) (hl : i < l) :
    z l i (2*l-1) = i+l := by
  have hm : (2*l-1)%2 ≠ 0 := by omega
  have h' : ¬ (2*l-1)/2 < i := by omega
  simp only [z, hm, if_false, h']
  omega
theorem z_last_wrap {l : Nat} (hl : 1 ≤ l) : z l l (2*l-1) = 0 := by
  have hm : (2*l-1)%2 ≠ 0 := by omega
  have h' : (2*l-1)/2 < l := by omega
  simp only [z, hm, if_false, h', if_true]
  omega

theorem z_step_sum {l i t : Nat} (hi : 1 ≤ i) (hl : i ≤ l) (ht : t+1 < 2*l) :
    (z l i t + z l i (t+1) = 2*i-1 ∨ z l i t + z l i (t+1) = 2*i-1+2*l) ∨
    (z l i t + z l i (t+1) = 2*i ∨ z l i t + z l i (t+1) = 2*i+2*l) := by
  unfold z
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `Step l i a b` means the unordered rim edge `ab` is consecutive on row `i`. -/
def Step (l i a b : Nat) : Prop :=
  ∃ t, t+1 < 2*l ∧ Pair a b (z l i t) (z l i (t+1))

theorem step_unique_row {l i j a b : Nat}
    (hi : 1 ≤ i) (hil : i ≤ l) (hj : 1 ≤ j) (hjl : j ≤ l)
    (h1 : Step l i a b) (h2 : Step l j a b) : i = j := by
  obtain ⟨t,ht,he⟩ := h1
  obtain ⟨u,hu,hf⟩ := h2
  have hsum := (pair_sum he).symm.trans (pair_sum hf)
  have hst := z_step_sum hi hil ht
  have hsu := z_step_sum hj hjl hu
  omega

theorem step_unique_position {l i a b t u : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (ht : t+1 < 2*l) (hu : u+1 < 2*l)
    (he : Pair a b (z l i t) (z l i (t+1))) (hf : Pair a b (z l i u) (z l i (u+1))) :
    t = u := by
  rcases pair_trans he hf with ⟨h,_⟩ | ⟨h,g⟩
  · exact z_inj hi hil (by omega) (by omega) h
  · have h' : t = u+1 := z_inj hi hil (by omega) hu h
    have g' : t+1 = u := z_inj hi hil ht (by omega) g
    omega

theorem step_vertices {l i a b : Nat} (hi : 1 ≤ i) (hil : i ≤ l)
    (h : Step l i a b) : a < 2*l ∧ b < 2*l ∧ a ≠ b := by
  obtain ⟨t,ht,he⟩ := h
  have hb := z_bound hi hil ht
  have ha := z_bound hi hil (by omega : t < 2*l)
  have hn : z l i t ≠ z l i (t+1) := by
    intro h
    have := z_inj hi hil (by omega) ht h
    omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem step_covers_ordered {l a b : Nat} (hab : a < b) (hb : b < 2*l) :
    ∃ i, 1 ≤ i ∧ i ≤ l ∧ Step l i a b := by
  let s := if a+b ≤ 2*l then a+b else a+b-2*l
  have hs : s = a+b ∨ s+2*l = a+b := by unfold s; split <;> omega
  have hr : 1 ≤ s ∧ s ≤ 2*l := by unfold s; split <;> omega
  let i := (s+1)/2
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hil : i ≤ l := by dsimp [i]; omega
  have hste : s = 2*i-1 ∨ s = 2*i := by dsimp [i]; omega
  refine ⟨i,hi,hil,?_⟩
  rcases hs with hs | hs <;> rcases hste with hs' | hs'
  · let t := 2*(b-i)
    have ht : t+1 < 2*l := by dsimp [t]; omega
    refine ⟨t,ht,Or.inr ⟨?_,?_⟩⟩
    · have h0 : (t+1)%2 ≠ 0 := by dsimp [t]; omega
      have h1 : (t+1)/2 < i := by dsimp [t]; omega
      simp only [z,h0,if_false,h1,if_true]
      dsimp [t]; omega
    · have h0 : t%2 = 0 := by dsimp [t]; omega
      simp only [z,h0,if_true]
      dsimp [t]; omega
  · let t := 2*(b-i-1)+1
    have ht : t+1 < 2*l := by dsimp [t]; omega
    refine ⟨t,ht,Or.inl ⟨?_,?_⟩⟩
    · have h0 : t%2 ≠ 0 := by dsimp [t]; omega
      have h1 : t/2<i := by dsimp [t]; omega
      simp only [z,h0,if_false,h1,if_true]
      dsimp [t]; omega
    · have h0 : (t+1)%2 = 0 := by dsimp [t]; omega
      simp only [z,h0,if_true]
      dsimp [t]; omega
  · let t := 2*(a-i)
    have ht : t+1 < 2*l := by dsimp [t]; omega
    refine ⟨t,ht,Or.inl ⟨?_,?_⟩⟩
    · have h0 : t%2 = 0 := by dsimp [t]; omega
      simp only [z,h0,if_true]
      dsimp [t]; omega
    · have h0 : (t+1)%2 ≠ 0 := by dsimp [t]; omega
      have h1 : ¬ (t+1)/2 < i := by dsimp [t]; omega
      simp only [z,h0,if_false,h1]
      dsimp [t]; omega
  · let t := 2*(a-i-1)+1
    have ht : t+1 < 2*l := by dsimp [t]; omega
    refine ⟨t,ht,Or.inr ⟨?_,?_⟩⟩
    · have h0 : (t+1)%2 = 0 := by dsimp [t]; omega
      simp only [z,h0,if_true]
      dsimp [t]; omega
    · have h0 : t%2 ≠ 0 := by dsimp [t]; omega
      have h1 : ¬ t/2 < i := by dsimp [t]; omega
      simp only [z,h0,if_false,h1]
      dsimp [t]; omega

theorem step_covers {l a b : Nat} (ha : a < 2*l) (hb : b < 2*l) (h : a ≠ b) :
    ∃ i, 1 ≤ i ∧ i ≤ l ∧ Step l i a b := by
  by_cases h' : a < b
  · exact step_covers_ordered h' hb
  · obtain ⟨i,hi,hil,t,ht,he⟩ := step_covers_ordered (by omega : b < a) ha
    exact ⟨i,hi,hil,t,ht,pair_flip.mp he⟩

end E583
