import WaleckiCore

/-! A common-pivot Walecki switch and exact clipping criterion on 2*m vertices.
The prior WaleckiCore file certifies the starting zigzag rows.  All common-pivot,
spoke permutation and clipping arguments below are new to this checkpoint. -/
namespace E583.Pivot

set_option maxHeartbeats 3000000

def mid (i : Nat) : Nat := 2*i-1
def last (m : Nat) : Nat := 2*m-1

/-- Reverse both arms independently, leaving their shared pivot fixed. -/
def flipPos (c s t : Nat) : Nat :=
  if t < c then c-1-t else if t = c then c else c+1+s-t

theorem flip_le {c s t : Nat} (hc : c ≤ s) (ht : t ≤ s) :
    flipPos c s t ≤ s := by
  unfold flipPos; split <;> (try split) <;> omega

theorem flip_invol {c s t : Nat} (_hc : c ≤ s) (ht : t ≤ s) :
    flipPos c s (flipPos c s t) = t := by
  unfold flipPos
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem flip_ne_mid {c s t : Nat} (_hc : c ≤ s) (ht : t ≤ s) :
    flipPos c s t ≠ c ↔ t ≠ c := by
  unfold flipPos; split <;> (try split) <;> omega

theorem flip_adj {c s t : Nat} (ht : t < s) (ha : t ≠ c) (hb : t+1 ≠ c) :
    flipPos c s (t+1)+1 = flipPos c s t := by
  unfold flipPos; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem z_zero_at {m i : Nat} (hi : 1 ≤ i) :
    z m i (mid i) = 0 := by
  have hodd : mid i % 2 ≠ 0 := by unfold mid; omega
  have half : mid i / 2 < i := by unfold mid; omega
  simp only [z,hodd,if_false,half,if_true]
  unfold mid
  omega

theorem z_zero_iff {m i t : Nat} (hi : 1 ≤ i) (him : i ≤ m) (ht : t < 2*m) :
    z m i t = 0 ↔ t = mid i := by
  constructor
  · intro h
    exact z_inj hi him ht (by unfold mid; omega) (h.trans (z_zero_at hi).symm)
  · rintro rfl
    exact z_zero_at hi

def row (m i t : Nat) : Nat := z m i (flipPos (mid i) (last m) t)

def RowStep (m i a b : Nat) : Prop :=
  ∃ t, t < last m ∧ Pair a b (row m i t) (row m i (t+1))

def Complete (m a b : Nat) : Prop := a < 2*m ∧ b < 2*m ∧ a ≠ b

def Spoke (m i a b : Nat) : Prop :=
  Pair a b i 0 ∨ (i < m ∧ Pair a b 0 (i+m))

theorem row_lt {m i t : Nat} (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ last m) :
    row m i t < 2*m := by
  apply z_bound hi him
  have h := flip_le (by unfold mid last; omega : mid i ≤ last m) ht
  exact Nat.lt_of_le_of_lt h (by unfold last; omega)

theorem row_injective {m i t u : Nat} (hi : 1 ≤ i) (him : i ≤ m)
    (ht : t ≤ last m) (hu : u ≤ last m) (h : row m i t = row m i u) :
    t = u := by
  have hc : mid i ≤ last m := by unfold mid last; omega
  have ht' := flip_le hc ht
  have hu' := flip_le hc hu
  unfold row at h
  have e := z_inj hi him (Nat.lt_of_le_of_lt ht' (by unfold last; omega))
    (Nat.lt_of_le_of_lt hu' (by unfold last; omega)) h
  rw [← flip_invol hc ht, ← flip_invol hc hu, e]

theorem row_mid {m i : Nat} (hi : 1 ≤ i) :
    row m i (mid i) = 0 := by simp [row,flipPos,z_zero_at hi]

theorem row_zero_iff {m i t : Nat} (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ last m) :
    row m i t = 0 ↔ t = mid i := by
  constructor
  · intro he
    exact row_injective hi him ht (by unfold mid last; omega) (he.trans (row_mid hi).symm)
  · rintro rfl
    exact row_mid hi

theorem row_before_mid {m i : Nat} (hi : 1 ≤ i) :
    row m i (mid i-1) = i := by
  have hh : mid i-1 < mid i := by unfold mid; omega
  simp only [row, flipPos, hh, if_true, Nat.sub_self, z_first]

theorem row_after_mid {m i : Nat} (hi : 1 ≤ i) (him : i < m) :
    row m i (mid i+1) = i+m := by
  have hlt : ¬mid i+1 < mid i := by omega
  have hne : mid i+1 ≠ mid i := by omega
  simp only [row,flipPos,hlt,if_false,hne,Nat.add_sub_cancel_left]
  exact z_last_interior hi him

theorem rowstep_complete {m i a b : Nat} (hi : 1 ≤ i) (him : i ≤ m)
    (h : RowStep m i a b) : Complete m a b := by
  obtain ⟨t,ht,he⟩ := h
  have ha := row_lt hi him (Nat.le_of_lt ht)
  have hb := row_lt hi him (show t+1 ≤ last m by omega)
  have hn : row m i t ≠ row m i (t+1) := by
    intro h
    have := row_injective hi him (Nat.le_of_lt ht) (show t+1 ≤ last m by omega) h
    omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by omega⟩

theorem rowstep_equiv {m i a b : Nat} (hi : 1 ≤ i) (him : i ≤ m) :
    RowStep m i a b ↔ (a ≠ 0 ∧ b ≠ 0 ∧ Step m i a b) ∨ Spoke m i a b := by
  have hc : mid i ≤ last m := by unfold mid last; omega
  constructor
  · rintro ⟨t,ht,h⟩
    by_cases hleft : t+1 = mid i
    · rw [show t=mid i-1 by omega, row_before_mid hi, show mid i-1+1=mid i by unfold mid; omega, row_mid hi] at h
      exact Or.inr (Or.inl h)
    by_cases hright : t = mid i
    · have hmi : i < m := by unfold mid last at *; omega
      rw [hright, row_mid hi, row_after_mid hi hmi] at h
      exact Or.inr (Or.inr ⟨hmi,h⟩)
    have hta : t ≤ last m := by omega
    have htb : t+1 ≤ last m := by omega
    have hnz₁ : row m i t ≠ 0 := fun h => hright ((row_zero_iff hi him hta).mp h)
    have hnz₂ : row m i (t+1) ≠ 0 := fun h => hleft ((row_zero_iff hi him htb).mp h)
    have hf := flip_adj ht hright hleft
    have hb := flip_le hc hta
    have hh : Step m i a b := by
      have hlast : last m < 2*m := by unfold last; omega
      refine ⟨flipPos (mid i) (last m) (t+1),by omega,?_⟩
      rw [hf]
      exact pair_flip_right.mp h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inl ⟨by assumption,by assumption,hh⟩
  · rintro (⟨ha,hb,t,ht,h⟩ | h)
    · have hta : t < last m := by unfold last; omega
      have hright : t ≠ mid i := by
        intro ht
        rw [ht,z_zero_at hi] at h
        rcases h with ⟨ha',_⟩ | ⟨_,hb'⟩ <;> contradiction
      have hleft : t+1 ≠ mid i := by
        intro ht
        rw [ht,z_zero_at hi] at h
        rcases h with ⟨_,hb'⟩ | ⟨ha',_⟩ <;> contradiction
      have hfa := flip_le hc (show t ≤ last m by omega)
      have hfb := flip_adj hta hright hleft
      refine ⟨flipPos (mid i) (last m) (t+1),by omega,?_⟩
      unfold row
      rw [hfb,flip_invol hc (show t ≤ last m by omega),
        flip_invol hc (show t+1 ≤ last m by omega)]
      exact pair_flip_right.mp h
    · rcases h with h | ⟨hm,h⟩
      · refine ⟨mid i-1,by unfold mid last; omega,?_⟩
        rw [row_before_mid hi,show mid i-1+1=mid i by unfold mid; omega,row_mid hi]
        exact h
      · refine ⟨mid i,by unfold mid last; omega,?_⟩
        rw [row_mid hi,row_after_mid hi hm]
        exact h

theorem spoke_unique {m i j a b : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (him : i ≤ m) (hjm : j ≤ m) (h : Spoke m i a b) (g : Spoke m j a b) :
    i = j := by
  rcases h with h | ⟨_,h⟩ <;> rcases g with g | ⟨_,g⟩
  all_goals have hsum := (pair_sum h).symm.trans (pair_sum g); omega

theorem rowstep_row_unique {m i j a b : Nat} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (him : i ≤ m) (hjm : j ≤ m) (h : RowStep m i a b) (g : RowStep m j a b) :
    i = j := by
  rcases (rowstep_equiv hi him).mp h with ⟨ha,hb,h⟩ | h <;>
    rcases (rowstep_equiv hj hjm).mp g with ⟨ha',hb',g⟩ | g
  · exact step_unique_row hi him hj hjm h g
  · rcases g with g | ⟨_,g⟩ <;> rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
  · rcases h with h | ⟨_,h⟩ <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
  · exact spoke_unique hi hj him hjm h g

theorem rowstep_cover {m a b : Nat} (h : Complete m a b) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ RowStep m i a b := by
  obtain ⟨ha,hb,hab⟩ := h
  by_cases hA : a = 0
  · subst a
    by_cases hin : b ≤ m
    · have hip : 1 ≤ b := by omega
      exact ⟨b, hip,hin,(rowstep_equiv hip hin).mpr (Or.inr (Or.inl (Or.inr ⟨rfl,rfl⟩)))⟩
    · have hp : 1 ≤ b-m := by omega
      have hi : b-m < m := by omega
      exact ⟨b-m,hp,by omega,(rowstep_equiv hp (by omega)).mpr
        (Or.inr (Or.inr ⟨hi,Or.inl ⟨rfl,by omega⟩⟩))⟩
  · by_cases hB : b = 0
    · subst b
      by_cases hin : a ≤ m
      · have hip : 1 ≤ a := by omega
        exact ⟨a,hip,hin,(rowstep_equiv hip hin).mpr (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)))⟩
      · have hp : 1 ≤ a-m := by omega
        have hi : a-m < m := by omega
        exact ⟨a-m,hp,by omega,(rowstep_equiv hp (by omega)).mpr
          (Or.inr (Or.inr ⟨hi,Or.inr ⟨by omega,rfl⟩⟩))⟩
    · obtain ⟨i,hi,him,hs⟩ := step_covers ha hb hab
      exact ⟨i,hi,him,(rowstep_equiv hi him).mpr (Or.inl ⟨hA,hB,hs⟩)⟩

theorem rowstep_pos_unique {m i a b t u : Nat} (hi : 1 ≤ i) (him : i ≤ m)
    (ht : t < last m) (hu : u < last m)
    (h : Pair a b (row m i t) (row m i (t+1)))
    (g : Pair a b (row m i u) (row m i (u+1))) : t = u := by
  rcases pair_trans h g with ⟨h,_⟩ | ⟨h,g⟩
  · exact row_injective hi him (by omega) (by omega) h
  · have ht' : t = u+1 := row_injective hi him (by omega) (by omega) h
    have hu' : t+1 = u := row_injective hi him (by omega) (by omega) g
    omega

theorem row_left_end {m i : Nat} (hi : 1 ≤ i) :
    row m i 0 = 2*i-1 := by
  have hc : 0 < mid i := by unfold mid; omega
  simp only [row,flipPos,hc,if_true,Nat.sub_zero]
  have he : (mid i-1)%2 = 0 := by unfold mid; omega
  simp only [z,he,if_true]
  unfold mid; omega

theorem row_left_next {m i : Nat} (hi : 2 ≤ i) :
    row m i 1 = 1 := by
  have hc : 1 < mid i := by unfold mid; omega
  simp only [row,flipPos,hc,if_true]
  have he : (mid i-1-1)%2 ≠ 0 := by unfold mid; omega
  have hI : (mid i-1-1)/2 < i := by unfold mid; omega
  simp only [z,he,if_false,hI,if_true]
  unfold mid; omega

theorem row_left_next_one (m : Nat) : row m 1 1 = 0 := by
  have h := row_mid (m:=m) (i:=1) (by decide)
  exact h

theorem row_right_end_last {m : Nat} (hm : 1 ≤ m) :
    row m m (last m) = 0 :=
  row_mid hm

theorem row_right_prev_last {m : Nat} (hm : 1 ≤ m) :
    row m m (last m-1) = m :=
  row_before_mid hm

theorem row_right_end {m i : Nat} (hi : 1 ≤ i) (him : i < m) :
    row m i (last m) = 2*i := by
  have hc : mid i < last m := by unfold mid last; omega
  have hlt : ¬last m < mid i := by omega
  have hne : last m ≠ mid i := by omega
  have hf : mid i+1+last m-last m = mid i+1 := by omega
  simp only [row,flipPos,hlt,if_false,hne,hf]
  have he : (mid i+1)%2 = 0 := by unfold mid; omega
  simp only [z,he,if_true]
  unfold mid; omega

theorem row_right_prev {m i : Nat} (hi : 1 ≤ i) (him : i < m) :
    row m i (last m-1) = 2*m-1 := by
  have hc : mid i < last m-1 := by unfold mid last; omega
  have hlt : ¬last m-1 < mid i := by omega
  have hne : last m-1 ≠ mid i := by omega
  have hf : mid i+1+last m-(last m-1) = mid i+2 := by omega
  simp only [row,flipPos,hlt,if_false,hne,hf]
  have he : (mid i+2)%2 ≠ 0 := by unfold mid; omega
  have hl : ¬ (mid i+2)/2 < i := by unfold mid; omega
  simp only [z,he,if_false,hl]
  unfold mid; omega

def Terminal (m a b : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ m ∧
    (Pair a b (row m i 0) (row m i 1) ∨
     Pair a b (row m i (last m-1)) (row m i (last m)))

def DoubleBrush (m a b : Nat) : Prop :=
  Pair a b 0 1 ∨ Pair a b 0 m ∨
  (∃ k, 2 ≤ k ∧ k ≤ m ∧ Pair a b (2*k-1) 1) ∨
  (∃ k, 1 ≤ k ∧ k < m ∧ Pair a b (2*k) (2*m-1))

theorem terminal_equiv {m a b : Nat} (hm : 1 ≤ m) :
    Terminal m a b ↔ DoubleBrush m a b := by
  constructor
  · rintro ⟨i,hi,him,h | h⟩
    · rw [row_left_end hi] at h
      by_cases e : i=1
      · subst i
        rw [row_left_next_one] at h
        exact Or.inl (pair_flip_right.mp h)
      · rw [row_left_next (by omega : 2 ≤ i)] at h
        exact Or.inr (Or.inr (Or.inl ⟨i, by omega,him,h⟩))
    · by_cases e : i=m
      · subst i
        rw [row_right_prev_last hm,row_right_end_last hm] at h
        exact Or.inr (Or.inl (pair_flip_right.mp h))
      · have hj : i < m := by omega
        rw [row_right_prev hi hj,row_right_end hi hj] at h
        exact Or.inr (Or.inr (Or.inr ⟨i,hi,hj,pair_flip_right.mp h⟩))
  · rintro (h | h | ⟨i,hi,him,h⟩ | ⟨i,hi,him,h⟩)
    · refine ⟨1,by decide,hm,Or.inl ?_⟩
      rw [row_left_end (by decide : 1 ≤ 1),row_left_next_one]
      exact pair_flip_right.mp h
    · refine ⟨m,hm,by omega,Or.inr ?_⟩
      rw [row_right_prev_last hm,row_right_end_last hm]
      exact pair_flip_right.mp h
    · refine ⟨i,by omega,him,Or.inl ?_⟩
      rw [row_left_end (by omega : 1 ≤ i),row_left_next hi]
      exact h
    · refine ⟨i,hi,by omega,Or.inr ?_⟩
      rw [row_right_prev hi him,row_right_end hi him]
      exact pair_flip_right.mp h

theorem terminal_position {m i a b t : Nat} (hi : 1 ≤ i) (him : i ≤ m)
    (ht : t < last m) (he : Pair a b (row m i t) (row m i (t+1)))
    (h : Terminal m a b) : t=0 ∨ t=last m-1 := by
  obtain ⟨j,hj,hjm,h | h⟩ := h
  · have hz : 0 < last m := by unfold last; omega
    have heq := rowstep_row_unique hi hj him hjm ⟨t,ht,he⟩ ⟨0,hz,h⟩
    subst j
    exact Or.inl (rowstep_pos_unique hi him ht hz he h)
  · have hz : last m-1 < last m := by unfold last; omega
    have hh : last m-1+1=last m := by omega
    have h' : RowStep m j a b := ⟨last m-1,hz,(by simpa only [hh] using h)⟩
    have heq := rowstep_row_unique hi hj him hjm ⟨t,ht,he⟩ h'
    subst j
    exact Or.inr (rowstep_pos_unique hi him ht hz he (by simpa only [hh] using h))

def leftCut (F : Nat → Nat → Bool) (m i : Nat) : Nat :=
  if F (row m i 0) (row m i 1) then 1 else 0
def rightCut (F : Nat → Nat → Bool) (m i : Nat) : Nat :=
  if F (row m i (last m-1)) (row m i (last m)) then 1 else 0
def clipLast (F : Nat → Nat → Bool) (m i : Nat) : Nat :=
  last m - leftCut F m i - rightCut F m i

def clipRow (F : Nat → Nat → Bool) (m i t : Nat) : Nat :=
  row m i (t + leftCut F m i)

def ClipStep (F : Nat → Nat → Bool) (m i a b : Nat) : Prop :=
  ∃ t, t < clipLast F m i ∧ Pair a b (clipRow F m i t) (clipRow F m i (t+1))

def Sym (F : Nat → Nat → Bool) : Prop :=
  ∀ a b, F a b = F b a

def Admissible (F : Nat → Nat → Bool) (m : Nat) : Prop :=
  ∀ a b, Complete m a b → F a b = true → DoubleBrush m a b

def GEdge (F : Nat → Nat → Bool) (m a b : Nat) : Prop :=
  Complete m a b ∧ F a b = false

theorem pair_bool {a b u v : Nat} {F : Nat → Nat → Bool} (hs : Sym F)
    (h : Pair a b u v) : F a b = F u v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact hs _ _

theorem leftCut_le (F : Nat → Nat → Bool) (m i : Nat) :
    leftCut F m i ≤ 1 := by unfold leftCut; split <;> omega

theorem rightCut_le (F : Nat → Nat → Bool) (m i : Nat) :
    rightCut F m i ≤ 1 := by unfold rightCut; split <;> omega

theorem clip_nonempty {F : Nat → Nat → Bool} {m i : Nat} (hm : 2 ≤ m) :
    1 ≤ clipLast F m i := by
  have h1 := leftCut_le F m i
  have h2 := rightCut_le F m i
  unfold clipLast last; omega

theorem clip_index_le {F : Nat → Nat → Bool} {m i t : Nat} (hm : 2 ≤ m)
    (ht : t ≤ clipLast F m i) : t + leftCut F m i ≤ last m := by
  have h1 := leftCut_le F m i
  have h2 := rightCut_le F m i
  have hs : 3 ≤ last m := by unfold last; omega
  unfold clipLast at ht
  omega

theorem clip_vertex_bounds {F : Nat → Nat → Bool} {m i t : Nat} (hm : 2 ≤ m)
    (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ clipLast F m i) :
    clipRow F m i t < 2*m := row_lt hi him (clip_index_le hm ht)

theorem clip_vertex_injective {F : Nat → Nat → Bool} {m i t u : Nat} (hm : 2 ≤ m)
    (hi : 1 ≤ i) (him : i ≤ m) (ht : t ≤ clipLast F m i) (hu : u ≤ clipLast F m i)
    (he : clipRow F m i t = clipRow F m i u) : t=u := by
  have h := row_injective hi him (clip_index_le hm ht) (clip_index_le hm hu) he
  omega

theorem clipstep_equiv {F : Nat → Nat → Bool} {m i a b : Nat} (hm : 2 ≤ m)
    (hi : 1 ≤ i) (him : i ≤ m) (hs : Sym F) (hd : Admissible F m) :
    ClipStep F m i a b ↔ RowStep m i a b ∧ F a b = false := by
  have hl := leftCut_le F m i
  have hr := rightCut_le F m i
  have hs' : 3 ≤ last m := by unfold last; omega
  constructor
  · rintro ⟨t,ht,he⟩
    have hIn := ht
    unfold clipLast at hIn
    let u := t+leftCut F m i
    have hu : u < last m := by unfold u; omega
    have hNR : u + rightCut F m i < last m := by unfold u; omega
    have hstep : Pair a b (row m i u) (row m i (u+1)) := by
      simpa only [clipRow,u, Nat.add_assoc, Nat.add_comm 1 (leftCut F m i)] using he
    refine ⟨⟨u,hu,hstep⟩,?_⟩
    cases e : F a b
    · rfl
    have hd' := hd a b (rowstep_complete hi him ⟨u,hu,hstep⟩) e
    rcases terminal_position hi him hu hstep ((terminal_equiv (by omega)).mpr hd') with h | h
    · have hpair : Pair a b (row m i 0) (row m i 1) := by simpa only [h] using hstep
      have hf := (pair_bool hs hpair).symm.trans e
      have hcut : leftCut F m i=1 := by simp [leftCut,hf]
      unfold u at h; omega
    · have hpair : Pair a b (row m i (last m-1)) (row m i (last m)) := by
        simpa only [h,show last m-1+1=last m by omega] using hstep
      have hf := (pair_bool hs hpair).symm.trans e
      have hcut : rightCut F m i=1 := by simp [rightCut,hf]
      omega
  · rintro ⟨⟨u,hu,h⟩,hf⟩
    have hL : leftCut F m i ≤ u := by
      by_cases he : u=0
      · subst u
        have hf' := (pair_bool hs h).symm.trans hf
        simp [leftCut,hf']
      · omega
    have hR : u+rightCut F m i < last m := by
      by_cases he : u=last m-1
      · subst u
        have he' : last m-1+1=last m := by omega
        rw [he'] at h
        have hf' := (pair_bool hs h).symm.trans hf
        simpa [rightCut,hf'] using hu
      · omega
    refine ⟨u-leftCut F m i,by unfold clipLast; omega,?_⟩
    change Pair a b (row m i (u-leftCut F m i+leftCut F m i))
      (row m i (u-leftCut F m i+1+leftCut F m i))
    rw [show u-leftCut F m i+leftCut F m i=u by omega,
      show u-leftCut F m i+1+leftCut F m i=u+1 by omega]
    exact h

/-- A constructive partition of every edge into exactly one indexed simple path.
There are m nonempty rows; no completeness claim for other missing-edge patterns. -/
theorem double_brush_decomposition {F : Nat → Nat → Bool} {m : Nat}
    (hm : 2 ≤ m) (hs : Sym F) (hd : Admissible F m) :
    (∀ i, 1 ≤ i → i ≤ m →
      1 ≤ clipLast F m i ∧
      (∀ t, t ≤ clipLast F m i → clipRow F m i t < 2*m) ∧
      (∀ t u, t ≤ clipLast F m i → u ≤ clipLast F m i →
        clipRow F m i t = clipRow F m i u → t=u)) ∧
    (∀ a b, GEdge F m a b ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ ClipStep F m i a b) ∧
    (∀ i j a b, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      ClipStep F m i a b → ClipStep F m j a b → i = j) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi him
    exact ⟨clip_nonempty hm,fun t ht => clip_vertex_bounds hm hi him ht,
      fun t u ht hu h => clip_vertex_injective hm hi him ht hu h⟩
  · intro a b
    constructor
    · rintro ⟨h,hf⟩
      obtain ⟨i,hi,him,h⟩ := rowstep_cover h
      exact ⟨i,hi,him,(clipstep_equiv hm hi him hs hd).mpr ⟨h,hf⟩⟩
    · rintro ⟨i,hi,him,h⟩
      obtain ⟨hr,hf⟩ := (clipstep_equiv hm hi him hs hd).mp h
      exact ⟨rowstep_complete hi him hr,hf⟩
  · intro i j a b hi him hj hjm h g
    exact rowstep_row_unique hi hj him hjm
      ((clipstep_equiv hm hi him hs hd).mp h).1
      ((clipstep_equiv hm hj hjm hs hd).mp g).1


/-- Usual cyclic adjacency on the finite list of labels 0,...,n-1. -/
def Consecutive (n a b : Nat) : Prop :=
  a+1=b ∨ b+1=a ∨ a+(n-1)=b ∨ b+(n-1)=a

/-- A cyclic position cannot have three distinct neighbors.  We need only this
local obstruction, not any claim about a Hamilton circuit in the original graph. -/
theorem cannot_have_three_cyclic_neighbors {n a b c d : Nat}
    (hn : 3 ≤ n) (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (hab : Consecutive n a b) (hac : Consecutive n a c) (had : Consecutive n a d) :
    False := by
  rcases hab with ha' | ha' | ha' | ha' <;>
  rcases hac with hb' | hb' | hb' | hb' <;>
  rcases had with hc' | hc' | hc' | hc' <;> omega

/-- By exhibiting a degree-three vertex in the missing-edge graph, every
cyclic labeling has a nonconsecutive missing pair (the literal H3 premise). -/
theorem literal_H3_label_obstruction {F : Nat → Nat → Bool} {m n a b c d : Nat}
    (hn : 3 ≤ n) (haa : a<2*m) (hbb : b<2*m) (hcc : c<2*m) (hdd : d<2*m)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (fb : F a b=true) (fc : F a c=true) (fd : F a d=true)
    (e : Nat → Nat) (eb : ∀ v, v<2*m → e v<n)
    (ei : ∀ v w, v<2*m → w<2*m → e v=e w → v=w) :
    ∃ x y, x<2*m ∧ y<2*m ∧ x≠y ∧ ¬Consecutive n (e x) (e y) ∧ F x y=true := by
  classical
  by_cases H1 : Consecutive n (e a) (e b)
  · by_cases H2 : Consecutive n (e a) (e c)
    · by_cases H3 : Consecutive n (e a) (e d)
      · exact False.elim (cannot_have_three_cyclic_neighbors hn (eb a haa) (eb b hbb)
          (eb c hcc) (eb d hdd) (fun h => hbc (ei b c hbb hcc h))
          (fun h => hbd (ei b d hbb hdd h)) (fun h => hcd (ei c d hcc hdd h)) H1 H2 H3)
      · exact ⟨a,d,haa,hdd,had,H3,fd⟩
    · exact ⟨a,c,haa,hcc,hac,H2,fc⟩
  · exact ⟨a,b,haa,hbb,hab,H1,fb⟩

theorem brush_sym {m a b : Nat} : DoubleBrush m a b ↔ DoubleBrush m b a := by
  constructor
  · rintro (h | h | ⟨k,hk,hk',h⟩ | ⟨k,hk,hk',h⟩)
    · exact Or.inl (pair_flip.mp h)
    · exact Or.inr (Or.inl (pair_flip.mp h))
    · exact Or.inr (Or.inr (Or.inl ⟨k,hk,hk',pair_flip.mp h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,hk,hk',pair_flip.mp h⟩))
  · rintro (h | h | ⟨k,hk,hk',h⟩ | ⟨k,hk,hk',h⟩)
    · exact Or.inl (pair_flip.mp h)
    · exact Or.inr (Or.inl (pair_flip.mp h))
    · exact Or.inr (Or.inr (Or.inl ⟨k,hk,hk',pair_flip.mp h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,hk,hk',pair_flip.mp h⟩))

theorem brush_off_two {m x : Nat} (hm : 4 ≤ m)
    (hxlast : x≠2*m-1) : ¬ DoubleBrush m 2 x := by
  unfold DoubleBrush Pair
  rintro (h | h | ⟨k,hk,hk',h⟩ | ⟨k,hk,hk',h⟩)
  all_goals rcases h with h | h <;> omega

theorem brush_off_three_top {m : Nat} (hm : 4 ≤ m) : ¬ DoubleBrush m 3 (2*m-1) := by
  unfold DoubleBrush Pair
  rintro (h | h | ⟨k,hk,hk',h⟩ | ⟨k,hk,hk',h⟩)
  all_goals rcases h with h | h <;> omega

theorem not_deleted {F : Nat → Nat → Bool} {m a b : Nat} (hd : Admissible F m)
    (h : Complete m a b) (hb : ¬DoubleBrush m a b) : GEdge F m a b := by
  refine ⟨h,?_⟩
  cases e : F a b
  · rfl
  · exact False.elim (hb (hd a b h e))

/-- Explicit 2-step routes from vertex 2: a universal shallow spanning tree
for every permitted deletion mask. -/
theorem brush_connected_from_two {F : Nat → Nat → Bool} {m x : Nat} (hm : 4 ≤ m)
    (hx : x<2*m) (hd : Admissible F m) :
    x=2 ∨ GEdge F m 2 x ∨ (GEdge F m 2 3 ∧ GEdge F m 3 x) := by
  by_cases ht : x=2
  · exact Or.inl ht
  by_cases hl : x=2*m-1
  · subst x
    exact Or.inr (Or.inr ⟨
      not_deleted hd ⟨by omega,by omega,by decide⟩ (brush_off_two hm (by omega)),
      not_deleted hd ⟨by omega,by omega,by omega⟩ (brush_off_three_top hm)⟩)
  · exact Or.inr (Or.inl (not_deleted hd ⟨by omega,hx,by omega⟩ (brush_off_two hm hl)))

theorem brush_degree_at_least_three {F : Nat → Nat → Bool} {m : Nat} (hm : 4 ≤ m)
    (hd : Admissible F m) : GEdge F m 2 0 ∧ GEdge F m 2 1 ∧ GEdge F m 2 3 := by
  constructor
  · exact not_deleted hd ⟨by omega,by omega,by decide⟩ (brush_off_two hm (by omega))
  constructor
  · exact not_deleted hd ⟨by omega,by omega,by decide⟩ (brush_off_two hm (by omega))
  · exact not_deleted hd ⟨by omega,by omega,by decide⟩ (brush_off_two hm (by omega))

/-- A full terminal deletion: in addition to forcing the literal H3 obstruction,
it misses three disjoint edges (0,m), (1,3), (2,2*m-1), so the graph cannot
contain a clique on 2*m-2 vertices. -/
noncomputable def eraseAll (m a b : Nat) : Bool :=
  open Classical in if DoubleBrush m a b then true else false

theorem eraseAll_sym (m : Nat) : Sym (eraseAll m) := by
  intro a b
  by_cases h : DoubleBrush m a b
  · have h' : DoubleBrush m b a := brush_sym.mp h
    simp [eraseAll,h,h']
  · have h' : ¬DoubleBrush m b a := fun h' => h (brush_sym.mp h')
    simp [eraseAll,h,h']

theorem eraseAll_admissible (m : Nat) : Admissible (eraseAll m) m := by
  intro a b _ h
  unfold eraseAll at h
  split at h
  · assumption
  · contradiction

theorem eraseAll_three_at_one {m : Nat} (hm : 4 ≤ m) :
    eraseAll m 1 0 = true ∧ eraseAll m 1 3 = true ∧ eraseAll m 1 5 = true := by
  have h0 : DoubleBrush m 1 0 := Or.inl (Or.inr ⟨rfl,rfl⟩)
  have h3 : DoubleBrush m 1 3 := Or.inr (Or.inr (Or.inl ⟨2,by decide,by omega,Or.inr ⟨rfl,rfl⟩⟩))
  have h5 : DoubleBrush m 1 5 := Or.inr (Or.inr (Or.inl ⟨3,by decide,by omega,Or.inr ⟨rfl,rfl⟩⟩))
  simp [eraseAll,h0,h3,h5]

theorem eraseAll_disjoint_missing {m : Nat} (hm : 4 ≤ m) :
    eraseAll m 0 m = true ∧ eraseAll m 1 3 = true ∧ eraseAll m 2 (2*m-1) = true := by
  have h0 : DoubleBrush m 0 m := Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))
  have h2 : DoubleBrush m 2 (2*m-1) :=
    Or.inr (Or.inr (Or.inr ⟨1,by decide,by omega,Or.inl ⟨rfl,rfl⟩⟩))
  have h3 := (eraseAll_three_at_one hm).2.1
  exact ⟨by simp [eraseAll,h0],h3,by simp [eraseAll,h2]⟩

theorem eraseAll_H3_premise {m n : Nat} (hm : 4 ≤ m) (hn : 3 ≤ n)
    (e : Nat → Nat) (eb : ∀ v, v<2*m → e v<n)
    (ei : ∀ v w, v<2*m → w<2*m → e v=e w → v=w) :
    ∃ x y, x<2*m ∧ y<2*m ∧ x≠y ∧ ¬Consecutive n (e x) (e y) ∧ ¬GEdge (eraseAll m) m x y := by
  obtain ⟨f0,f3,f5⟩ := eraseAll_three_at_one hm
  obtain ⟨x,y,hx,hy,hxy,hnc,hf⟩ := literal_H3_label_obstruction hn
    (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    f0 f3 f5 e eb ei
  exact ⟨x,y,hx,hy,hxy,hnc,fun h => by have g := h.2; rw [hf] at g; contradiction⟩

#print axioms double_brush_decomposition
#print axioms brush_connected_from_two
#print axioms brush_degree_at_least_three
#print axioms eraseAll_H3_premise
#print axioms eraseAll_disjoint_missing

end E583.Pivot
