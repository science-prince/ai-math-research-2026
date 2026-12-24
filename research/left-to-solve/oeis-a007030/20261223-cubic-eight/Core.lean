import Lean

namespace CubicEight

/-- Token 0 is the left endpoint, r the right, and 0<i<r the ear
    joining slots i-1 and i. Slots run from 0 through r-1. -/
def active (r : Nat) (S : Nat → Prop) (L R : Prop) (i : Nat) : Prop :=
  i ≤ r ∧ (if i = 0 then L else if i = r then R else S i)

def allowed (r i j : Nat) : Prop :=
  j < r ∧ (if i = 0 then j = 0 else if i = r then j + 1 = r else j + 1 = i ∨ j = i)

def matchable (r : Nat) (S : Nat → Prop) (L R : Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ i, active r S L R i → allowed r i (f i)) ∧
   ∀ i j, active r S L R i → active r S L R j → f i = f j → i = j

theorem allowed_bounds {r i j : Nat} (h : allowed r i j) : j ≤ i ∧ i ≤ j + 1 := by
  unfold allowed at h
  rcases h with ⟨_, h⟩
  split at h
  · omega
  · split at h
    · omega
    · omega

theorem all_tokens_active {r : Nat} (_hr : 0 < r) {S : Nat → Prop}
    {L R : Prop} (hl : L) (ht : R) (hs : ∀ i, 0 < i → i < r → S i)
    (i : Nat) (hi : i ≤ r) : active r S L R i := by
  unfold active
  refine ⟨hi, ?_⟩
  split
  · exact hl
  · split
    · exact ht
    · exact hs i (by omega) (by omega)

theorem impossibility {r : Nat} (hr : 0 < r) {S : Nat → Prop} {L R : Prop}
    (hl : L) (ht : R) (hs : ∀ i, 0 < i → i < r → S i) :
    ¬ matchable r S L R := by
  rintro ⟨f, hf, inj⟩
  have ha : ∀ i, i ≤ r → active r S L R i := fun i hi => all_tokens_active hr hl ht hs i hi
  have hb : ∀ i, i ≤ r → i ≤ f i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hii
      have hi : i ≤ r := by omega
      have a := (allowed_bounds (hf i (ha i hi))).1
      have b := (allowed_bounds (hf (i+1) (ha (i+1) hii))).2
      have d : f i ≠ f (i+1) := fun h => by
        have e := inj i (i+1) (ha i hi) (ha (i+1) hii) h
        omega
      have c := ih hi
      omega
  have he := (hf r (ha r (Nat.le_refl r))).1
  have hh := hb r (Nat.le_refl r)
  omega

theorem go_right {r : Nat} (hr : 0 < r) {S : Nat → Prop} {L R : Prop} (ht : ¬ R) :
    matchable r S L R := by
  refine ⟨id, ?_, ?_⟩
  · intro i hi
    simp only [id]
    have hb := hi.1
    have hn : i ≠ r := by
      intro e
      subst i
      exact ht (by simpa [active,show r ≠ 0 from by omega] using hi)
    have hlt : i < r := by omega
    unfold allowed
    refine ⟨hlt, ?_⟩
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0,hn]
  · intro i j _ _ h
    exact h

theorem go_left {r : Nat} (hr : 0 < r) {S : Nat → Prop} {L R : Prop} (hl : ¬ L) :
    matchable r S L R := by
  have hpos : ∀ {i}, active r S L R i → 0 < i := by
    intro i hi
    by_cases h : i = 0
    · subst i
      exact False.elim (hl (by simpa [active] using hi))
    · omega
  refine ⟨fun i => i - 1, ?_, ?_⟩
  · intro i hi
    have hb := hi.1
    have hp := hpos hi
    change allowed r i (i-1)
    unfold allowed
    refine ⟨by omega, ?_⟩
    simp only [show i ≠ 0 from by omega, if_false]
    split <;> omega
  · intro i j hi hj e
    have hp := hpos hi
    have hq := hpos hj
    change i-1=j-1 at e
    omega

theorem split_at_gap {r j : Nat} (hj : 0 < j) (hjr : j < r) {S : Nat → Prop}
    {L R : Prop} (gap : ¬ S j) : matchable r S L R := by
  have hneq : ∀ {i}, active r S L R i → i ≠ j := by
    intro i hi e
    subst i
    apply gap
    simpa [active,show j ≠ 0 by omega,show j ≠ r by omega] using hi.2
  refine ⟨fun i => if i < j then i else i-1, ?_, ?_⟩
  · intro i hi
    have hn := hneq hi
    have hb := hi.1
    unfold allowed
    by_cases h0 : i = 0
    · subst i
      simp [hj,show 0 < r by omega]
    · by_cases he : i = r
      · subst i
        simp [show r ≠ 0 by omega,show ¬ r < j by omega]
        omega
      · simp only [h0,he,if_false]
        split <;> omega
  · intro i k hi hk e
    have hn := hneq hi
    have hm := hneq hk
    dsimp only at e
    by_cases ei : i < j <;> by_cases ek : k < j <;> simp [ei,ek] at e <;> omega

theorem exact_path_criterion {r : Nat} (hr : 0 < r) (S : Nat → Prop) (L R : Prop) :
    matchable r S L R ↔ ¬ (L ∧ R ∧ ∀ i, 0 < i → i < r → S i) := by
  constructor
  · rintro h ⟨hl,ht,hs⟩
    exact impossibility hr hl ht hs h
  · intro h
    by_cases ht : R
    · by_cases hl : L
      · classical
        have hs : ¬ ∀ i, 0 < i → i < r → S i := fun hs => h ⟨hl,ht,hs⟩
        have hg : ∃ j, 0 < j ∧ j < r ∧ ¬ S j := by
          by_cases hh : ∃ j, 0 < j ∧ j < r ∧ ¬ S j
          · exact hh
          · apply False.elim
            apply hs
            intro j hp hq
            by_cases hs' : S j
            · exact hs'
            · exact False.elim (hh ⟨j,hp,hq,hs'⟩)
        obtain ⟨j,hj,hjr,hn⟩ := hg
        exact split_at_gap (L:=L) (R:=R) hj hjr hn
      · exact go_left hr hl
    · exact go_right hr ht

/-- If every eligible face is an ear and their adjacency is a full ring,
each selected ear can use its own distinct lower-indexed cyclic slot. -/
def ringAllowed (r i j : Nat) : Prop :=
  j < r ∧ (j = i ∨ j = (i+1) % r)

theorem ring_every_subset (r : Nat) (S : Nat → Prop) :
    ∃ f : Nat → Nat,
      (∀ i, i < r → S i → ringAllowed r i (f i)) ∧
      (∀ i j, f i = f j → i = j) := by
  exact ⟨id, fun i hi _ => ⟨hi,Or.inl rfl⟩, fun _ _ h => h⟩

theorem component_face_count (r : Nat) (hr : 0 < r) : (r-1)+2=r+1 := by omega

#print axioms allowed_bounds
#print axioms all_tokens_active
#print axioms impossibility
#print axioms go_right
#print axioms go_left
#print axioms split_at_gap
#print axioms exact_path_criterion
#print axioms ring_every_subset
#print axioms component_face_count

end CubicEight
