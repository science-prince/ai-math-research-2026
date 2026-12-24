import Init

namespace LuckyCorner

abbrev Grid := Nat → Nat → Nat

def blocked (C : Grid) (i j v : Nat) : Prop :=
  (∃ a, a < i ∧ C a j = v) ∨ (∃ b, b < j ∧ C i b = v)

def mex (C : Grid) (i j : Nat) : Prop :=
  ¬ blocked C i j (C i j) ∧ ∀ v < C i j, blocked C i j v

def outside (i j : Nat) : Prop := 3 ≤ i ∨ 3 ≤ j

def sameCorner (C D : Grid) : Prop :=
  (∀ i < 3, ∀ v, (∃ b, b < 3 ∧ C i b = v) ↔ (∃ b, b < 3 ∧ D i b = v)) ∧
  (∀ j < 3, ∀ v, (∃ a, a < 3 ∧ C a j = v) ↔ (∃ a, a < 3 ∧ D a j = v))

theorem same_mex (C D : Grid) (i j : Nat) (hC : mex C i j) (hD : mex D i j)
    (hB : ∀ v, blocked C i j v ↔ blocked D i j v) : C i j = D i j := by
  by_cases h : C i j < D i j
  · exact False.elim (hC.1 ((hB _).2 (hD.2 _ h)))
  · by_cases h' : D i j < C i j
    · exact False.elim (hD.1 ((hB _).1 (hC.2 _ h')))
    · omega

theorem blocked_forward (C D : Grid) (i j v : Nat) (h : outside i j)
    (corner : sameCorner C D)
    (hVert : ∀ a < i, outside a j → C a j = D a j)
    (hHoriz : ∀ b < j, outside i b → C i b = D i b)
    (hB : blocked C i j v) : blocked D i j v := by
  rcases hB with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
  · by_cases h' : outside a j
    · exact Or.inl ⟨a,ha,(hVert a ha h').symm.trans e⟩
    · have aj : j < 3 := Nat.lt_of_not_ge (fun hp => h' (Or.inr hp))
      have aa : a < 3 := Nat.lt_of_not_ge (fun hp => h' (Or.inl hp))
      have ii : 3 ≤ i := by rcases h with x|x <;> omega
      obtain ⟨a',a'lt,z⟩ := (corner.2 j aj v).1 ⟨a,aa,e⟩
      exact Or.inl ⟨a',by omega,z⟩
  · by_cases h' : outside i b
    · exact Or.inr ⟨b,hb,(hHoriz b hb h').symm.trans e⟩
    · have ii : i < 3 := Nat.lt_of_not_ge (fun hp => h' (Or.inl hp))
      have bb : b < 3 := Nat.lt_of_not_ge (fun hp => h' (Or.inr hp))
      have jj : 3 ≤ j := by rcases h with x|x <;> omega
      obtain ⟨b',b'lt,z⟩ := (corner.1 i ii v).1 ⟨b,bb,e⟩
      exact Or.inr ⟨b',by omega,z⟩

theorem sameCorner_comm (C D : Grid) (h : sameCorner C D) : sameCorner D C :=
  ⟨fun i hi v => (h.1 i hi v).symm, fun j hj v => (h.2 j hj v).symm⟩

theorem same_outside (C D : Grid)
    (corner : sameCorner C D)
    (axes : ∀ i j, outside i j → (i=0 ∨ j=0) → C i j = D i j)
    (hC : ∀ i j, 0 < i → 0 < j → outside i j → mex C i j)
    (hD : ∀ i j, 0 < i → 0 < j → outside i j → mex D i j) :
    ∀ i j, outside i j → C i j = D i j := by
  have aux : ∀ n i j, i+j = n → outside i j → C i j = D i j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i j nn h
      by_cases h0 : i=0 ∨ j=0
      · exact axes i j h h0
      · have vert : ∀ a<i, outside a j → C a j = D a j := by
          intro a ha ho
          exact ih (a+j) (by omega) a j rfl ho
        have horiz : ∀ b<j, outside i b → C i b = D i b := by
          intro b hb ho
          exact ih (i+b) (by omega) i b rfl ho
        apply same_mex C D i j (hC i j (by omega) (by omega) h)
          (hD i j (by omega) (by omega) h)
        intro v
        exact ⟨blocked_forward C D i j v h corner vert horiz,
          blocked_forward D C i j v h (sameCorner_comm C D corner)
            (fun a ha ho => (vert a ha ho).symm)
            (fun b hb ho => (horiz b hb ho).symm)⟩
  intro i j h
  exact aux (i+j) i j rfl h

def overrideCorner : Nat → Nat → Nat
  | 0,0 => 2 | 0,1 => 0 | 0,2 => 1
  | 1,0 => 0 | 1,1 => 1 | 1,2 => 2
  | 2,0 => 1 | 2,1 => 2 | 2,2 => 0
  | _,_ => 0

def swapCorner : Nat → Nat → Nat
  | 0,0 => 2 | 0,1 => 1 | 0,2 => 0
  | 1,0 => 1 | 1,1 => 0 | 1,2 => 2
  | 2,0 => 0 | 2,1 => 2 | 2,2 => 1
  | _,_ => 0

theorem lt3_cases {x : Nat} (h : x < 3) : x=0 ∨ x=1 ∨ x=2 := by omega

theorem override_row (i v : Nat) (hi : i<3) :
    (∃ j, j<3 ∧ overrideCorner i j = v) ↔ v<3 := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases lt3_cases hi with rfl|rfl|rfl <;>
      rcases lt3_cases hj with rfl|rfl|rfl <;> decide
  · intro h
    rcases lt3_cases hi with rfl|rfl|rfl <;>
      rcases lt3_cases h with rfl|rfl|rfl
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩

theorem swap_row (i v : Nat) (hi : i<3) :
    (∃ j, j<3 ∧ swapCorner i j = v) ↔ v<3 := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases lt3_cases hi with rfl|rfl|rfl <;>
      rcases lt3_cases hj with rfl|rfl|rfl <;> decide
  · intro h
    rcases lt3_cases hi with rfl|rfl|rfl <;>
      rcases lt3_cases h with rfl|rfl|rfl
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩

theorem override_symmetric (i j : Nat) (hi : i<3) (hj : j<3) :
    overrideCorner i j = overrideCorner j i := by
  rcases lt3_cases hi with rfl|rfl|rfl <;>
    rcases lt3_cases hj with rfl|rfl|rfl <;> rfl

theorem swap_symmetric (i j : Nat) (hi : i<3) (hj : j<3) :
    swapCorner i j = swapCorner j i := by
  rcases lt3_cases hi with rfl|rfl|rfl <;>
    rcases lt3_cases hj with rfl|rfl|rfl <;> rfl

theorem exact_center_two_tail (C D : Grid)
    (cSeed : ∀ i < 3, ∀ j < 3, C i j = overrideCorner i j)
    (dSeed : ∀ i < 3, ∀ j < 3, D i j = swapCorner i j)
    (axes : ∀ i j, outside i j → (i=0 ∨ j=0) → C i j = D i j)
    (hC : ∀ i j, 0 < i → 0 < j → outside i j → mex C i j)
    (hD : ∀ i j, 0 < i → 0 < j → outside i j → mex D i j) :
    ∀ i j, outside i j → C i j = D i j := by
  apply same_outside C D _ axes hC hD
  constructor
  · intro i hi v
    have C₁ : (∃ j, j<3 ∧ C i j = v) ↔ (∃ j, j<3 ∧ overrideCorner i j=v) :=
      ⟨fun ⟨j,hj,e⟩ => ⟨j,hj,(cSeed i hi j hj).symm.trans e⟩,
       fun ⟨j,hj,e⟩ => ⟨j,hj,(cSeed i hi j hj).trans e⟩⟩
    have D₁ : (∃ j, j<3 ∧ D i j = v) ↔ (∃ j, j<3 ∧ swapCorner i j=v) :=
      ⟨fun ⟨j,hj,e⟩ => ⟨j,hj,(dSeed i hi j hj).symm.trans e⟩,
       fun ⟨j,hj,e⟩ => ⟨j,hj,(dSeed i hi j hj).trans e⟩⟩
    exact C₁.trans ((override_row i v hi).trans ((swap_row i v hi).symm.trans D₁.symm))
  · intro j hj v
    have C₁ : (∃ i, i<3 ∧ C i j = v) ↔ (∃ i, i<3 ∧ overrideCorner j i=v) := by
      constructor
      · rintro ⟨i,hi,e⟩
        exact ⟨i,hi,(override_symmetric i j hi hj).symm.trans ((cSeed i hi j hj).symm.trans e)⟩
      · rintro ⟨i,hi,e⟩
        exact ⟨i,hi,(cSeed i hi j hj).trans ((override_symmetric i j hi hj).trans e)⟩
    have D₁ : (∃ i, i<3 ∧ D i j = v) ↔ (∃ i, i<3 ∧ swapCorner j i=v) := by
      constructor
      · rintro ⟨i,hi,e⟩
        exact ⟨i,hi,(swap_symmetric i j hi hj).symm.trans ((dSeed i hi j hj).symm.trans e)⟩
      · rintro ⟨i,hi,e⟩
        exact ⟨i,hi,(dSeed i hi j hj).trans ((swap_symmetric i j hi hj).trans e)⟩
    exact C₁.trans ((override_row j v hj).trans ((swap_row j v hj).symm.trans D₁.symm))

def eventualPeriod (C : Grid) (i p : Nat) : Prop :=
  0 < p ∧ ∃ J, ∀ j ≥ J, C i (j+p) = C i j + p

theorem period_congr (C D : Grid) (i p : Nat)
    (h : ∀ j ≥ 3, C i j = D i j) :
    eventualPeriod C i p ↔ eventualPeriod D i p := by
  constructor
  · rintro ⟨hp,J,t⟩
    refine ⟨hp,max J 3,?_⟩
    intro j hj
    have h3 : 3 ≤ j := Nat.le_trans (Nat.le_max_right J 3) hj
    have hJ : J ≤ j := Nat.le_trans (Nat.le_max_left J 3) hj
    rw [← h j h3, ← h (j+p) (by omega)]
    exact t j hJ
  · rintro ⟨hp,J,t⟩
    refine ⟨hp,max J 3,?_⟩
    intro j hj
    have h3 : 3 ≤ j := Nat.le_trans (Nat.le_max_right J 3) hj
    have hJ : J ≤ j := Nat.le_trans (Nat.le_max_left J 3) hj
    rw [h j h3, h (j+p) (by omega)]
    exact t j hJ

#print axioms period_congr

#print axioms same_outside
#print axioms exact_center_two_tail

end LuckyCorner
