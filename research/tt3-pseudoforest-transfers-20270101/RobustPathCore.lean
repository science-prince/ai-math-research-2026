import Init

/-! The cover/hitting equivalence behind universal extension by one root.
The matching and odd-cycle arguments are given separately in the research note. -/
namespace RobustPathCore

variable {V : Type}

def Good (b : V → Bool) (x y : V) : Prop :=
  ¬ (b x = true ∧ b y = false)

def Cover (A : V → V → Prop) (b : V → Bool) (C : V → Prop) : Prop :=
  ∀ ⦃u v⦄, A u v → Good b u v → C u ∨ C v

def Hits (A : V → V → Prop) (C : V → Prop) : Prop :=
  ∀ ⦃u v w⦄, A u v → A v w → C u ∨ C v ∨ C w

theorem cover_hits {A : V → V → Prop} {b : V → Bool} {C : V → Prop}
    (h : Cover A b C) : Hits A C := by
  classical
  intro u v w huv hvw
  by_cases cu : C u
  · exact Or.inl cu
  by_cases cv : C v
  · exact Or.inr (Or.inl cv)
  by_cases cw : C w
  · exact Or.inr (Or.inr cw)
  have h₁ : ¬ Good b u v := fun h' => (h huv h').elim cu cv
  have h₂ : ¬ Good b v w := fun h' => (h hvw h').elim cv cw
  cases hv : b v <;> simp [Good,hv] at h₁ h₂

noncomputable def mark (A : V → V → Prop) (C : V → Prop) (u : V) : Bool := by
  classical
  exact decide (∃ v, ¬ C v ∧ A u v)

theorem hit_cover {A : V → V → Prop} {C : V → Prop}
    (h : Hits A C) : Cover A (mark A C) C := by
  classical
  intro u v huv hg
  by_cases cu : C u
  · exact Or.inl cu
  by_cases cv : C v
  · exact Or.inr cv
  have hv : ¬ ∃ w, ¬ C w ∧ A v w := by
    rintro ⟨w,cw,hvw⟩
    rcases h huv hvw with hu | hc | hw
    · exact cu hu
    · exact cv hc
    · exact cw hw
  exact (hg ⟨by simp only [mark, decide_eq_true_eq]; exact ⟨v,cv,huv⟩,
    by simp [mark,hv]⟩).elim

theorem hit_iff_exists_cover (A : V → V → Prop) (C : V → Prop) :
    Hits A C ↔ ∃ b : V → Bool, Cover A b C :=
  ⟨fun h => ⟨mark A C, hit_cover h⟩, fun ⟨_,h⟩ => cover_hits h⟩

end RobustPathCore

#print axioms RobustPathCore.cover_hits
#print axioms RobustPathCore.hit_cover
#print axioms RobustPathCore.hit_iff_exists_cover
