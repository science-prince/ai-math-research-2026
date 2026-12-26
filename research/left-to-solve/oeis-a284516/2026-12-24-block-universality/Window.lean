import Init
set_option autoImplicit false

namespace RepeatGap
/-- The time at which an occurrence may get its right companion. -/
def due (s : Nat → Nat) (i : Nat) : Nat := i + (s i + 1)

def leftPartner (s : Nat → Nat) (i : Nat) : Prop :=
  s i + 1 ≤ i ∧ s (i - (s i + 1)) = s i

/-- Only positions with unexpired influence before the next character t. -/
def active (s : Nat → Nat) (t i : Nat) : Prop := i < t ∧ t ≤ due s i

def validPrefix (s : Nat → Nat) (t : Nat) : Prop :=
  (∀ i j, i < j → j < t → s i = s j → due s i ≤ j) ∧
  (∀ i, due s i < t → leftPartner s i ∨ s (due s i) = s i)

/-- Current symbol is not too close, and paid today if a left partner is absent. -/
def guard (s : Nat → Nat) (t : Nat) : Prop :=
  (∀ i, active s t i → s i = s t → due s i ≤ t) ∧
  (∀ i, due s i = t → ¬ leftPartner s i → s t = s i)

theorem due_gt (s : Nat → Nat) (i : Nat) : i < due s i := by
  unfold due; omega

theorem prefix0 (s : Nat → Nat) : validPrefix s 0 := by
  constructor <;> intros <;> omega

/-- The elapsed-deadline rule and spacing are exactly equivalent to the guard. -/
theorem prefix_succ (s : Nat → Nat) (t : Nat) :
    validPrefix s (t + 1) ↔ validPrefix s t ∧ guard s t := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij hj he
      exact h.1 i j hij (by omega) he
    · intro i hi
      exact h.2 i (by omega)
    · intro i ha he
      exact h.1 i t ha.1 (by omega) he
    · intro i he hn
      have k := (h.2 i (by omega)).resolve_left hn
      rwa [he] at k
  · rintro ⟨h, near, owed⟩
    constructor
    · intro i j hij hj he
      by_cases eq : j = t
      · subst j
        by_cases hh : t ≤ due s i
        · exact near i ⟨hij, hh⟩ he
        · omega
      · exact h.1 i j hij (by omega) he
    · intro i hi
      by_cases eq : due s i = t
      · by_cases hh : leftPartner s i
        · exact Or.inl hh
        · exact Or.inr (by rw [eq]; exact owed i eq hh)
      · exact h.2 i (by omega)

theorem infinite_iff (s : Nat → Nat) :
    (∀ t, validPrefix s t) ↔
    (∀ i j, i < j → s i = s j → due s i ≤ j) ∧
    (∀ i, leftPartner s i ∨ s (due s i) = s i) := by
  constructor
  · intro h
    exact ⟨fun i j hi he => (h (j+1)).1 i j hi (by omega) he,
      fun i => (h (due s i+1)).2 i (by omega)⟩
  · rintro ⟨sep, partner⟩ t
    exact ⟨fun i j hij _ he => sep i j hij he, fun i _ => partner i⟩

/-- If spacing holds, each digit has at most one active occurrence. -/
theorem one_per_digit (s : Nat → Nat) {t i j : Nat} (h : validPrefix s t)
    (hi : active s t i) (hj : active s t j) (he : s i = s j) : i = j := by
  have T : ¬ i<j := by
    intro lt
    have k := h.1 i j lt hj.1 he
    have a := hi.2
    have b := hj.1
    omega
  have U : ¬ j<i := by
    intro lt
    have k := h.1 j i lt hi.1 he.symm
    have a := hj.2
    have b := hi.1
    omega
  omega

/-- Distinct active occurrences occupy distinct ages. -/
theorem age_injective (s : Nat → Nat) {t i j : Nat}
    (hi : active s t i) (hj : active s t j) (h : t-i = t-j) : i = j := by
  have := hi.1
  have := hj.1
  omega

theorem age_legal (s : Nat → Nat) {t i : Nat} (h : active s t i) :
    0 < t-i ∧ t-i ≤ s i+1 := by
  have a := h.1
  have b := h.2
  unfold due at b
  omega

theorem due_as_age (s : Nat → Nat) {t i : Nat} (h : active s t i) :
    t-i = s i+1 ↔ due s i = t := by
  have a := h.1
  unfold due
  omega

/-- Unexpired old events shift by one; an age on the deadline disappears. -/
theorem old_survives (s : Nat → Nat) {t i : Nat} (hi : i < t) :
    active s (t+1) i ↔ active s t i ∧ t < due s i := by
  unfold active
  omega

theorem old_age_succ (s : Nat → Nat) {t i : Nat} (hi : active s t i) :
    t+1-i = (t-i)+1 := by
  have := hi.1
  omega

theorem new_active (s : Nat → Nat) (t : Nat) :
    active s (t+1) t ∧ t+1-t = 1 := by
  unfold active due
  omega

/-- If choosing a digit with active previous occurrence, it matches at age d+1. -/
theorem available_is_exact (s : Nat → Nat) {t i : Nat} (g : guard s t)
    (ha : active s t i) (he : s i = s t) : due s i = t ∧ leftPartner s t := by
  have ex := Nat.le_antisymm (g.1 i ha he) ha.2
  refine ⟨ex, ?_, ?_⟩
  · unfold due at ex
    omega
  · unfold due at ex
    have e : t - (s t + 1) = i := by omega
    exact e.symm ▸ he

/-- The selected digit is newly pending precisely when no active copy can match. -/
theorem new_owed_iff (s : Nat → Nat) {t : Nat} (g : guard s t) :
    ¬ leftPartner s t ↔ ¬ (∃ i, active s t i ∧ s i = s t) := by
  constructor
  · rintro h ⟨i, ha, he⟩
    exact h (available_is_exact s g ha he).2
  · intro h a
    refine h ⟨t-(s t+1), ?_, a.2⟩
    have eq : due s (t-(s t+1)) = t := by
      unfold due
      rw [a.2]
      have := a.1
      omega
    have hlt := due_gt s (t-(s t+1))
    exact ⟨by omega, by omega⟩

/-- Old surviving copies never have the chosen digit. -/
theorem no_selected_survivor (s : Nat → Nat) {t i : Nat} (g : guard s t)
    (hi : active s t i) (hs : t < due s i) : s i ≠ s t := by
  intro e
  have := g.1 i hi e
  omega

end RepeatGap
#print axioms RepeatGap.prefix0
#print axioms RepeatGap.prefix_succ
#print axioms RepeatGap.infinite_iff
#print axioms RepeatGap.one_per_digit
#print axioms RepeatGap.age_injective
#print axioms RepeatGap.age_legal
#print axioms RepeatGap.due_as_age
#print axioms RepeatGap.old_survives
#print axioms RepeatGap.old_age_succ
#print axioms RepeatGap.new_active
#print axioms RepeatGap.available_is_exact
#print axioms RepeatGap.new_owed_iff
#print axioms RepeatGap.no_selected_survivor
