import Std

namespace DihedralShadow

def shiftLabel (a b : Fin 17) : Fin 17 :=
  ⟨(a.val + b.val) % 17, Nat.mod_lt _ (by decide)⟩

def negateLabel (a : Fin 17) : Fin 17 :=
  ⟨(17 - a.val) % 17, Nat.mod_lt _ (by decide)⟩

def doubleLabel (a : Fin 17) : Fin 17 := shiftLabel a a

def halfLabel (a : Fin 17) : Fin 17 :=
  ⟨(a.val * 9) % 17, Nat.mod_lt _ (by decide)⟩

theorem shift_neg_equiv : ∀ s a : Fin 17,
    shiftLabel (negateLabel s) a = s ↔ doubleLabel s = a := by decide

theorem double_half : ∀ a : Fin 17, doubleLabel (halfLabel a) = a := by decide

theorem half_double : ∀ a : Fin 17, halfLabel (doubleLabel a) = a := by decide

theorem reflect_shift : ∀ t a : Fin 17,
    negateLabel (shiftLabel a t) = shiftLabel (negateLabel a) (negateLabel t) := by decide

theorem reflected_shift_criterion {α : Type} (T : Fin 17 → α → α)
    (reflect : α → α) (x : α) (phase : Fin 17)
    (addAct : ∀ a b, T (shiftLabel a b) x = T a (T b x))
    (reflectAct : ∀ s, reflect (T s x) = T (negateLabel s) (reflect x))
    (phaseEq : reflect x = T phase x)
    (free : ∀ a b, T a x = T b x → a = b) (s : Fin 17) :
    reflect (T s x) = T s x ↔ doubleLabel s = phase := by
  rw [reflectAct, phaseEq, ← addAct]
  constructor
  · intro h
    exact (shift_neg_equiv s phase).mp (free _ _ h)
  · intro h
    rw [(shift_neg_equiv s phase).mpr h]

theorem unique_reflection_center {α : Type} (T : Fin 17 → α → α)
    (reflect : α → α) (x : α) (phase : Fin 17)
    (addAct : ∀ a b, T (shiftLabel a b) x = T a (T b x))
    (reflectAct : ∀ s, reflect (T s x) = T (negateLabel s) (reflect x))
    (phaseEq : reflect x = T phase x)
    (free : ∀ a b, T a x = T b x → a = b) :
    ∃ s, reflect (T s x) = T s x ∧
      ∀ t, reflect (T t x) = T t x → t = s := by
  refine ⟨halfLabel phase, ?_, ?_⟩
  · exact (reflected_shift_criterion T reflect x phase addAct reflectAct phaseEq free _).mpr
      (double_half phase)
  · intro t h
    have h' := (reflected_shift_criterion T reflect x phase addAct reflectAct phaseEq free _).mp h
    rw [← h', half_double]

theorem quotient_budgets :
    4 * 45 + 2 * 480 = 1140 ∧ 45 + 2 * 120 = 285 ∧
    5 * 45 + 2 * 2880 = 5985 ∧ 45 + 2 * 576 = 1197 ∧
    480 + 120 = 600 ∧ 2880 + 576 = 3456 := by decide

theorem partition_budgets :
    1 + 15 * 8 + 7 * 40 = 401 ∧ 401 * 17 = 6817 ∧
    6817 * 16 = 109072 ∧ 1208 = 1 + 15 * 17 + 7 * 136 := by decide

#print axioms shift_neg_equiv
#print axioms double_half
#print axioms half_double
#print axioms reflect_shift
#print axioms reflected_shift_criterion
#print axioms unique_reflection_center
#print axioms quotient_budgets
#print axioms partition_budgets

end DihedralShadow
