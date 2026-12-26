import Feasibility
import Wider37

namespace Wider37
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem sameMass (c : α → Nat) (V : List α) :
    mass c V = LCAFree.mass c V := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [mass,LCAFree.mass,ih]

theorem goodWord (V : List α) (G : α → α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ir : ∀ x, G x x = false) (c : α → Nat) :
    good V G c ↔ ∃ l : List α, LCAFree.legal G (fun _ => false) l ∧
      l.length = mass c V ∧ ∀ x, l.count x = c x := by
  have eq : good V G c = LCAFree.ok V G (fun _ => false) c := by
    unfold good LCAFree.ok near LCAFree.near
    simp only [Bool.false_eq_true, if_false, sameMass]
  rw [eq, sameMass]
  exact LCAFree.feasibility V G nd all sym ir _ c (by simp [LCAFree.indep])

#print axioms goodWord
end Wider37
