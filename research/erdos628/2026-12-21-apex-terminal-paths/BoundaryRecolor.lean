import Std

namespace BoundaryRecolor

theorem oneFresh {O L R : Type} {r : Nat}
    (oo : O → O → Prop) (lo : L → O → Prop) (ro : R → O → Prop)
    (old : O → Fin r) (alpha : Fin r) (move : O → Bool)
    (hOld : ∀ x y, oo x y → old x ≠ old y)
    (hMove : ∀ x, move x = true → old x = alpha)
    (hLeft : ∀ x y, lo x y → old y = alpha → move y = true)
    (hRight : ∀ x y, ro x y → move y = false) :
    ∃ c : O → Nat,
      (∀ x, c x ≤ r) ∧
      (∀ x y, oo x y → c x ≠ c y) ∧
      (∀ x y, lo x y → c y ≠ alpha.val) ∧
      (∀ x y, ro x y → c y ≠ r) := by
  let c : O → Nat := fun x => if move x then r else (old x).val
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x
    cases hx : move x with
    | false => simpa [c, hx] using Nat.le_of_lt (old x).isLt
    | true => simp [c, hx]
  · intro x y h
    have hxlt := (old x).isLt
    have hylt := (old y).isLt
    cases hx : move x <;> cases hy : move y
    · intro he
      apply hOld x y h
      apply Fin.ext
      simpa [c, hx, hy] using he
    · simp [c, hx, hy]
      omega
    · simp [c, hx, hy]
      omega
    · exact False.elim (hOld x y h ((hMove x hx).trans (hMove y hy).symm))
  · intro x y h he
    cases hy : move y
    · have eq : old y = alpha := Fin.ext (by simpa [c, hy] using he)
      simpa [hy] using hLeft x y h eq
    · have := alpha.isLt
      simp [c, hy] at he
      omega
  · intro x y h
    have hh := (old y).isLt
    simp [c, hRight x y h]
    omega

theorem dropExactlyTwo {k z : Nat} (hk : 3 ≤ k)
    (hupper : z ≤ k - 3) (hlower : k - 1 ≤ z + 2) : z = k - 3 := by omega

#print axioms oneFresh
#print axioms dropExactlyTwo

end BoundaryRecolor
