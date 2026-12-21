import Lean
namespace R74Templates

def accepts (p mask x y z w : Nat) (paired : Bool) : Bool :=
  let base := [x,y,z,w]
  let a := (z+w+p-x)%p
  let b := (if paired then x+y+p-z else y+w+p-x)%p
  let h := (p+1)/2
  (base ++ [a]).all (fun t => (base ++ [b]).all (fun u => mask.testBit ((t+u)*h%p)))

set_option maxHeartbeats 0
set_option maxRecDepth 16384
theorem cube_5 : ∀ y z w : Fin 5, w.val ≠ 1 →
    accepts 5 19 1 y.val z.val w.val false = true → y.val=1 ∧ z.val=1 := by decide

theorem swap_5 : ∀ y z w : Fin 5, z.val ≠ 1 →
    accepts 5 19 1 y.val z.val w.val true = true → w.val=1 ∧ y.val=z.val := by decide

theorem cube_7 : ∀ y z w : Fin 7, w.val ≠ 1 →
    accepts 7 23 1 y.val z.val w.val false = true → y.val=1 ∧ z.val=1 := by decide

theorem swap_7 : ∀ y z w : Fin 7, z.val ≠ 1 →
    accepts 7 23 1 y.val z.val w.val true = true → w.val=1 ∧ y.val=z.val := by decide

theorem cube_11 : ∀ y z w : Fin 11, w.val ≠ 1 →
    accepts 11 571 1 y.val z.val w.val false = true → y.val=1 ∧ z.val=1 := by decide

theorem swap_11 : ∀ y z w : Fin 11, z.val ≠ 1 →
    accepts 11 571 1 y.val z.val w.val true = true → w.val=1 ∧ y.val=z.val := by decide
theorem cube7_zero : ∀ y z : Fin 7,
    accepts 7 23 0 y.val z.val 1 false = true → y.val=0 ∧ z.val=0 := by decide
theorem swap7_zero : ∀ y w : Fin 7,
    accepts 7 23 0 y.val 1 w.val true = true → w.val=0 ∧ y.val=1 := by decide
#print axioms cube_5
#print axioms swap_5
#print axioms cube_7
#print axioms swap_7
#print axioms cube_11
#print axioms swap_11
#print axioms cube7_zero
#print axioms swap7_zero
end R74Templates