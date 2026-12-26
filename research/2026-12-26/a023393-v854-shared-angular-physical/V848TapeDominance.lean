import V845TapeSplitJoin

namespace A023393LowTape
open V815A023393PriorTrace V815A023393PriorOrders V815A023393PriorCycles

def matrixN (M : List (List Nat)) (i j : Nat) : Nat :=
  (M.getD (i%8) []).getD (j%8) 0

def matrixZ (M : List (List Nat)) (i j : Nat) : ℤ := matrixN M i j

theorem matrix_mono {A B : List (List Nat)}
    (H : ∀ i j : Fin 8, matrixN A i.val j.val ≤ matrixN B i.val j.val) :
    ∀ i j, matrixZ A i j ≤ matrixZ B i j := by
  intro i j
  have h := H ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨j%8,Nat.mod_lt _ (by decide)⟩
  simpa only [matrixZ,Int.ofNat_le,matrixN,Nat.mod_mod] using h

theorem part_mono {W V : Nat → Nat → ℤ} {C : ℤ} {a : Nat} {todo p : List Nat}
    (H : ∀ i j, W i j ≤ V i j) (P : Part W C a todo p) :
    Part V C a todo p := by
  intro l S M
  rintro ⟨t,T⟩
  apply P l S M
  refine ⟨t, fun i j => ?_⟩
  have L : orderedW W C (a::l) i j ≤ orderedW V C (a::l) i j := by
    unfold orderedW
    split
    · exact le_rfl
    · exact sub_le_sub_right (H _ _) _
  exact (show (orderedW W C (a::l) i j : ℝ) ≤ (orderedW V C (a::l) i j : ℝ) by
    exact_mod_cast L).trans (T i j)

end A023393LowTape
#print axioms A023393LowTape.matrix_mono
#print axioms A023393LowTape.part_mono

