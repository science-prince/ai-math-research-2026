import V842BoxFourteen

namespace A023393LowTape
open V815A023393PriorOrders V815A023393PriorTrace V815A023393PriorGapCert

theorem part_of_cut {W : Nat → Nat → ℤ} {C : ℤ} {a : Nat} {p todo path : List Nat}
    (H : cutOK W C (a::p) path=true) : Part W C a todo p := by
  intro l S _ G
  exact (cutOK_sound H) (good_sublist W C (S.cons_cons a) G)

theorem part_insert_fin {W : Nat → Nat → ℤ} {C : ℤ} {a x : Nat} {p todo : List Nat}
    (H : ∀ i : Fin (p.length+1), Part W C a todo (p.insertIdx i.val x)) :
    Part W C a (x::todo) p := by
  apply part_all_inserts
  intro i hi
  exact H ⟨i,Nat.lt_succ_of_le hi⟩

end A023393LowTape
#print axioms A023393LowTape.part_of_cut
#print axioms A023393LowTape.part_insert_fin

