import Std

namespace Fib73SplitReplay

theorem split (P : Nat → Nat → Prop) (h1 : P 73 743)
    (h2 : ∀ p ∈ ([53,107,113] : List Nat), ∃ n : Nat, 1<n ∧ P p n) :
    ∀ p ∈ ([53,73,107,113] : List Nat), ∃ n : Nat, 1<n ∧ P p n := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h2 53 (by decide)
  · exact ⟨743,by decide,h1⟩
  · exact h2 107 (by decide)
  · exact h2 113 (by decide)

#print axioms split
end Fib73SplitReplay
