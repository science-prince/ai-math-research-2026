import Std
namespace DirectionArithmetic
theorem noZeroTriple (d : Nat) (h₁ : 15 ≤ d) (h₂ : d ≤ 2 * 5) : False := by omega
theorem noPositiveTriples (d t : Nat) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (h₁ : 10 ≤ d) (h₂ : d ≤ 2 * (5 - t)) : False := by omega
#print axioms noZeroTriple
#print axioms noPositiveTriples
end DirectionArithmetic
