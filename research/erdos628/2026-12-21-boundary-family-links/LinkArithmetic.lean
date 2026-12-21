import Std
namespace LinkArithmetic
theorem baseline (r m : Nat) (h : r + 2 ≤ m) (bound : r ≤ 2 * (m - r - 1)) :
    r + 1 + (r + 1) / 2 ≤ m := by omega
theorem even_threshold (s : Nat) :
    2*s + 1 + (2*s + 1) / 2 = 3*s+1 := by omega
theorem odd_threshold (s : Nat) :
    (2*s+1) + 1 + ((2*s+1)+1) / 2 = 3*s+3 := by omega
#print axioms baseline
#print axioms even_threshold
#print axioms odd_threshold
end LinkArithmetic
