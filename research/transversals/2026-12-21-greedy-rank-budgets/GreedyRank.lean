import Std
namespace GreedyRank
theorem residual_pair (x a b u v : Int) (h : a + b = u + v)
    (p : u * v ≤ a * b) : (x-u)*(x-v) ≤ (x-a)*(x-b) := by
  have he := congrArg (fun w => x*w) h
  simp only [Int.mul_add] at he
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm u x, Int.mul_comm a x]
  omega
theorem budgetPositive (total cap : Nat) (h1 : total ≤ cap) (h2 : cap < 20) :
    0 < 20-total := by omega
theorem eightFifthsProduct :
    (20 * 16 * 12 * 8 * 4 : Nat) = 122880 := by decide
theorem eightFifthsThreshold :
    (768 : Nat)^16 < 32 * 625^16 ∧ 32 * 625^17 ≤ 768^17 := by decide
theorem seventeenTenthsThreshold :
    (14849255421 : Nat)^63 < 262144 * 12207031250^63 ∧
      262144 * 12207031250^64 ≤ 14849255421^64 := by decide
#print axioms residual_pair
#print axioms budgetPositive
#print axioms eightFifthsProduct
#print axioms eightFifthsThreshold
#print axioms seventeenTenthsThreshold
end GreedyRank
