import AnalyticBoundMathlibOnlyV7
namespace CubicAnalyticStandaloneReceipt
theorem upper :
    ∀ p q m : ℕ, p.Prime → q.Prime → Odd q → q < p → 14 ≤ m → m % 2 = 0 →
      p ^ 3 = q ^ m + (p - q) → q < 205379000 :=
  OMA.solution
#print axioms OMA.solution
#print axioms upper
end CubicAnalyticStandaloneReceipt
