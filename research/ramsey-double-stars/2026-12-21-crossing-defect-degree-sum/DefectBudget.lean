import Std

namespace OddLinkedCut

theorem capacity {p s a f : Nat} (ha : a ≤ p) (hf : f ≤ s) :
    s - f ≤ p + s - f - a := by omega

theorem insertBudget {p a b dl dr bonus : Nat}
    (ha : dl ≤ a) (hb : dr ≤ b) (hab : a + b ≤ p)
    (hseed : dl < a ∨ dr < b ∨ 1 ≤ bonus ∨ a+b < p) :
    p + 2 ≤ (p - dl + bonus) + (p + 1 - dr) := by omega

theorem residualFull {a b dl dr: Nat}
    (ha : dl ≤ a) (hb : dr ≤ b) (hab : a + b ≤ dl + dr) :
    dl = a ∧ dr = b := by omega

theorem retainsOriginal {original current cap : Nat}
    (h0 : original ≤ cap) (h1 : current ≤ original) (h2 : cap ≤ current) :
    original = current := by omega

theorem componentBudget {p s a b M : Nat}
    (hp : 2 ≤ p) (hab : a+b=p)
    (ha : M*a ≤ p+s) (hb : M*b ≤ p+1) :
    M ≤ s+2 := by
  have hprod : M*p ≤ 2*p+s+1 := by
    rw [←hab, Nat.mul_add]
    omega
  by_cases hh : M ≤ s+2
  · exact hh
  have hM : s+3 ≤ M := by omega
  have hlow := Nat.mul_le_mul_right p hM
  have hsp : s ≤ s*p := by
    have h := Nat.mul_le_mul_left s (show 1 ≤ p by omega)
    simpa using h
  rw [Nat.add_mul] at hlow
  omega

#print axioms capacity
#print axioms insertBudget
#print axioms residualFull
#print axioms retainsOriginal
#print axioms componentBudget

end OddLinkedCut
