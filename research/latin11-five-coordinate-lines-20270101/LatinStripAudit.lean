import Init
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
namespace LatinStripAudit

theorem threeCoordinateClasses (r c s m : Nat) (hm : m ≤ 15)
    (hχ : r+c+s ≤ m+2) : r ≤ 5 ∨ c ≤ 5 ∨ s ≤ 5 := by omega

theorem oneComponent (p q m : Nat) (h₁ : 8 ≤ p) (h₂ : 8 ≤ q)
    (hs : p+q ≤ m) (hm : m ≤ 15) : False := by omega

theorem forbiddenShift (d : Nat) (h : 0 < d) (h' : d < 11) :
    (2*d)%11 ≠ 0 ∧ (3*d)%11 ≠ 0 := by omega

theorem cycleShift (d k : Nat) (hk : 0 < k ∧ k ≤ 3) (hd : 0 < d ∧ d < 11) :
    (k*d)%11 ≠ 0 := by
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with h|h|h <;> subst k <;> omega


theorem sumComplements (m u c s : Nat) (h : u=s+c) (hc : c+m=u) : m=s := by omega

def affine (a b r : Nat) := (a*r+b)%11

theorem affineTiny : affine 3 2 5 = 6 := by decide

#print axioms threeCoordinateClasses
#print axioms oneComponent
#print axioms forbiddenShift
#print axioms cycleShift
#print axioms sumComplements
#print axioms affineTiny
end LatinStripAudit
