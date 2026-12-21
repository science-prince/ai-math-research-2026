import Std
namespace ProfileBudget

theorem independentParities (r a b : Bool) :
    ∃ x y : Bool, (r != y) = a ∧ (r != x) = b := by
  refine ⟨r != b, r != a, ?_⟩
  cases r <;> cases a <;> cases b <;> decide

def sign (x : Bool) : Int := if x then 1 else -1

theorem sumThree (a b c : Bool) :
    sign a + sign b + sign c ≤ (if a && b && c then 3 else 1) := by
  cases a <;> cases b <;> cases c <;> decide

theorem densityBound (mass size : Nat)
    (h : 6 * size ≤ 8 * mass + 2 * size) : size ≤ 2 * mass := by
  omega

theorem profileDoubleCount (k s z d : Nat)
    (hk : k%2=0) (hz : 2*z+s=k+1) (hd : 2*d≤k+1) :
    s+1 ≤ 2*(z+s-d) := by
  omega

theorem nearBound (q labels incidents : Nat)
    (hInc : incidents = 2*q) (hSlots : incidents ≤ 2*labels)
    (hLabels : labels ≤ 4) : q ≤ 4 := by omega

example (d : Nat) (h : d≤2*4) : 232 ≤ 16*15-d := by omega

#print axioms independentParities
#print axioms sumThree
#print axioms densityBound
#print axioms profileDoubleCount
#print axioms nearBound
end ProfileBudget
