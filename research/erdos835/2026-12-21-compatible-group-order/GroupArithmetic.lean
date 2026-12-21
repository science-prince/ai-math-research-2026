import Std

namespace JohnsonGroupStage

theorem smallFiveFixedImpossible (f : Nat) (h : f ≤ 2) :
    f % 5 ≠ 8 % 5 := by omega

theorem sixteenFiveFixesOne (f : Nat) (hl : 1 ≤ f) (hu : f ≤ 2)
    (hm : f % 5 = 16 % 5) : f = 1 := by omega

theorem swapsAveraging (m : Nat) (hm : m ≤ 8) : 4*m < 7*5 := by omega

example : (32 + (3*3-1)*2) % 9 = (3 : Nat) := by decide
example : (32 + (5*5-1)*2) % 25 = (5 : Nat) := by decide
example : (32 + (7*7-1)*4) % 49 = (28 : Nat) := by decide
example : (6 : Nat) ∉ ([1,2,4] : List Nat) := by decide

#print axioms smallFiveFixedImpossible
#print axioms sixteenFiveFixesOne
#print axioms swapsAveraging
end JohnsonGroupStage
