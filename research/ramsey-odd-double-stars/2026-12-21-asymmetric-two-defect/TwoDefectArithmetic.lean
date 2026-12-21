import Std
set_option autoImplicit false
namespace OddLinkedTwoDefects
theorem oneCentreSlots {p s quota bridges leaves banned : Nat}
    (hq : quota + 2 ≤ s) (hb : bridges ≤ 3) (hl : leaves ≤ quota)
    (hban : banned + 1 ≤ p) :
    bridges + leaves + banned ≤ p+s := by omega
theorem twoCentreSlots {p s bridges leaves banned : Nat}
    (hb : bridges ≤ 2) (hl : leaves ≤ s) (hban : banned + 2 ≤ p) :
    bridges + leaves + banned ≤ p+s := by omega
theorem fourBridgeSlots {p s banned : Nat} (hs : 4 ≤ s) (hban : banned+1 ≤ p) :
    4+banned ≤ p+s := by omega
theorem firstPairSlack {p s : Nat} (hp : 6 ≤ p) (hs : 4 ≤ s) :
    p+s+2 < (p-1)*(s-1) := by
  have hsplit : s-1 = 3 + (s-4) := by omega
  have hmul := Nat.mul_le_mul_right (s-4) (show 1 ≤ p-1 by omega)
  rw [hsplit, Nat.mul_add]
  simp only [Nat.one_mul] at hmul
  rw [Nat.mul_comm (p-1) 3]
  omega
theorem secondPairSlack {q c x S : Nat} (hS : q ≤ S+2) (hc : 2 ≤ c) (hx : 3 ≤ x) :
    2*q < 2*S+c*x := by
  have hm := Nat.mul_le_mul hc hx
  omega
theorem negativeCoefficient {i k x y : Nat}
    (hlo : 2*i ≤ k+1) (hhi : k+1 ≤ 3*i) (hxy : x ≤ y) :
    (k+1-i)*(x+y) ≤ 2*(i*y+(k+1-2*i)*x) := by
  let u := k+1-2*i
  have hu : u ≤ i := by dsimp [u]; omega
  have huk : k+1-i = i+u := by dsimp [u]; omega
  have hui : u+(i-u) = i := by omega
  have hx' : i*x = u*x+(i-u)*x := by rw [←Nat.add_mul, hui]
  have hy' : i*y = u*y+(i-u)*y := by rw [←Nat.add_mul, hui]
  have hm := Nat.mul_le_mul_left (i-u) hxy
  change _ ≤ 2*(i*y+u*x)
  rw [huk, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega
theorem fiveFactor {q S : Nat} (hq : 11 ≤ q) (hS : q ≤ S+2) :
    4*q < 5*S := by omega
theorem exceptionalFiveFactor {q S total : Nat} (hq : q = 10) (hS : q ≤ S+2)
    (hBound : 5*S ≤ 2*total) (ht : total ≤ 2*q) :
    S = 8 ∧ total = 20 := by omega
theorem fourHighOverlap {a b c d e f : Nat}
    (h : 7 ≤ a+b+c+d+e+f) :
    2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d ∨ 2 ≤ e ∨ 2 ≤ f := by omega
theorem p6Levels {x y total : Nat} (hxy : x ≤ y) (hs : 8 ≤ x+y)
    (ht : 3*y+2*x ≤ total) (hcap : total ≤ 20) :
    x=4 ∧ y=4 ∧ total=20 := by omega
theorem pairTotals {r cross inside : Nat}
    (hH : 2*inside+cross=12) (hM : 2*r+cross=6) :
    cross=6-2*r ∧ inside=3+r := by omega
#print axioms oneCentreSlots
#print axioms twoCentreSlots
#print axioms fourBridgeSlots
#print axioms firstPairSlack
#print axioms secondPairSlack
#print axioms negativeCoefficient
#print axioms fiveFactor
#print axioms exceptionalFiveFactor
#print axioms fourHighOverlap
#print axioms p6Levels
#print axioms pairTotals
end OddLinkedTwoDefects
