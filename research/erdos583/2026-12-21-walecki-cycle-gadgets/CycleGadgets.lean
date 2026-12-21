import Std
set_option autoImplicit false

namespace CycleGadgets

def zig (r : Int) (j : Nat) : Int :=
  if j % 2 = 0 then r + (j / 2 : Nat) else r - ((j + 1) / 2 : Nat)

theorem zigEven (r : Int) (i : Nat) : zig r (2*i) = r + (i : Int) := by
  unfold zig
  split <;> omega

theorem zigOdd (r : Int) (i : Nat) : zig r (2*i+1) = r - (i : Int) - 1 := by
  unfold zig
  split <;> omega

theorem closingFour (k : Nat) (hk : 0 < k) :
    zig (2*(k:Int)) (4*k-1) = 0 ∧
    zig (k:Int) (2*k-1) = 0 ∧ zig (k:Int) (2*k) = 2*(k:Int) := by
  unfold zig
  split <;> split <;> split <;> omega

theorem closingThree (k : Nat) :
    zig (2*(k:Int)+1) (4*k+2) = 4*(k:Int)+2 ∧
    zig (3*(k:Int)+2) (2*k) = 4*(k:Int)+2 ∧
    zig (3*(k:Int)+2) (2*k+1) = 2*(k:Int)+1 := by
  rw [show 4*k+2 = 2*(2*k+1) by omega, zigEven, zigEven, zigOdd]
  omega

theorem fourPrefixBounds {k j : Nat} (hk : 0 < k) (hj : j ≤ 2*k) :
    0 ≤ zig (k:Int) j ∧ zig (k:Int) j ≤ 4*(k:Int)-1 := by
  unfold zig
  split <;> omega

theorem threePrefixBounds {k j : Nat} (hj : j ≤ 2*k+1) :
    0 ≤ zig (3*(k:Int)+2) j ∧ zig (3*(k:Int)+2) j ≤ 4*(k:Int)+2 := by
  unfold zig
  split <;> omega

theorem fourPrefixContained {k j : Nat} (hk : 0 < k) (hj : j ≤ 4*k-1) :
    0 ≤ zig (2*(k:Int)) j ∧ zig (2*(k:Int)) j ≤ 4*(k:Int)-1 := by
  unfold zig
  split <;> omega

theorem threePrefixContained {k j : Nat} (hj : j ≤ 4*k+2) :
    0 ≤ zig (2*(k:Int)+1) j ∧ zig (2*(k:Int)+1) j ≤ 4*(k:Int)+2 := by
  unfold zig
  split <;> omega

/-- The last five labels of the first donor in the 4k+1 gadget. -/
theorem fiveEnd (k : Nat) (hk : 0 < k) :
    zig ((k:Int)+1) (2*k-2) = 2*(k:Int) ∧
    zig ((k:Int)+1) (2*k-1) = 1 ∧
    zig ((k:Int)+1) (2*k) = 2*(k:Int)+1 ∧
    zig ((k:Int)+1) (2*k+1) = 0 ∧
    zig ((k:Int)+1) (2*k+2) = 2*(k:Int)+2 := by
  unfold zig
  split <;> split <;> split <;> split <;> split <;> omega

theorem fiveDonor (k : Nat) (hk : 0 < k) :
    zig (2*(k:Int)+1) 0 = 2*(k:Int)+1 ∧
    zig (2*(k:Int)+1) 1 = 2*(k:Int) ∧
    zig (2*(k:Int)+1) 2 = 2*(k:Int)+2 ∧
    zig (2*(k:Int)+1) (4*k-1) = 1 := by
  unfold zig
  split <;> split <;> split <;> omega

theorem fivePrefixBounds {k j : Nat} (hj : j ≤ 4*k-1) (hk : 0 < k) :
    1 ≤ zig (2*(k:Int)+1) j ∧ zig (2*(k:Int)+1) j ≤ 4*(k:Int) := by
  unfold zig
  split <;> omega

/-- The replacement paths in the 4k+2 gadget, specified by alternating sums. -/
def alt (k r : Int) (j : Nat) : Int :=
  if j % 2 = 0 then r + 2 * (j / 2 : Nat)
  else 4*k-1-r-2*(j / 2 : Nat)

theorem altAdjacentSum (k r : Int) (j : Nat) :
    alt k r j + alt k r (j+1) = if j % 2 = 0 then 4*k-1 else 4*k+1 := by
  unfold alt
  split <;> split <;> omega

theorem altInjective (k r : Int) {i j : Nat} (h : alt k r i = alt k r j) : i = j := by
  unfold alt at h
  split at h <;> split at h <;> omega

theorem twoReplacementEndpoints (k : Nat) (hk : 0 < k) :
    alt (k:Int) (2*(k:Int)) (2*k) = 4*(k:Int) ∧
    alt (k:Int) (2*(k:Int)+1) (2*k-1) = 0 := by
  unfold alt
  split <;> split <;> omega

theorem twoReplacementFirstBound {k j : Nat} (hj : j ≤ 2*k) :
    0 ≤ alt (k:Int) (2*(k:Int)) j ∧ alt (k:Int) (2*(k:Int)) j ≤ 4*(k:Int) := by
  unfold alt
  split <;> omega

theorem twoReplacementSecondBound {k j : Nat} (hj : j ≤ 2*k-1) (hk : 0 < k) :
    0 ≤ alt (k:Int) (2*(k:Int)+1) j ∧ alt (k:Int) (2*(k:Int)+1) j ≤ 4*(k:Int)+1 := by
  unfold alt
  split <;> omega

theorem twoOriginalEndpoints (k : Nat) :
    zig (2*(k:Int)) (4*k) = 4*(k:Int) ∧
    zig (2*(k:Int)+1) (4*k+1) = 0 := by
  rw [show 4*k = 2*(2*k) by omega, zigEven, zigOdd]
  omega

/-- In the even-sum matching pair, two different reflections translate by two. -/
theorem reflectionPair (s x : Int) : s+2-(s-x) = x+2 := by omega

theorem fourRootGap (k n : Nat) (hn : 4*k ≤ n) (hk : 0 < k) :
    2*((2*k)-k) < n := by omega

theorem threeRootGap (k n : Nat) (hn : 4*k+3 ≤ n) :
    2*((3*k+2)-(2*k+1)) < n := by omega

theorem fiveRootGap (k n : Nat) (hn : 4*k+1 ≤ n) :
    2*((2*k+1)-(k+1)) < n := by omega

theorem twoRootGap (k n : Nat) (hn : 4*k+2 ≤ n) (hk : 0 < k) :
    2*((2*k+1)-(2*k)) < n := by omega

#print axioms closingFour
#print axioms closingThree
#print axioms fourPrefixBounds
#print axioms threePrefixBounds
#print axioms fourPrefixContained
#print axioms threePrefixContained
#print axioms fiveEnd
#print axioms fiveDonor
#print axioms fivePrefixBounds
#print axioms altAdjacentSum
#print axioms altInjective
#print axioms twoReplacementEndpoints
#print axioms twoReplacementFirstBound
#print axioms twoReplacementSecondBound
#print axioms twoOriginalEndpoints
#print axioms reflectionPair
#print axioms fourRootGap
#print axioms threeRootGap
#print axioms fiveRootGap
#print axioms twoRootGap
end CycleGadgets
