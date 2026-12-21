import Mathlib.Data.Nat.Choose.Basic

namespace WiderLexPrefix

/-- In the terminal rank strip, lower rows either persist or the rank-zero
row is at its one omitted weight. The mid-binomial bounds also follow. -/
theorem bandArithmetic (d B c r : Nat)
    (hd : 2 ≤ d) (hB : 2*d ≤ B+2)
    (hc : c = B/2 ∨ c = (B+1)/2)
    (hr : 1 ≤ r) (hr' : r ≤ d) :
    d ≤ B ∧ d ≤ c+1 ∧ c ≤ B-r+1 ∧ B-r ≤ 2*c ∧
    2*(c-r) ≤ B-r ∧ r ≤ c+1 := by
  rcases hc with h | h <;> omega

theorem exceptionalRank (d c r : Nat)
    (hd : d ≤ c+1) (hr : r ≤ d) (h : c < r) :
    r = d ∧ c+1 = d := by omega

/-- The lower and middle accepted weights never mix at adjacent rows. -/
theorem adjacentGap (c u v x : Nat) (hx : x+u+2 ≤ c)
    (huv : v ≤ u+1) : x+v < c := by omega

theorem d3TailFits (m B : Nat) (h : B+2 ≤ (m+5)/3) :
    2*B+1 ≤ m := by omega

theorem chooseStrict (n k : Nat) (h : 2*(k+1) ≤ n) :
    n.choose k < n.choose (k+1) := by
  have hk : k ≤ n := by omega
  have hp : 0 < n.choose k := Nat.choose_pos hk
  have hg : k+1 < n-k := by omega
  have hh := Nat.mul_lt_mul_of_pos_left hg hp
  rw [← Nat.choose_succ_right_eq] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem chooseNonincrease (n k : Nat) (h : n ≤ 2*k) :
    n.choose (k+1) ≤ n.choose k := by
  have hl : n-k ≤ k+1 := by omega
  have hh := Nat.mul_le_mul_left (n.choose k) hl
  rw [← Nat.choose_succ_right_eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (by omega)

def contribution (B c r A j : Nat) : Nat :=
  let b := B-r
  if j = r then
    if A+r ≤ c then b.choose A else 0
  else if j = 0 then
    if c ≤ b then b.choose (max A c) else 0
  else if A+j ≤ c then
    b.choose (c-j)
  else 0

def node (B c r A : Nat) : Nat :=
  (((List.range (r+1)).map fun j => r.choose j * contribution B c r A j).sum)

def checkedTriple (B c r : Nat) : Bool :=
  ((List.range (B-r+1)).all fun A =>
    decide (node B c r A ≤ B.choose c) &&
    (decide (node B c r A = B.choose c) == decide (A = c-r)))

theorem allBoundaryNodes :
    ([(4,2),(5,2),(5,3)].all fun p =>
     [1,2,3].all fun r => checkedTriple p.1 p.2 r) = true := by
  decide

#print axioms bandArithmetic
#print axioms exceptionalRank
#print axioms adjacentGap
#print axioms d3TailFits
#print axioms chooseStrict
#print axioms chooseNonincrease
#print axioms allBoundaryNodes
end WiderLexPrefix
