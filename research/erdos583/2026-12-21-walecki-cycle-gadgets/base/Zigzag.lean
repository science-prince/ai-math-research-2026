import Std
set_option autoImplicit false

namespace Zigzag
/-- The oriented cyclic Walecki row before reducing labels modulo the order. -/
def zig (e : Int) (j : Nat) : Int :=
  if j % 2 = 0 then e + (j / 2 : Nat) else e - ((j + 1) / 2 : Nat)

theorem zigEven (e : Int) (j : Nat) : zig e (2*j) = e + (j : Int) := by
  unfold zig
  split <;> omega

theorem zigOdd (e : Int) (j : Nat) : zig e (2*j+1) = e - (j : Int) - 1 := by
  unfold zig
  split <;> omega

theorem zigInjective (e : Int) {i j : Nat} (h : zig e i = zig e j) : i = j := by
  unfold zig at h
  split at h <;> split at h <;> omega

theorem zigAdjacentSum (e : Int) (j : Nat) :
    zig e j + zig e (j+1) = if j % 2 = 0 then 2*e-1 else 2*e := by
  unfold zig
  split <;> split <;> omega

theorem zigInInterval (a : Int) {ell j : Nat} (hj : j≤ell) :
    a ≤ zig (a + ((ell+1)/2 : Nat)) j ∧
    zig (a + ((ell+1)/2 : Nat)) j ≤ a + (ell : Int) := by
  unfold zig
  split <;> omega

theorem evenExtremes (a : Int) {k : Nat} (hk : 1≤k) :
    zig (a + (k : Int)) (2*k-1) = a ∧
    zig (a + (k : Int)) (2*k) = a + 2*(k : Int) := by
  unfold zig
  split <;> split <;> omega

theorem oddExtremes (a : Int) (k : Nat) :
    zig (a + (k : Int) + 1) (2*k) = a + 2*(k : Int) + 1 ∧
    zig (a + (k : Int) + 1) (2*k+1) = a := by
  rw [zigEven, zigOdd]
  omega

theorem oppositeEnd (r : Int) {k j : Nat} (_hk : 1≤k) (hj : j<2*k) :
    zig r (2*k-1-j) - zig (r + (k : Int)) j =
      if j % 2 = 0 then -(2*(k : Int)) else 0 := by
  unfold zig
  split <;> split <;> omega

/-- The residues used by one Walecki row uniquely recover its row index. -/
theorem rowColorEven {m r : Nat} (_hm : 0<m) (hr : r<m) :
    ((2*r+1)/2)%m = r := by
  have h : (2*r+1)/2 = r := by omega
  rw [h, Nat.mod_eq_of_lt hr]

theorem rowColorOdd {m r : Nat} (hm : 0<m) (hr : r<m) :
    (((2*r + 2*m-1)%(2*m) + 1)/2)%m = r := by
  by_cases h : r=0
  · subst r
    have h₁ : 2*0 + 2*m-1 < 2*m := by omega
    rw [Nat.mod_eq_of_lt h₁]
    have h₂ : (2*0 + 2*m-1+1)/2 = m := by omega
    rw [h₂, Nat.mod_self]
  · have h₁ : 2*r + 2*m-1 = (2*r-1)+2*m := by omega
    rw [h₁, Nat.add_mod_right]
    have h₃ : 2*r-1 < 2*m := by omega
    rw [Nat.mod_eq_of_lt h₃]
    have h₂ : (2*r-1+1)/2 = r := by omega
    rw [h₂, Nat.mod_eq_of_lt hr]

/-- Numerator comparison for the density lower bound, written without subtraction. -/
theorem enoughEdges {m c : Nat} (hm : 2≤m) (hc : 2≤c) :
    (m-1)*(2*m-1) + 2*m < m*(2*m-1)+c := by
  have hh : m = (m-1)+1 := by omega
  have h := congrArg (· * (2*m-1)) hh
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem singletonBudget {n q d h s rows : Nat}
    (hq : n = 1+q+d) (hr : 2*rows = q+s)
    (hb : 2*rows+d ≤ n+h) :
    s≤h+1 := by omega

theorem starNoDescent {n d h s recipients : Nat} (hh : h≤d) (hd : d≤3)
    (hs : s≤h+1) (hr : recipients+h≤d+s)
    (he : 2*recipients+h+1=n) : n≤12 := by omega

#print axioms zigInjective
#print axioms zigAdjacentSum
#print axioms zigInInterval
#print axioms evenExtremes
#print axioms oddExtremes
#print axioms oppositeEnd
#print axioms rowColorEven
#print axioms rowColorOdd
#print axioms enoughEdges
#print axioms singletonBudget
#print axioms starNoDescent
end Zigzag
