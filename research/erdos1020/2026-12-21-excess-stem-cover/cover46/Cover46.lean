import Std
namespace ExcessStem46
set_option maxHeartbeats 5000000

theorem board_gap (t : Int) (h0 : 3 ≤ t) (h1 : t ≤ 39) :
    301 ≤ (46-t)*(4+t) := by
  have p := Int.mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ 39-t by omega)
  have e : (46-t)*(4+t)-301=(t-3)*(39-t) := by grind
  omega

theorem hall_44x40 (q : Int) (h0 : 3 ≤ q) (h1 : q ≤ 40) :
    126 ≤ q*(45-q) := by
  have p := Int.mul_nonneg (show 0 ≤ q-3 by omega) (show 0 ≤ 40-q by omega)
  have e : q*(45-q)-126=(q-3)*(40-q)+2*(q-3) := by grind
  omega

theorem hall_42x39 (q : Int) (h0 : 2 ≤ q) (h1 : q ≤ 39) :
    82 ≤ q*(43-q) := by
  have p := Int.mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ 39-q by omega)
  have e : q*(43-q)-82=(q-2)*(39-q)+2*(q-2) := by grind
  omega

theorem hall_43x39 (q : Int) (h0 : 2 ≤ q) (h1 : q ≤ 39) :
    84 ≤ q*(44-q) := by
  have p := Int.mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ 39-q by omega)
  have e : q*(44-q)-84=(q-2)*(39-q)+3*(q-2) := by grind
  omega

def c (n k : Nat) : Nat :=
  (List.range k).foldl (fun z i => z*(n-i)) 1 /
  ((List.range k).foldl (fun z i => z*(i+1)) 1)
def theta : Rat := (c 178 3 : Rat)/c 178 4
def phi : Rat := (c 178 2 : Rat)/c 178 4
def delta : Rat := 44 * ((c 6 2 : Rat)*c 178 3 + (c 6 3 : Rat)*c 178 2 +
    (c 6 4 : Rat)*178 + (c 6 5 : Rat)) / c 178 4

theorem exact_arithmetic :
    theta=4/175 ∧ phi=3/7700 ∧ delta=2025768/131275 ∧ delta<16 ∧
    delta<37 ∧ 44*4 ≤ (178 : Nat) := by decide +kernel

theorem case_gates :
  80+delta < 4*((c 46 2 : Rat)*theta+(c 46 3 : Rat)*phi) ∧
  80+delta < 10+4*(c 44 2 : Rat)*theta ∧
  80+delta < 90+2*(c 45 2 : Rat)*theta ∧
  264+delta < 230+(5/2)*(c 46 2 : Rat)*(42/46)*theta ∧
  264+delta < 276+2*(c 46 2 : Rat)*theta ∧
  264+delta < 225+4*(c 44 2 : Rat)*theta ∧
  264+delta < 270+(5/2)*(c 45 2 : Rat)*theta ∧
  delta < 4*(c 44 2 : Rat)*theta := by decide +kernel

#print axioms board_gap
#print axioms hall_44x40
#print axioms hall_42x39
#print axioms hall_43x39
#print axioms exact_arithmetic
#print axioms case_gates
end ExcessStem46
