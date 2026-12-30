import Lean

namespace FifthFamilyH6

abbrev Slots := Bool × Bool × Bool × Bool

def amount (b : Bool) : Nat := if b then 1 else 0

def place0 : Slots → Slots
  | (false,b,c,d) => (true,b,c,d)
  | (true,false,c,d) => (true,true,c,d)
  | (true,true,false,d) => (true,true,true,d)
  | (true,true,true,d) => (true,true,true,d)

def place1 : Slots → Slots
  | (false,b,c,d) => (true,b,c,d)
  | (true,false,c,d) => (true,true,c,d)
  | (true,true,false,d) => (true,true,true,d)
  | (true,true,true,_) => (true,true,true,true)

def early (h0 h1 b0 b1 : Bool) : Slots :=
  let s : Slots := (h0,h1,false,false)
  let s0 := if b0 then s else place0 s
  if b1 then s0 else place1 s0

theorem earlyCarry (h0 h1 b0 b1 : Bool) :
    let s := early h0 h1 b0 b1
    amount s.2.2.1 + amount s.2.2.2 =
      amount h0 + amount h1 - (amount b0 + amount b1) ∧
      (s.2.2.2 = true → s.2.2.1 = true) := by
  cases h0 <;> cases h1 <;> cases b0 <;> cases b1 <;> decide

def closeCount : List Bool → Nat
  | [] => 0
  | b::bs => amount b + closeCount bs

def carryStep (c : Nat) (closed : Bool) : Nat :=
  if closed then c-1 else c

def carryRun (c : Nat) : List Bool → Nat
  | [] => c
  | b::bs => carryRun (carryStep c b) bs

theorem carryFormula (bs : List Bool) (c : Nat) :
    carryRun c bs = c-closeCount bs := by
  induction bs generalizing c with
  | nil => simp [carryRun, closeCount]
  | cons b bs ih =>
    simp only [carryRun, closeCount, ih]
    cases b <;> simp [carryStep, amount] <;> omega

theorem highFormula (h0 h1 b0 b1 : Bool) (bs : List Bool) :
    let s := early h0 h1 b0 b1
    carryRun (amount s.2.2.1 + amount s.2.2.2) bs =
      amount h0 + amount h1 - (amount b0 + amount b1 + closeCount bs) := by
  simp only
  rw [carryFormula, (earlyCarry h0 h1 b0 b1).1]
  omega

theorem population (h b : Nat) :
    b+h+2*(h-b)-2*h = b+h-2*min h b := by
  by_cases e : h ≤ b
  · rw [Nat.min_eq_left e]
    omega
  · rw [Nat.min_eq_right (by omega : b ≤ h)]
    omega

theorem positiveMixedDecrease (h b : Nat) (hh : 0<h) (hb : 0<b) :
    b+h-2*min h b < b+h := by
  by_cases e : h ≤ b
  · rw [Nat.min_eq_left e]
    omega
  · rw [Nat.min_eq_right (by omega : b ≤ h)]
    omega

#print axioms earlyCarry
#print axioms carryFormula
#print axioms highFormula
#print axioms population
#print axioms positiveMixedDecrease
end FifthFamilyH6
