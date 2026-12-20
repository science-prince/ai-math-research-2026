import Lean

namespace Erdos677HitFlag

/-- High-digit complement across a low-bit change from zero to one. -/
theorem high_up (h A : Nat) (hA : A < 2*h+1) :
    ((A+h) % (2*h+1) ≥ h) ↔ A < h+1 := by
  by_cases hc : A+h < 2*h+1
  · rw [Nat.mod_eq_of_lt hc]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h+1 ≤ A+h)]
    rw [Nat.mod_eq_of_lt (by omega : A+h-(2*h+1) < 2*h+1)]
    omega

/-- High-digit complement across a low-bit change from one to zero. -/
theorem high_down (h A : Nat) (hA : A < 2*h+1) :
    ((A+h+1) % (2*h+1) ≥ h+1) ↔ A < h := by
  by_cases hc : A+h+1 < 2*h+1
  · rw [Nat.mod_eq_of_lt hc]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h+1 ≤ A+h+1)]
    rw [Nat.mod_eq_of_lt (by omega : A+h+1-(2*h+1) < 2*h+1)]
    omega

def countHit (k n v : Nat) : Nat := (n+k)/v - n/v

def defectExp (k n : Nat) (powers : List Nat) : Nat :=
  powers.foldl (fun v j => v + (countHit k n j - 1)) 0

def hitFlag (k Q n : Nat) : Bool := decide (0 < countHit k n Q)

def safeShift (k Q s : Nat) (powers : List Nat) : Bool :=
  (List.range Q).all (fun n =>
    (hitFlag k Q n != hitFlag k Q ((n+s)%Q)) ||
    (defectExp k n powers == defectExp k ((n+s)%Q) powers))

def safeList (k Q : Nat) (powers : List Nat) : List Nat :=
  (List.range Q).filter (fun s => safeShift k Q s powers)

theorem k10_p3 : safeList 10 27 [3, 9] = [0, 9, 12, 15, 18] := by decide
theorem k12_p3 : safeList 12 27 [3, 9] = [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
theorem k12_p5 : safeList 12 25 [5] = [0, 5, 10, 11, 12, 13, 14, 15, 20] := by decide

theorem k10_new_beyond_reflection (t : Nat) :
    (5 + (3360 + 7560*t)) % 9 ≠ 5 ∧ (5 + (3360 + 7560*t)) % 9 ≠ 2 := by
  have h : 7560*t = 9*(840*t) := by omega
  rw [h, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  decide

theorem k12_new_residues (t : Nat) :
    (17864 + 415800*t) % 27 = 17 ∧
    (17864 + 415800*t) % 25 = 14 ∧
    (17864 + 415800*t) % 8 = 0 ∧
    (17864 + 415800*t) % 7 = 0 ∧
    (17864 + 415800*t) % 11 = 0 := by omega

theorem k10_new_residues (t : Nat) :
    (3360 + 7560*t) % 27 = 12 ∧
    (3360 + 7560*t) % 8 = 0 ∧
    (3360 + 7560*t) % 7 = 0 ∧
    (3360 + 7560*t) % 5 = 0 := by omega

end Erdos677HitFlag

#print axioms Erdos677HitFlag.high_up
#print axioms Erdos677HitFlag.high_down
#print axioms Erdos677HitFlag.k10_p3
#print axioms Erdos677HitFlag.k12_p3
#print axioms Erdos677HitFlag.k12_p5
#print axioms Erdos677HitFlag.k10_new_beyond_reflection
#print axioms Erdos677HitFlag.k12_new_residues
#print axioms Erdos677HitFlag.k10_new_residues
