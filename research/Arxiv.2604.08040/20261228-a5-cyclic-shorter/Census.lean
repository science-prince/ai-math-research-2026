import Lean

/- Independent finite audit: explicit 5-point permutation tables, inversion parity,
   and sorted sets of encoded powers. No Mathlib adapter or submission claim. -/
namespace WiderA5Census

def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun x => (perms n (xs.erase x)).map (x :: ·)

def allPerms : List (List Nat) := perms 5 (List.range 5)

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (· < x) + inversions xs

def evenPerms : List (List Nat) := allPerms.filter fun p => inversions p % 2 == 0

def encode (p : List Nat) : Nat := p.foldl (fun a b => 5 * a + b) 0

def id5 : List Nat := List.range 5

def comp (p q : List Nat) : List Nat := q.map fun x => p[x]?.getD 0

def pow (p : List Nat) : Nat → List Nat
  | 0 => id5
  | n + 1 => comp p (pow p n)

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: ins x ys

def powerCodes (p : List Nat) : List Nat :=
  (List.range 5).foldl (fun codes n => ins (encode (pow p n)) codes) []

def cyclicCodes : List (List Nat) := (evenPerms.map powerCodes).eraseDups

theorem allPermutationsCount : allPerms.length = 120 := by decide +kernel

theorem encodingDistinct : (allPerms.map encode).eraseDups.length = 120 := by decide +kernel

theorem a5Count : evenPerms.length = 60 := by decide +kernel

theorem evenPeriods : evenPerms.all (fun p =>
    [1,2,3,5].any (fun d => pow p d == id5)) = true := by decide +kernel

theorem cyclicCount : cyclicCodes.length = 32 := by decide +kernel

theorem bySizes : ([1,2,3,5].map fun k => cyclicCodes.countP (fun S => S.length == k)) =
    [1,15,10,6] := by decide +kernel

#print axioms allPermutationsCount
#print axioms encodingDistinct
#print axioms a5Count
#print axioms evenPeriods
#print axioms cyclicCount
#print axioms bySizes

end WiderA5Census
