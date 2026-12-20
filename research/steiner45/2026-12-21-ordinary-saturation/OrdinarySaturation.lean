import Std
namespace SteinerOrdinarySaturation

def bits (m : Nat) : List Nat := (List.range 9).filter (fun j => m.testBit j)
def gcoords (i : Nat) : Nat × Nat × Nat := (i / 9, i / 3 % 3, i % 3)
def image (ySide : Bool) (g i : Nat) : Nat :=
  let (a,b,c) := gcoords g
  let u := i / 3
  let v := i % 3
  if ySide then
    3 * ((u+a)%3) + (v+c+9-(a+u)*b)%3
  else 3 * ((u+b)%3) + (v+c+a*u)%3
def move (ySide : Bool) (g m : Nat) : Nat :=
  ((bits m).map (fun i => 2^(image ySide g i))).sum
def orbit (ySide : Bool) (m : Nat) : List Nat :=
  ((List.range 27).map (fun g => move ySide g m)).eraseDups
def starMasks := (List.range 512).filter (fun m => (bits m).length == 5)
def freeRepresentatives (side : Bool) : List Nat :=
  starMasks.filter (fun m =>
    let o := orbit side m
    o.length == 27 && o.all (m ≤ ·))
def fixedNines (side : Bool) : Nat :=
  (starMasks.filter (fun m => (orbit side m).length == 9)).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem ordinary_families :
    freeRepresentatives false = [79,91,93,94] ∧
    freeRepresentatives true = [79,91,93,94] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem stabilized_counts : fixedNines false = 18 ∧ fixedNines true = 18 := by decide

theorem lifted_counts : 1385 * 84 = 116340 ∧ 972 = 27 * 36 ∧ 6 * 7 = 42 := by decide

#print axioms ordinary_families
#print axioms stabilized_counts
#print axioms lifted_counts
end SteinerOrdinarySaturation
