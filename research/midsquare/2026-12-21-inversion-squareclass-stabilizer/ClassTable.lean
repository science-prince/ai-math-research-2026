import Std
namespace MidsquareInversion

-- Positive unit residue, with 8 added for odd valuation. A primitive
-- pair with at least one odd coordinate always has valuation 0 or 1.
def cl (x y : Nat) : Nat :=
  let q := (x*x + y*y) % 16
  if q%2 = 1 then q%8 else if q%4 = 2 then 8 + (q/2)%8 else 0

def same (l x y : Nat) : Bool :=
  let u := (x + 16 - l) % 16
  let v := (y + 16 - l) % 16
  cl x y == cl u y && cl x y == cl x v && cl x y == cl u v

def prim (x y : Nat) : Prop := x%2 = 1 ∨ y%2 = 1

set_option maxRecDepth 16384 in
theorem scaledOne :
  ∀ x y : Fin 16, prim x.val y.val →
    same 2 x.val y.val = decide (x.val%4 = 1 ∧ y.val%4 = 1) := by first | (unfold prim; decide) | decide

set_option maxRecDepth 16384 in
theorem scaledTwo :
  ∀ x y : Fin 16, prim x.val y.val →
    same 4 x.val y.val = decide (x.val%2 ≠ y.val%2) := by first | (unfold prim; decide) | decide

set_option maxRecDepth 16384 in
theorem scaledHigher :
  ∀ x y : Fin 16, prim x.val y.val →
    same 0 x.val y.val && same 8 x.val y.val := by first | (unfold prim; decide) | decide

set_option maxRecDepth 16384 in
theorem integral :
  ∀ x y : Fin 16, same 1 x.val y.val = false := by first | (unfold prim; decide) | decide

set_option maxRecDepth 16384 in
theorem tagTable :
  ∀ x y : Fin 16, prim x.val y.val →
    if x.val%2 = y.val%2 then cl x.val y.val = 9 ∨ cl x.val y.val = 13
    else cl x.val y.val = (if x.val%4 = 0 ∨ y.val%4 = 0 then 1 else 5) := by first | (unfold prim; decide) | decide

#print axioms scaledOne
#print axioms scaledTwo
#print axioms scaledHigher
#print axioms integral
#print axioms tagTable
end MidsquareInversion
