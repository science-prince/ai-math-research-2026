import Std

namespace Steiner45Symmetry

theorem noA5Profile (a b c d e : Nat)
    (hs : a + 2*b + 3*c + 4*d + 6*e = 9)
    (h₂ : a + 2*b + 3*c + 2*e = 1 ∨ a + 2*b + 3*c + 2*e = 3)
    (h₃ : 2*a + b + 2*d = 0 ∨ 2*a + b + 2*d = 3) :
    False := by omega

theorem primeOrderBound :
    45 * 44 * 43 * 42 = 7 * 510840 ∧ 510840 = 43 * 11880 ∧
      11880 = 8 * 27 * 5 * 11 ∧ 11880 = 60 * 198 := by decide

def smallSimpleOrders : List Nat :=
  [60,168,360,504,660,1092,2448,2520,3420,4080,5616,6048,6072,7800,7920,9828]

theorem smallSimpleDivisors :
    smallSimpleOrders.filter (fun k => 11880 % k == 0) = [60,360,660] := by decide

theorem noProperBlockForEleven :
    (List.range 45).filter (fun k => decide (1<k) && 45 % k == 0 && k % 11 == 1) = [] := by
  decide

theorem uniqueSylowFiveInHall :
    (List.range 28).filter (fun k => 27 % k == 0 && k % 5 == 1) = [1] := by decide

theorem uniqueSylowFiveInFull :
    (List.range 9).filter (fun k => 8 % k == 0 && k % 5 == 1) = [1] := by decide

theorem oddKernelDivisors :
    (List.range 199).filter (fun k => 198 % k == 0 && k % 2 == 1) =
      [1,3,9,11,33,99] := by decide

end Steiner45Symmetry

#print axioms Steiner45Symmetry.noA5Profile
#print axioms Steiner45Symmetry.primeOrderBound
#print axioms Steiner45Symmetry.smallSimpleDivisors
#print axioms Steiner45Symmetry.noProperBlockForEleven
#print axioms Steiner45Symmetry.uniqueSylowFiveInHall
#print axioms Steiner45Symmetry.uniqueSylowFiveInFull
#print axioms Steiner45Symmetry.oddKernelDivisors
