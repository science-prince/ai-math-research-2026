import Init

namespace SpineTie

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

theorem A_singular : det3 0 1 0 1 0 1 0 1 0 = 0 := by decide

theorem identity_plus_A_nonsingular_binary :
    (det3 1 1 0 1 1 1 0 1 1) % 2 = 1 := by decide

def principalMinorOdd (mask : Nat) : Bool :=
  match mask with
  | 0 => true
  | 1 | 2 | 4 => false
  | 3 | 6 => decide ((0 * 0 - 1 * 1 : Int) % 2 = 1)
  | 5 => false
  | 7 => decide ((det3 0 1 0 1 0 1 0 1 0) % 2 = 1)
  | _ => false

theorem literal_three_tie_masks :
    (List.range 8).filter principalMinorOdd = [0,3,6] := by decide

theorem literal_sum_parity_matches_det :
    ((List.range 8).filter principalMinorOdd).length % 2 =
      (Int.toNat ((det3 1 1 0 1 1 1 0 1 1) % 2)) := by decide

end SpineTie
#print axioms SpineTie.A_singular
#print axioms SpineTie.identity_plus_A_nonsingular_binary
#print axioms SpineTie.literal_three_tie_masks
#print axioms SpineTie.literal_sum_parity_matches_det
