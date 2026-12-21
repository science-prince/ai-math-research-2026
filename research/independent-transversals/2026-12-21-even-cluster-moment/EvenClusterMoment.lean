import Std

namespace EvenClusterMoment

def base : List (List Int) :=
  [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]

def flip : List (List Int) :=
  [[-1, -1, -1, -1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]

def cell (A : List (List Int)) (i j : Nat) : Int :=
  (A[i]?.getD [])[j]?.getD 0

def pairWeights (A : List (List Int)) : List Int :=
  [ (0,1), (0,2), (0,3), (1,2), (1,3), (2,3) ].map fun (i,k) =>
    ((List.range 4).map fun j => cell A i j * cell A k j).sum

def quadWeight (A : List (List Int)) : Int :=
  -2 * ((List.range 4).map fun j =>
    ((List.range 4).map fun i => cell A i j).prod).sum

def chosen (c mask i j : Nat) (A : List (List Int)) : Nat :=
  if (cell A i j == 1) == (mask / 2^j % 2 == 0) then c-1 else 1

def totalSigns (c : Nat) (A : List (List Int)) : Nat :=
  ((List.range 16).map fun mask => ((List.range 4).map fun i =>
    ((List.range 4).map fun j => chosen c mask i j A).sum).prod).sum

theorem pair_zero : pairWeights base = [0,0,0,0,0,0] ∧
    pairWeights flip = [0,0,0,0,0,0] := by decide

theorem quad_opposite : quadWeight base = -8 ∧ quadWeight flip = 8 := by decide

theorem sign_moments : totalSigns 73 base = 8*883332031 ∧
    totalSigns 73 flip = 8*934155393 := by decide

theorem strict_gap :
    32*73^4 < 2*147^4 ∧ 2*147^4 < 32*73^4 + (73-2)^4 := by decide

theorem coefficient_table :
    (1 - 3 * 1 : Int) = -2 ∧ (1 - 5 * 1 - 10 * (-2) : Int) = 16 ∧
    (1 - 7 * 1 - 35 * (-2) - 21 * 16 : Int) = -272 := by decide

theorem gmean_ceiling : 4096*(73-1)^2 < 2*147^4 := by decide

#print axioms pair_zero
#print axioms quad_opposite
#print axioms sign_moments
#print axioms strict_gap
#print axioms coefficient_table
#print axioms gmean_ceiling

end EvenClusterMoment
