import Std
namespace OutsideClique
theorem conditionalOrder (n d a : Nat) (h : n = 1+d+a)
    (hd : 23 ≤ d) (ha : 7 ≤ a) : 31 ≤ n := by omega
#print axioms conditionalOrder
end OutsideClique
