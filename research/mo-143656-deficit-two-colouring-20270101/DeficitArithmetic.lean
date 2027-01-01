import Init

namespace MatchingDeficitAudit

theorem criticalSize (n e d z : Nat)
    (critical : 9*n ≤ 4*e + 5)
    (lineUpper : 2*e ≤ 3*n + 9*d + 2*z) :
    3*n ≤ 18*d + 4*z + 5 := by omega

theorem degreeTwoMinimumSize (n d z : Nat)
    (count : 3*n ≤ 18*d + 4*z + 5)
    (doubleBound : 2*z ≤ 3*d) :
    n ≤ 8*d + 1 := by omega

theorem doubleCodegreeForcesDeficit (t m n : Nat)
    (hm : t+1 ≤ m) (hn : t+1 ≤ n) :
    2*t+2 ≤ m+n := by omega

theorem opposeOneExcludesPair (meet : Nat)
    (bound : meet ≤ 2*1-1) :
    ¬(2 ≤ meet) := by omega

theorem zeroDoubleNoThirteen (e h l q : Nat)
    (hmax : h ≤ 6)
    (line : 2*e + l + 2*q = 39 + 3*h)
    (critical : 9*13 ≤ 4*e+5)
    (parity : h=6 → 3 ≤ l) : False := by
  by_cases he : h=6
  · have hh := parity he
    omega
  · omega

theorem oneDoubleNoFifteen (e h t l q : Nat)
    (hmax : h+ t ≤ 5) (tmax : t ≤ 1)
    (line : 2*e + l + 2*q = 45 + 3*h + 8*t)
    (critical : 9*15 ≤ 4*e+5)
    (parity : t=1 → h=4 → 3 ≤ l) : False := by
  by_cases ht : t=1
  · by_cases hh : h=4
    · have hp := parity ht hh
      omega
    · omega
  · omega

#print axioms criticalSize
#print axioms degreeTwoMinimumSize
#print axioms doubleCodegreeForcesDeficit
#print axioms opposeOneExcludesPair
#print axioms zeroDoubleNoThirteen
#print axioms oneDoubleNoFifteen

end MatchingDeficitAudit
