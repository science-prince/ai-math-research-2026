import Lean

namespace Wider70EarlyDaughterBudget

def nAge (n U V w : Nat) : Nat := n-(2*(U+V+w)-2)
def sAge (n U V w : Nat) : Nat := n-2*(U+V+w+1)
def pAge (T U V w : Nat) : Nat := T-2*(U+V+w)

/-- At offset +4 the only new north clock fits the old depth-two budget. -/
theorem depth_one_north {Q U V w n : Nat} (width : 2≤w)
    (addr : Q=3*U+V+2*w) (east : V+2*w≤U) (early : 10*Q≤n+7) :
    73*w-4≤nAge n U V w := by
  unfold nAge
  omega

/-- At offset +4 a daughter's slant budget is 38w−7 unless it is central. -/
theorem depth_one_slant {Q U V w n : Nat} (width : 2≤w)
    (addr : Q=3*(U+V)+4*w) (early : 10*Q≤n+7) :
    38*w-7≤sAge n U V w ∨
      (Q=4*w ∧ U=0 ∧ V=0 ∧ 38*w-9≤sAge n U V w) := by
  unfold sAge
  omega

theorem base_oblique_floor {H U V w T : Nat} (wide : 4≤H)
    (fits : U+V+w+w≤H) (early : 6*H≤T+10) :
    2*H≤T ∧ 2*w+6≤pAge T U V w := by
  unfold pAge
  omega

theorem base_oblique_far {H U V w T : Nat} (width : 2≤w)
    (addr : H=3*U+V+2*w) (east : V+2*w≤U) (early : 6*H≤T+10) :
    10*w-4≤pAge T U V w := by
  unfold pAge
  omega

theorem base_oblique_high {H U V w T : Nat} (width : 2≤w)
    (addr : H=3*U+V+4*w) (early : 6*H≤T+10) :
    22*w-10≤pAge T U V w := by
  unfold pAge
  omega

theorem offset_oblique_floor {H U V w T : Nat} (wide : 4≤H)
    (fits : U+V+w+w≤H) (early : 38*H≤T+9) :
    2*H≤T ∧ 2*w+6≤pAge T U V w := by
  unfold pAge
  omega

theorem offset_oblique_far {H U V w T : Nat} (width : 2≤w)
    (addr : H=3*U+V+2*w) (east : V+2*w≤U) (early : 38*H≤T+9) :
    73*w-4≤pAge T U V w := by
  unfold pAge
  omega

/-- The credited old capacity certificates tolerate the earlier tail deadline:
compact checks for 4≤w≤16, the recorded 610 remaining sites at w=32,
and the exact 706-site cage for w≥64. -/
theorem earlier_tail_budget {w T : Nat} (size : 4≤w)
    (shape : w≤16 ∨ w=32 ∨ 64≤w) (early : 22*w≤T+10) :
    (w≤16 ∧ 2*w+2≤T) ∨ (w=32 ∧ 675≤T) ∨ (64≤w ∧ 2*w+706<T) := by
  omega

#print axioms depth_one_north
#print axioms depth_one_slant
#print axioms base_oblique_floor
#print axioms base_oblique_far
#print axioms base_oblique_high
#print axioms offset_oblique_floor
#print axioms offset_oblique_far
#print axioms earlier_tail_budget

end Wider70EarlyDaughterBudget
