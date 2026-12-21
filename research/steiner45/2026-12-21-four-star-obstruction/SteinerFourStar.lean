import Std

namespace SteinerFourStar

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def tr (g j : Nat) : Nat :=
  let a := g/9
  let b := g/3%3
  let c := g%3
  let u := j/3
  let v := j%3
  3*((u+b)%3) + (v+c+a*u)%3

def indices : List Nat := List.range 9
def points (A : Nat) : List Nat := indices.filter A.testBit
def size (A : Nat) : Nat := (points A).length
def dev (g A : Nat) : Nat := ((points A).map fun j => 2^(tr g j)).sum
def orb (A : Nat) : List Nat := ((List.range 27).map (fun g => dev g A)).eraseDups

def reps4 : List Nat := [15,27,57,75,77,78]
def reps5 : List Nat := [31,59,79,91,93,94]
def covers (reps : List Nat) (k : Nat) : Bool :=
  let all := reps.flatMap orb
  -- The displayed orbits are disjoint, have the stated size, and exhaust the k-sets.
  all.length == 126 && all.eraseDups.length == 126 &&
    all.all (fun A => A<512 && size A == k) &&
    (List.range 512).countP (fun A => size A == k) == 126

theorem fourMaskOrbits : covers reps4 4 = true := by decide
theorem fiveMaskOrbits : covers reps5 5 = true := by decide
theorem smallOrbitLengths :
    (reps4.map fun A => (orb A).length) = [9,27,9,27,27,27] ∧
    (reps5.map fun A => (orb A).length) = [9,9,27,27,27,27] := by decide

def free4 := [27,75,77,78]
def free5 := [79,91,93,94]
def avoids (U A : Nat) : Bool := (orb U).all (fun V => V &&& A != V)
def allowed (U : Nat) := free5.filter (avoids U)

theorem avoidTable :
    (free4.map allowed) = [[79],[94],[91],[93]] := by decide

-- Translating any orbit pair so its first member is the representative reduces
-- the pairwise check on an entire orbit to this representative check.
def inter (A B : Nat) : Nat := size (A &&& B)
theorem allowedOrbitCollision :
    (free5.all
      (fun A => ((orb A).filter (fun B => A != B)).all
        (fun B => 2 ≤ inter A B))) = true := by decide

theorem uniqueFifteen (a b c : Nat)
    (h₁ : 2*a+3*b ≤ 28) (h₂ : 2*a+3*c ≤ 28)
    (h₃ : 6*a+10*b+30*c ≤ 168) (h₄ : 6*a+30*b+10*c ≤ 168)
    (h₅ : 15 ≤ a+b+c) : a=11 ∧ b=2 ∧ c=2 := by
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 11 := by omega
  have h : a=10 ∨ a=11 := by omega
  rcases h with h | h <;> omega

theorem capAfterExcludedCase (a b c : Nat)
    (h₁ : 2*a+3*b ≤ 28) (h₂ : 2*a+3*c ≤ 28)
    (h₃ : 6*a+10*b+30*c ≤ 168) (h₄ : 6*a+30*b+10*c ≤ 168)
    (hexcl : ¬ (a=11 ∧ b=2 ∧ c=2)) : a+b+c ≤ 14 := by
  by_cases ok : a+b+c ≤ 14
  · exact ok
  · have hf : 15 ≤ a+b+c := by omega
    exact (hexcl (uniqueFifteen a b c h₁ h₂ h₃ h₄ hf)).elim

theorem residualCounts : 35-5*3=20 ∧ (36*20/2=360) ∧ 360/3=120 ∧
    360/10=36 ∧ (336-14=322) ∧ (413+27*(84+322)=11375) := by decide

#print axioms fourMaskOrbits
#print axioms fiveMaskOrbits
#print axioms smallOrbitLengths
#print axioms avoidTable
#print axioms allowedOrbitCollision
#print axioms uniqueFifteen
#print axioms capAfterExcludedCase
#print axioms residualCounts

end SteinerFourStar
