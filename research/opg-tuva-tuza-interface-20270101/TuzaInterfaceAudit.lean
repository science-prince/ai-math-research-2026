import Init
set_option maxRecDepth 4000

namespace TuzaInterfaceAudit

theorem largeGainThree (a b p : Nat) (h : 2 ≤ p) :
    2 * a + 2 * b + 3 ≤ 2 * (a + b + p) := by omega

theorem positiveGainTwo (a b p : Nat) (h : 1 ≤ p) :
    2 * a + 2 * b + 2 ≤ 2 * (a + b + p) := by omega

theorem singletonDichotomy (a₁ a₂ a₃ b₁ b₂ b₃ : Nat)
    (h₁ : a₁ + b₁ > 0) (h₂ : a₂ + b₂ > 0) (h₃ : a₃ + b₃ > 0)
    (h₁₂ : a₁ + b₂ ≤ 1) (h₁₃ : a₁ + b₃ ≤ 1)
    (h₂₁ : a₂ + b₁ ≤ 1) (h₂₃ : a₂ + b₃ ≤ 1)
    (h₃₁ : a₃ + b₁ ≤ 1) (h₃₂ : a₃ + b₂ ≤ 1) :
    (a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨
    (b₁ = 1 ∧ b₂ = 1 ∧ b₃ = 1 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) := by
  omega

theorem inducedPairVanishing (b₁₂ b₁₃ b₂₃ : Nat)
    (h₁ : 1 + b₂₃ ≤ 1) (h₂ : 1 + b₁₃ ≤ 1) (h₃ : 1 + b₁₂ ≤ 1) :
    b₁₂ = 0 ∧ b₁₃ = 0 ∧ b₂₃ = 0 := by omega

theorem monoBranchCosts (r : Nat) (h : 5 ≤ r) :
    7 + 9 + r + 3 ≤ 2 * (7 + r) := by omega

theorem replacementFive : 21 + 5 ≤ 2 * (5 + 8) := by decide
theorem replacementSix : 28 ≤ 2 * (6 + 8) := by decide
theorem packedStarSeven : 28 ≤ 2 * (7 + 7) := by decide
theorem balancedTwoStar (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 4) :
    16 + a + b ≤ 2 * (8 + 4) := by omega

def enc (a b : Nat) : Nat := 8 * min a b + max a b
def edges (a b c : Nat) : List Nat := [enc a b, enc a c, enc b c]

def fano : List Nat :=
    edges 0 1 2 ++ edges 0 3 4 ++ edges 0 5 6 ++ edges 1 3 5 ++
    edges 1 4 6 ++ edges 2 3 6 ++ edges 2 4 5

def eight : List Nat :=
    edges 0 1 7 ++ edges 0 2 3 ++ edges 0 4 5 ++ edges 1 2 4 ++
    edges 1 3 6 ++ edges 2 5 6 ++ edges 3 5 7 ++ edges 4 6 7

def kEight : List Nat := (List.range 8).flatMap fun a =>
  ((List.range 8).filter (fun b => a < b)).map (enc a)

def distinct : List Nat → Bool
  | [] => true
  | a :: t => !(t.contains a) && distinct t

theorem fanoDistinct : fano.length = 21 ∧ distinct fano = true := by decide
theorem eightDistinct : eight.length = 24 ∧ distinct eight = true := by decide
theorem eightLeave : (kEight.filter (fun a => !(eight.contains a))) =
    [enc 0 6, enc 1 5, enc 2 7, enc 3 4] := by decide

#print axioms largeGainThree
#print axioms positiveGainTwo
#print axioms singletonDichotomy
#print axioms inducedPairVanishing
#print axioms monoBranchCosts
#print axioms replacementFive
#print axioms replacementSix
#print axioms packedStarSeven
#print axioms balancedTwoStar
#print axioms fanoDistinct
#print axioms eightDistinct
#print axioms eightLeave
end TuzaInterfaceAudit
