import Std

namespace Erdos556CommonDeletionAudit

/- Arithmetic and concrete evidence only. No encoding or proof of H2 here. -/

theorem profile_partition (k a b c d : Nat) (hk : 4 ≤ k)
    (_hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hs : a + b + c + d = k + 1) :
    a ≤ k - 2 ∨
    (a = k - 1 ∧ ((b = 2 ∧ c = 0 ∧ d = 0) ∨ (b = 1 ∧ c = 1 ∧ d = 0))) ∨
    (a = k ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (a = k + 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega

theorem no_two_narrow (k d₁ d₂ : Nat)
    (hk : 4 ≤ k) (hs : d₁ + d₂ ≤ k + 1) (h₁ : k - 1 ≤ d₁) :
    d₂ ≤ k - 2 := by omega

theorem pair_size (k a b : Nat) (hk : 4 ≤ k) (hs : a + b ≤ k + 1) :
    2 * k + 1 ≤ (2 * k - a) + (2 * k - b) := by omega

theorem capacity (k s : Nat) (hmin : k + 2 ≤ s) (hmax : s ≤ 2 * k) :
    (2 * k + 1 - s) + 1 ≤ s - 2 := by omega

theorem concentrated_cohort (s dA dB dC dD pA pB pC pD : Nat)
    (hs : s = dA + dB + dC + dD + 1) (hp : s = pA + pB + pC + pD)
    (pb : pB ≤ dB) (pc : pC ≤ dC) (pd : pD ≤ dD) :
    dA + 1 ≤ pA := by omega

theorem length_identities (k : Nat) (hk : 4 ≤ k) :
    2 + (2 * k - 4) + 3 = 2 * k + 1 ∧
    1 + (2 * k - 3) + 3 = 2 * k + 1 ∧
    2 + (2 * k - 5) + 4 = 2 * k + 1 ∧
    (2 * k - 6) + 7 = 2 * k + 1 ∧
    (2 * k - 2) + 3 = 2 * k + 1 := by omega

theorem bipartite_budgets (k : Nat) (hk : 4 ≤ k) :
    ((2 * k - 4) / 2 + 1 ≤ k - 1) ∧
    ((2 * k - 3 + 1) / 2 ≤ k - 1) ∧
    ((2 * k - 5 + 1) / 2 ≤ k - 1) ∧
    ((2 * k - 6) / 2 + 1 ≤ k - 1) ∧
    ((2 * k - 2) / 2 + 1 = k) ∧
    ((2 * k - 2) / 2 = k - 1) := by omega

theorem concentrated_green_budget (k : Nat) (hk : 4 ≤ k) :
    k ≤ 2 * k - 4 ∧ k ≤ 2 * k - 3 := by omega

theorem p4_complement_budget (k : Nat) (hk : 4 ≤ k) :
    3 * k + 1 < 3 * (k + 1) ∧ 2 * k + 1 ≤ 3 * k + 1 - 2 ∧
    2 * k - (k - 1) = k + 1 := by omega

/-- The two exact all-covered activity patterns, checked over 2^8 possibilities. -/
theorem activity_diagonal :
    ∀ bA bB bC bD gA gB gC gD : Bool,
      (bA && bB) = false → (bC && bD) = false →
      (gA && gC) = false → (gB && gD) = false →
      (bA || gA) = true → (bB || gB) = true →
      (bC || gC) = true → (bD || gD) = true →
      (bA = true ∧ bD = true ∧ gB = true ∧ gC = true) ∨
      (bB = true ∧ bC = true ∧ gA = true ∧ gD = true) := by
  intro bA bB
  cases bA <;> cases bB <;> decide

/-- In the hard rich-green profile, use no blue restriction on AB. -/
theorem no_green_in_a_b :
    ∀ bC bD gA gB gC gD : Bool,
      (bC && bD) = false →
      (gA && gC) = false → (gB && gD) = false →
      (gA && gD) = false → (gB && gC) = false →
      (bC || gC) = true → (bD || gD) = true →
      gA = false ∧ gB = false := by decide

def coreCell (v : Nat) : Nat :=
  if v < 3 then 0 else if v < 11 then 1 else if v < 19 then 2 else if v < 27 then 3 else 4

/-- Blue = 1, green = 2, red = 0, using the labels of the paper witness. -/
def color (x y : Nat) : Nat :=
  let u := min x y
  let v := max x y
  let a := coreCell u
  let b := coreCell v
  if a == b then 0
  else if b == 4 then
    if u == 6 || u == 26 then 2
    else if u < 6 || (11 ≤ u && u < 18) || (19 ≤ u && u < 26) then 1
    else 0
  else if a == 0 && b == 1 || a == 2 && b == 3 || a == 0 && b == 3 then 1
  else if a == 0 && b == 2 || a == 1 && b == 3 then 2
  else if ((v - 11) + 8 - (u - 3)) % 8 < 4 then 1 else 2

def isCycle (c : Nat) (vs : List Nat) : Bool :=
  (vs.eraseDups.length == vs.length) &&
  (vs.zip (vs.drop 1 ++ vs.take 1)).all (fun (x,y) => color x y == c)

def blueCoreMatching : List (Nat × Nat) :=
  [(0,3),(1,4),(2,5),(11,19),(12,20),(13,21),(14,22),(15,23),(16,24),(17,25)]

theorem blue_cycle_witness :
    isCycle 1 [27,11,19,12,20,13,21,14,22] = true := by decide

theorem witnesses_all_nonbipartite :
    (isCycle 0 [3,4,5] && isCycle 1 [27,0,3] && isCycle 2 [27,6,26]) = true := by decide

theorem rainbow_witness :
    color 3 7 = 0 ∧ color 3 11 = 1 ∧ color 7 11 = 2 := by decide

theorem matching_certificate :
    (blueCoreMatching.length = 10) ∧
    ((blueCoreMatching.flatMap fun (a,b) => [a,b]).eraseDups.length = 20) ∧
    (blueCoreMatching.all fun (a,b) =>
      (color a b == 1) &&
      (List.range 6).all (fun j => color a (27+j) == 1 && color b (27+j) == 1)) = true := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem core_bipartite_certificate :
    ((List.range 27).all fun x =>
      (List.range 27).all fun y =>
        (color x y != 1 || coreCell x % 2 != coreCell y % 2) &&
        (color x y != 2 || coreCell x / 2 != coreCell y / 2)) = true := by decide

#print axioms profile_partition
#print axioms length_identities
#print axioms bipartite_budgets
#print axioms activity_diagonal
#print axioms no_green_in_a_b
#print axioms blue_cycle_witness
#print axioms matching_certificate
#print axioms core_bipartite_certificate

end Erdos556CommonDeletionAudit
