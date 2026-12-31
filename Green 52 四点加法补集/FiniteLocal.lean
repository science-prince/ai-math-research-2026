import Init.Omega

/-
Finite local audits for the paper proof (not the Green52 leaf).
A subset of Q_3 is encoded by an 8-bit integer mask, center x is its input bit x.
-/
namespace Green52FourAudit

def pts : List Nat := List.range 8

def halfGraph (m : Nat) : Bool :=
  pts.all fun x => [0, 1, 2, 4].any fun e => m.testBit (Nat.xor x e)

def hasAntipodes (m : Nat) : Bool :=
  pts.any fun x => m.testBit x && m.testBit (Nat.xor x 7)

def odd3 (x : Nat) : Bool :=
  Bool.xor (x.testBit 0) (Bool.xor (x.testBit 1) (x.testBit 2))

def antipodeFreePlane (m : Nat) : Bool :=
  [1, 2, 4, 7].any fun ell =>
    [false, true].any fun b =>
      pts.all fun x => m.testBit x == (odd3 (Nat.land x ell) == b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem coverTest :
    (List.range 256).all
      (fun m => halfGraph m == (hasAntipodes m || antipodeFreePlane m)) = true := by
  decide

theorem iffForBoundedMask (m : Nat) (hm : m < 256) :
    halfGraph m = (hasAntipodes m || antipodeFreePlane m) := by
  have h := List.all_eq_true.mp coverTest m (List.mem_range.mpr hm)
  cases h₁ : halfGraph m <;> cases h₂ : (hasAntipodes m || antipodeFreePlane m) <;>
    simp [h₁, h₂] at h ⊢

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem noPairMasks :
    (List.range 256).filter (fun m => halfGraph m && !hasAntipodes m) =
      [15, 51, 85, 105, 150, 170, 204, 240] := by
  decide

/-- Central pair of weights for a shift of size 2*s in a block of size 2*r+1.
    o is the support weight inside the shifted coordinates, z outside. -/
theorem centralEven (r s a : Nat) (hs : s ≤ r) (ha : a ≤ 1) :
    ∃ o z : Nat, o ≤ 2*s ∧ z ≤ (2*r+1)-(2*s) ∧
      o+z = r+a ∧ (2*s)-o+z = r+a := by
  refine ⟨s, r+a-s, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Central pair of weights for a shift of size 2*s+1 in a block of size 2*r+1. -/
theorem centralOdd (r s a : Nat) (hs : s ≤ r) (ha : a ≤ 1) :
    ∃ o z : Nat, o ≤ 2*s+1 ∧ z ≤ (2*r+1)-(2*s+1) ∧
      o+z = r+a ∧ (2*s+1)-o+z = r+(1-a) := by
  refine ⟨s+a, r-s, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms coverTest
#print axioms iffForBoundedMask
#print axioms noPairMasks
#print axioms centralEven
#print axioms centralOdd
end Green52FourAudit
