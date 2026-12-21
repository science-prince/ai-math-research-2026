import Std.Tactic
namespace NextSeparator628

theorem maxDegreeFourWouldGlue {s t : Nat} (hs : 2 ≤ s) (ht : 4 ≤ t) (he : t ≤ 4*s+3) :
    4*s+3-t ≤ 4*(s-1)+3 := by omega

theorem secondBranchBudget {s t : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t) (he : t ≤ 4*s) :
    4*s-t ≤ 4*(s-1)+2 ∧ (3 ≤ t → 4*s-t ≤ 4*(s-1)+1) := by omega

theorem plainTwoStars {p n j : Nat} (hes : 2*n+j≤4*p+4) (hfail : p+1<n-p) :
    n=2*p+2 ∧ j=0 := by omega

theorem tripleStarException {p z h j : Nat} (hp : 1 ≤ p) (hz : 1 ≤ z)
    (he : 3*p+3*z+2*h+j ≤ 4*p+4) (hfail : p+1 < 2*z+h) :
    (p=1 ∧ z=1 ∧ h=1 ∧ j=0) ∨ (p=2 ∧ z=2 ∧ h=0 ∧ j=0) := by omega

theorem selectFlexible {s c f : Nat} (hs : 2≤s) (h : 2*c+f = 2*s-3) :
    ∃ x ≤ f, c+x ≤ s-1 ∧ c+(f-x) ≤ s-2 := by
  refine ⟨s-1-c, ?_, ?_, ?_⟩ <;> omega

theorem oddLongPathSaving {j : Nat} (hj : 3≤j) :
    ∃ a b c d : Nat, a+b+c+d+1=j ∧ 1≤b ∧ 1≤c ∧
      a+c ≤ b+d+1 ∧ b+d ≤ a+c+1 := by
  refine ⟨(j-1)/2-1, (j-1)-(j-1)/2, 1, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mixedMissingDiagonal {s a b : Nat} (hs : 2 ≤ s) (ha : a≤2*s-3)
    (hb : b≤2*s-3) : a+b < 4*s-4 := by omega

theorem mixedCrossP3 {s a b d : Nat} (hs : 2≤s) (ha : a≤2*s-3)
    (hb : b≤2*s-3) (hd : d=2 ∨ d=4) :
    a+b < 4*s-2-d+(if d=4 then 1 else 0) := by
  rcases hd with h|h <;> subst d <;> simp <;> omega

theorem mixedCrossTight {s dx dy lou rou : Nat} (hs : 2≤s)
    (hx : dx≤2*s-3) (hy : dy≤2*s-3)
    (hident : lou+1≤dx ∧ rou+1≤dy) (hout : 4*s-8≤lou+rou) :
    dx=2*s-3 ∧ dy=2*s-3 ∧ lou=2*s-4 ∧ rou=2*s-4 := by omega

theorem wholeBlock {s j : Nat} (hs : 2≤s) (hj : j≤4)
    (hdeg : 4+(2*s-4-j)+1≤2*s-3) : j=4 := by omega

theorem parityFromBlocks {s k : Nat} (hs : 2≤s) (he : 4*k=2*s-4) :
    s%2=0 := by omega

theorem cutoffBounds {s a : Nat} (hs : 4≤s) (h : s=a-1) :
    4*s+3=4*a-1 ∧ 2*s-3=2*a-5 ∧ 2*s-2=2*a-4 := by omega

theorem oddCase {s p : Nat} (hs : 2≤s) (h : p=s-1) (hodd : s%2=1) :
    p%2=0 ∧ 2*p=2*s-2 := by omega

#print axioms maxDegreeFourWouldGlue
#print axioms secondBranchBudget
#print axioms plainTwoStars
#print axioms tripleStarException
#print axioms selectFlexible
#print axioms oddLongPathSaving
#print axioms mixedMissingDiagonal
#print axioms mixedCrossP3
#print axioms mixedCrossTight
#print axioms wholeBlock
#print axioms parityFromBlocks
#print axioms cutoffBounds
#print axioms oddCase
end NextSeparator628
