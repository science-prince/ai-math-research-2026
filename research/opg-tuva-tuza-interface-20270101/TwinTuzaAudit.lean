import Init
set_option maxRecDepth 4000

namespace TwinTuzaAudit

theorem resource (m h d c s p : Nat) (δ ε : Nat)
    (boundary : m+3*h ≤ d) (budget : d+c ≤ 2*p)
    (total : p=m+h+δ) (spokes : m+δ≤s) (refined : m+2*δ ≤ s+ε) :
    c+h ≤ s+ε ∧ d+3*c ≤ 4*s+2*ε := by omega

theorem allPackedEdgesCanBeRemoved (vG vH localP τG τH localX : Nat)
    (pack : vH + localP ≤ vG) (cover : τG ≤ τH + localX)
    (localFactor : localX ≤ 2*localP) (residual : τH ≤ 2*vH) :
    τG ≤ 2*vG := by omega

def binom2 (n : Nat) := n*(n-1)/2

def coreRows : List (Nat × Nat × Nat) :=
  ((List.range 10).flatMap fun u =>
    ((List.range 37).filterMap fun d =>
      let c := 1+2*(9-u)
      if c ≤ 10 && binom2 u ≤ d && d+3*c ≤ 38 then some (u,c,d)
      else none))

theorem candidates :
    coreRows =
      [(5,9,10),(5,9,11),(6,7,15),(6,7,16),(6,7,17),
       (7,5,21),(7,5,22),(7,5,23),(8,3,28),(8,3,29)] := by decide

def minOdd (u e : Nat) : Nat :=
  if u % 2 = 0 then if 2 ≤ e then u-2 else u
  else if e = 0 then 0 else 2

def leftoverRows := coreRows.filter fun (u,c,d) =>
  (d+c+1)/2 ≤ (19+d-minOdd u (d-binom2 u)/2)/3

theorem onlyOneVertexSumRow :
    leftoverRows = [(7,5,21)] := by decide

theorem finalRow (inside outside : Nat)
    (noXyOutside : outside = 0 → inside ≤ 12)
    (xyOutside : 0 < outside → inside ≤ 11 ∧ outside ≤ 1) :
    inside + outside < 13 := by
  by_cases h : outside = 0
  · have := noXyOutside h
    omega
  · have := xyOutside (by omega)
    omega

theorem noCentralEdgeBound (c d : Nat)
    (hc : 9 ≤ c ∧ c ≤ 10) (upper : d+3*c ≤ 38)
    (lower9 : c = 9 → 16 ≤ d) (lower10 : c = 10 → 12 ≤ d) : False := by
  by_cases h : c = 9
  · have := lower9 h
    omega
  · have := lower10 (by omega)
    omega

#print axioms resource
#print axioms allPackedEdgesCanBeRemoved
#print axioms candidates
#print axioms onlyOneVertexSumRow
#print axioms finalRow
#print axioms noCentralEdgeBound

end TwinTuzaAudit
