import Std
namespace MinimalBipartiteLink
def missingPrivate (r si sj k b : Int) : Int :=
  r+2+k-(4-si-sj)-(4-2*(si+sj))+b
def promotion (r si sj b : Int) : Int :=
  (2-si)*(r-1+sj)+(2-sj)*(r-1+si)-(4-2*(si+sj)-2*b)
theorem exactScore (r si sj k b : Int) :
    promotion r si sj b-2*missingPrivate r si sj k b =
      (2-(si+sj))*r+4-(si+sj)-2*si*sj-2*k := by
  unfold promotion missingPrivate
  grind
theorem bounds (r si sj k b : Int) (hi : si=0 ∨ si=1) (hj : sj=0 ∨ sj=1)
    (hk : 5 ≤ k) :
    (si+sj=0 → promotion r si sj b-2*missingPrivate r si sj k b ≤ 2*r-6) ∧
    (si+sj=1 → promotion r si sj b-2*missingPrivate r si sj k b ≤ r-7) ∧
    (si+sj=2 → promotion r si sj b-2*missingPrivate r si sj k b ≤ -10) := by
  rw [exactScore]
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> subst si <;> subst sj <;> omega
theorem sharpenMinimum (cycleSize : Int) (h : 5 ≤ cycleSize) :
    4-2*cycleSize ≤ -6 ∧ 3-2*cycleSize ≤ -7 ∧ -2*cycleSize ≤ -10 := by omega
#print axioms exactScore
#print axioms bounds
#print axioms sharpenMinimum
end MinimalBipartiteLink
namespace NearPentagon
theorem deficits (r c s z : Nat) (ho : c+s+z=2*r-1) (hd : 5*(r-2)≤2*c+s)
    (hr : 6≤r) : r+s+2*z≤8 := by omega
theorem adjacentContacts (c2 c3 c4 : Nat)
    (hs : c2+c3+c4≤9) (hd₀ : 4≤c4+1) (hd₁ : 4≤c2+1) (hd₂ : 4≤c3) :
    False := by omega
theorem distantContacts (c0 c2 c3 c4 : Nat)
    (hs : c0+c2+c3+c4≤9) (hd₀ : 4≤c4+1) (hd₂ : 4≤c3+1) (hd₁ : 4≤c0+c2) :
    False := by omega
#print axioms deficits
#print axioms adjacentContacts
#print axioms distantContacts
end NearPentagon
