import Lean
namespace R74AlmostMagic

theorem affinePairCoverage (x d e : Int) :
    2*x = x+x ∧
    2*x+e = x+(x+e) ∧
    2*x+2*e = (x+e)+(x+e) ∧
    2*x+d = (x+d)+x ∧
    2*x+d+e = (x+d)+(x+e) ∧
    2*x+d+2*e = (x+d+e)+(x+e) ∧
    2*x+2*d = (x+d)+(x+d) ∧
    2*x+2*d+e = (x+d+e)+(x+d) ∧
    2*x+2*d+2*e = (x+d+e)+(x+d+e) := by omega

theorem magicEightLines (c d e : Int) :
    (c+d)+(c-d-e)+(c+e)=3*c ∧
    (c-d+e)+c+(c+d-e)=3*c ∧
    (c-e)+(c+d+e)+(c-d)=3*c ∧
    (c+d)+(c-d+e)+(c-e)=3*c ∧
    (c-d-e)+c+(c+d+e)=3*c ∧
    (c+e)+(c+d-e)+(c-d)=3*c ∧
    (c+d)+c+(c-d)=3*c ∧
    (c+e)+c+(c-e)=3*c := by omega

theorem positiveOfTwo (a b : Int) (hs : 0 ≤ a+b) (hn : a ≠ b) :
    0 < 2*a ∨ 0 < 2*b := by omega

#print axioms affinePairCoverage
#print axioms magicEightLines
#print axioms positiveOfTwo
end R74AlmostMagic