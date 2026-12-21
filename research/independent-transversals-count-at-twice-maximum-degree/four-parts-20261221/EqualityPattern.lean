import FourParts

namespace FourParts
theorem strictPattern (a b c d e f : Bool) :
    let g : Pattern := ⟨a,b,c,d,e,f⟩
    let slack := 4 * ((total g - 1 : Nat) : Int) - 4 * opposite g
      - 2 * ((wed g).length : Int) + extra g
    (wed g = [] → slack = 0) ∧ (wed g ≠ [] → 2 ≤ slack) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
end FourParts
#print axioms FourParts.strictPattern
