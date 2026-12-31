import Init.Omega
namespace StanleyWedgeAudit

/-- A block with j proper core sites has mass at least 2j. Its marked factor
    contributes exactly one variable different from z in each summand. -/
theorem offSingletonIndex (h j l : Nat)
    (hh : 2*j ≤ h) (hl : l < j) : j+1 ≤ h-l := by omega

/-- A cancellation in unmarked disjoint-edge ratios cannot persist in the
    two numerator positions of the z^2 ratio. -/
theorem shiftedNumerators (a b c : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : c = a+b) :
    a < a+b-1 ∧ b < a+b-1 ∧ a+b-1 < c ∧ c < a+c-1 := by omega

/-- Apart from the cross-endpoint possibilities, the proper weight lower
    bound excludes every numerator-denominator cancellation at z^2. -/
theorem properShiftNonEdgeCancel (a b c : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a ≠ a+b-1 ∧ b ≠ a+b-1 ∧ a ≠ a+c-1 ∧ c ≠ a+c-1 := by omega

theorem noDoubleCrossCancel (a b c : Nat) (ha : 2 ≤ a) :
    ¬ (a+b-1 = c ∧ a+c-1 = b) := by omega

theorem tripleNumeratorStrict (a b c : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    a < a+b+c-2 ∧ b < a+b+c-2 ∧ c < a+b+c-2 := by omega

#print axioms offSingletonIndex
#print axioms shiftedNumerators
#print axioms properShiftNonEdgeCancel
#print axioms noDoubleCrossCancel
#print axioms tripleNumeratorStrict
end StanleyWedgeAudit
