import Init

namespace SpineParity

theorem lift_delta (base available erased added lost : Int)
    (he : added = erased)
    (hl : available = base + added - lost) :
    available - base = erased - lost := by omega

theorem weight_forces_gain (erased lost : Int) (strict : lost - erased < 0) :
    0 < erased - lost := by omega

theorem safe_gap_budget (number safe holes : Nat)
    (budget : holes ≤ number - safe) (hs : 0 < safe) (le : safe ≤ number) :
    holes < number := by omega

theorem odd_ties_force_positive (total ties better : Nat)
    (partition : total = ties + better)
    (whole_even : total % 2 = 0) (ties_odd : ties % 2 = 1) :
    0 < better := by omega

theorem one_pos_many_neg (number : Int) (h : 3 ≤ number) :
    (1 : Int) - (number - 1) < 0 := by omega

theorem negative_perturbation (w k q : Int) (hw : w ≤ -1)
    (hk : k < q) (hq : 0 ≤ q) :
    q * w + k < 0 := by
  have hw' : q * w ≤ q * (-1) := Int.mul_le_mul_of_nonneg_left hw hq
  omega

/-- Abstract final implication after the two-site simple-cycle exchange lemma. -/
theorem twin_owner_fixed {State Hub : Type} {Good : State → Prop}
    {left right : State → Hub}
    (same : ∀ x, Good x → left x = right x)
    (exchange : ∀ x y, Good x → Good y → left x ≠ left y →
      ∃ z, Good z ∧ left z = left x ∧ right z = right y)
    {x y : State} (hx : Good x) (hy : Good y) : left x = left y := by
  by_cases eq : left x = left y
  · exact eq
  · obtain ⟨z,hz,hl,hr⟩ := exchange x y hx hy eq
    exact False.elim (eq (hl.symm.trans ((same z hz).trans (hr.trans (same y hy).symm))))

end SpineParity
#print axioms SpineParity.lift_delta
#print axioms SpineParity.weight_forces_gain
#print axioms SpineParity.safe_gap_budget
#print axioms SpineParity.odd_ties_force_positive
#print axioms SpineParity.one_pos_many_neg
#print axioms SpineParity.negative_perturbation
#print axioms SpineParity.twin_owner_fixed
