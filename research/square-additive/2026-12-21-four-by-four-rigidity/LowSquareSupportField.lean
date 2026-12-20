import Mathlib.Data.ZMod.Basic
namespace LowSquareSupportField
variable {K : Type*} [CommRing K] [NoZeroDivisors K]

theorem inert_diagonal (inv : ∀ x : K, x≠0 → ∃ v, x*v=1)
    (inert : ∀ z : K, z*z ≠ 2)
    {u w : K} (hw : w*w = 2*(u*u)) : u=0 ∧ w=0 := by
  have hu : u=0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := inv u hn
    apply inert (w*v)
    calc
      (w*v)*(w*v) = w*w*(v*v) := by ac_rfl
      _ = 2*(u*u)*(v*v) := by rw [hw]
      _ = 2*((u*v)*(u*v)) := by ac_rfl
      _ = 2 := by rw [hv, one_mul, mul_one]
  refine ⟨hu, ?_⟩
  have hsq : w*w=0 := by simpa [hu] using hw
  rcases mul_eq_zero.mp hsq with h|h <;> exact h

theorem aligned_inert (inv : ∀ x : K, x≠0 → ∃ v, x*v=1)
    (inert : ∀ z : K, z*z ≠ 2)
    {u v w : K} (hdiag : u*u + v*v = w*w) (hdiff : v*v=u*u) :
    u=0 ∧ v=0 ∧ w=0 := by
  have hw : w*w = 2*(u*u) := by rw [← hdiag, hdiff, two_mul]
  obtain ⟨hu,hw0⟩ := inert_diagonal inv inert hw
  have hv2 : v*v=0 := by simpa [hu] using hdiff
  rcases mul_eq_zero.mp hv2 with hv|hv <;> exact ⟨hu,hv,hw0⟩

#print axioms aligned_inert
end LowSquareSupportField