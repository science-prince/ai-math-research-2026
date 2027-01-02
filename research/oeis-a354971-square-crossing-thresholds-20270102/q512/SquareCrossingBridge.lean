import Init.Omega

namespace A354971SquareAudit
def Covered (a : Nat → Nat) (lo hi t : Nat) : Prop :=
  ∀ m, lo < m → m ≤ hi → ∃ i, 1 ≤ i ∧ i ≤ t ∧ a i = m
def First (a : Nat → Nat) (h t : Nat) : Prop :=
  1 ≤ t ∧ h ≤ a t ∧ ∀ i, 1 ≤ i → i < t → a i < h

/-- The bound is exact assuming a complete prefix and its last missing witness. -/
theorem sharp_threshold (a : Nat → Nat) (lo hi last peak witness h t : Nat)
    (complete : Covered a lo hi last)
    (hwlo : lo < witness) (hwhi : witness ≤ hi)
    (hwFirst : ∀ i, 1 ≤ i → a i = witness → last ≤ i)
    (oldPeak : ∀ i, 1 ≤ i → i < last → a i ≤ peak)
    (peakSeen : ∃ i, 1 ≤ i ∧ i < last ∧ a i = peak)
    (cross : First a h t) :
    Covered a lo hi t ↔ peak < h := by
  constructor
  · intro got
    obtain ⟨j,hj,jt,hval⟩ := got witness hwlo hwhi
    have L := hwFirst j hj hval
    obtain ⟨i,hi,il,he⟩ := peakSeen
    have small := cross.2.2 i hi (by omega)
    omega
  · intro high m low up
    have lt : last ≤ t := by
      by_cases inTime : last ≤ t
      · exact inTime
      · have early : t < last := by omega
        have upper := oldPeak t cross.1 early
        have lower := cross.2.1
        omega
    obtain ⟨i,hi,il,he⟩ := complete m low up
    exact ⟨i,hi,Nat.le_trans il lt,he⟩

theorem official_threshold_bound (q p : Nat) (hq : 4 ≤ q)
    (checked : p+1 ≤ q*q+4*q) : p < (2*q)^2 := by
  have le4 : 4*q ≤ q*q := Nat.mul_le_mul_right q hq
  have eq : (2*q)^2 = 4*(q*q) := by
    rw [Nat.mul_pow, (by decide : (2 : Nat)^2 = 4), Nat.pow_two]
  rw [eq]
  omega

#print axioms sharp_threshold
#print axioms official_threshold_bound
end A354971SquareAudit
