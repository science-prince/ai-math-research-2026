import Mathlib.Data.Nat.Choose.Basic

namespace AllFixedPrefix

theorem localBounds (b c r : Nat) (hr : 0 < r)
    (hmid : 2*c ≤ b+r+1 ∧ b+r ≤ 2*c+1) :
    b ≤ 2*c ∧ 2*(c-r) ≤ b ∧ (c = 0 → b=0 ∧ r=1) := by omega

theorem lateEarlier (b c r h : Nat) (_hr : 0 < r)
    (hmid : 2*c ≤ b+r+1 ∧ b+r ≤ 2*c+1) (hfit : b+h+2 ≤ c) :
    h+1 < r := by omega

theorem adjacentNotMix (w h j c : Nat) (hE : w+h+2 ≤ c)
    (hAdj : j ≤ h+1) : ¬ c ≤ w+j := by omega

theorem chooseStepLt (b a : Nat) (h : 2*(a+1) ≤ b) :
    b.choose a < b.choose (a+1) := by
  have ak : a ≤ b := by omega
  have ap : 0 < b.choose a := Nat.choose_pos ak
  have lt : a+1 < b-a := by omega
  have hh := Nat.mul_lt_mul_of_pos_left lt ap
  rw [← Nat.choose_succ_right_eq] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem chooseStrictUp (b a k : Nat) (ha : a < k) (hk : 2*k ≤ b) :
    b.choose a < b.choose k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hstep : b.choose k < b.choose (k+1) := chooseStepLt b k hk
    by_cases eq : a=k
    · simpa [eq] using hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

theorem chooseStepDown (b a : Nat) (h : b ≤ 2*a) :
    b.choose (a+1) ≤ b.choose a := by
  have hl : b-a ≤ a+1 := by omega
  have hh := Nat.mul_le_mul_left (b.choose a) hl
  rw [← Nat.choose_succ_right_eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (by omega)

theorem chooseWeakDown (b a k : Nat) (ha : a ≤ k) (hk : b ≤ 2*a) :
    b.choose k ≤ b.choose a := by
  induction k with
  | zero =>
    have h : a=0 := by omega
    simp [h]
  | succ k ih =>
    by_cases eq : a=k+1
    · simp [eq]
    · exact le_trans (chooseStepDown b k (by omega)) (ih (by omega))

/-- Contribution of one eligible bottom of rank h in the face with this top.
    Run score zero if a one-bit enlargement keeps the run. -/
def contrib (b c r a h : Nat) : Nat :=
  if h = r then
    if a+r ≤ c then b.choose a else 0
  else if h = 0 then
    if c ≤ b then b.choose (max a c) else 0
  else if a+h ≤ c then
    b.choose (c-h)
  else 0

def goodTerm (b c h : Nat) : Nat :=
  if h≤c then b.choose (c-h) else 0

theorem forcedTerm (b c r h : Nat) (hr : 0 < r) (hh : h≤r) :
    contrib b c r (c-r) h = goodTerm b c h := by
  by_cases hrh : h = r
  · subst h
    by_cases hrc : r≤c
    · have hc : c-r+r ≤ c := by omega
      simp [contrib, goodTerm, hrc]
    · have hc : ¬c-r+r≤c := by omega
      simp [contrib, goodTerm, hrc, hc]
  · by_cases hz : h=0
    · subst h
      have hmax : max (c-r) c = c := max_eq_right (by omega)
      by_cases hc : c≤b
      · simp [contrib, goodTerm, hrh, hc, hmax]
      · simp [contrib, goodTerm, hrh, hc, Nat.choose_eq_zero_of_lt (by omega : b<c)]
    · by_cases hc : h≤c
      · have he : c-r+h≤c := by omega
        simp [contrib, goodTerm, hrh, hz, hc, he]
      · have he : ¬c-r+h≤c := by omega
        simp [contrib, goodTerm, hrh, hz, hc, he]

theorem termUpper (b c r a h : Nat) (hr : 0 < r) (hh : h≤r)
    (hmid : 2*c ≤ b+r+1 ∧ b+r ≤ 2*c+1) :
    contrib b c r a h ≤ goodTerm b c h := by
  have hs := localBounds b c r hr hmid
  by_cases hrh : h=r
  · subst h
    by_cases ha : a+r≤c
    · have hc : r≤c := by omega
      simp only [contrib, if_pos ha, goodTerm, if_pos hc]
      by_cases heq : a=c-r
      · simp [heq]
      · exact Nat.le_of_lt (chooseStrictUp b a (c-r) (by omega) hs.2.1)
    · simp [contrib, ha]
  · by_cases hz : h=0
    · subst h
      by_cases ha : c≤b
      · simp only [contrib, if_neg hrh, if_true, if_pos ha, goodTerm,
          Nat.zero_le, Nat.sub_zero]
        exact chooseWeakDown b c (max a c) (le_max_right a c) hs.1
      · simp [contrib, hrh, ha]
    · by_cases ha : a+h≤c
      · have he : h≤c := by omega
        simp [contrib, goodTerm, hrh, hz, ha, he]
      · simp [contrib, hrh, hz, ha]

theorem strictWitness (b c r a : Nat) (hr : 0<r) (ha : a≤b)
    (hm : 2*c ≤ b+r+1 ∧ b+r ≤ 2*c+1) (hne : a≠c-r) :
    ∃ h : Nat, h≤r ∧ contrib b c r a h < goodTerm b c h := by
  have hs := localBounds b c r hr hm
  by_cases hc : r≤c
  · refine ⟨r, le_rfl, ?_⟩
    by_cases he : a+r≤c
    · simpa [contrib, goodTerm, he, hc] using chooseStrictUp b a (c-r) (by omega) hs.2.1
    · have hp : 0 < b.choose (c-r) := Nat.choose_pos (by omega)
      simpa [contrib, goodTerm, he, hc] using hp
  · have hpos : 0 < c := by
      by_contra! hn
      have h0 : c=0 := by omega
      have hbb := (hs.2.2 h0).1
      exact hne (by omega)
    have hnr : c≠r := by omega
    have h0 : c≠0 := by omega
    have hn : ¬ a+c≤c := by omega
    refine ⟨c, by omega, ?_⟩
    simp [contrib, goodTerm, hnr, h0, hn]

#print axioms localBounds
#print axioms lateEarlier
#print axioms adjacentNotMix
#print axioms chooseStrictUp
#print axioms chooseWeakDown
#print axioms forcedTerm
#print axioms termUpper
#print axioms strictWitness
end AllFixedPrefix
