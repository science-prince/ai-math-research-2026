import Init

namespace AugmentedRepairAudit

def score (b m : Int) : Int := m * (m - 1 + 2*b)

theorem gapNN (b m : Int) (hb : b=0 ∨ b=1) : 0 ≤ score b m := by
  rcases hb with h|h
  · subst b
    have hs : score 0 m = m * (m-1) := by simp [score]
    rw [hs]
    by_cases h : m ≤ 0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  · subst b
    have hs : score 1 m = m * (m+1) := by
      unfold score
      congr 1
      omega
    rw [hs]
    by_cases h : m ≥ 0
    · exact Int.mul_nonneg h (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem repairedBinary (b m : Int) (hb : b=0 ∨ b=1) (hg : score b m = 0) :
    b+m=0 ∨ b+m=1 := by
  rcases Int.mul_eq_zero.mp (show m*(m-1+2*b)=0 from hg) with z|z <;> omega

theorem forcing (mDiag : Int) (L : List (Int × Int))
    (binary : ∀ x ∈ L, x.1 = 0 ∨ x.1 = 1)
    (balance : mDiag*mDiag + (L.map (fun x => score x.1 x.2)).sum = 0) :
    mDiag = 0 ∧ ∀ x ∈ L, x.1+x.2=0 ∨ x.1+x.2=1 := by
  have all (J : List (Int × Int))
      (nn : ∀ x ∈ J, x.1=0 ∨ x.1=1) :
      0 ≤ (J.map (fun x => score x.1 x.2)).sum := by
    induction J with
    | nil => simp
    | cons z tail ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Int.add_nonneg (gapNN z.1 z.2 (nn z (by simp)))
        (ih (fun x hx => nn x (List.mem_cons_of_mem z hx)))
  have hm : 0 ≤ mDiag*mDiag := by
    by_cases h : 0 ≤ mDiag
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hL := all L binary
  have diagzero : mDiag*mDiag=0 := by omega
  have hd : mDiag=0 := (Int.mul_eq_zero.mp diagzero).elim id id
  have sums : (L.map (fun x => score x.1 x.2)).sum=0 := by omega
  refine ⟨hd, ?_⟩
  have step (J : List (Int × Int)) (nn : ∀ x ∈ J, x.1=0 ∨ x.1=1)
      (h : (J.map (fun x => score x.1 x.2)).sum=0) :
      ∀ x ∈ J, x.1+x.2=0 ∨ x.1+x.2=1 := by
    induction J with
    | nil => intro x hx; simp at hx
    | cons z tail ih =>
      intro x hx
      have hz := nn z (by simp)
      have hr : ∀ y ∈ tail, y.1=0 ∨ y.1=1 :=
        fun y hy => nn y (List.mem_cons_of_mem z hy)
      have ht := all tail hr
      have hzz := gapNN z.1 z.2 hz
      simp only [List.map_cons, List.sum_cons] at h
      rcases List.mem_cons.mp hx with r|r
      · subst x
        exact repairedBinary _ _ hz (by omega)
      · exact ih hr (by omega) x r
  exact step L binary sums

theorem atMostOneSix (d Delta a b : Nat)
    (hd0 : 2 ≤ d) (hd1 : d ≤ 6)
    (ha : 16 ≤ a + 2*d) (hb : 16 ≤ b + 2*d)
    (hMass : a+b+d-2 ≤ Delta) (hBudget : Delta ≤ 10) : False := by omega

theorem atMostOneSeven (Delta a b : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hMass : a+b+5 ≤ Delta) (hBudget : Delta ≤ 8) :
    False := by omega

theorem sevenSaturation (u s : Nat) (gu : u ≤ s) (atLeast : 14 ≤ u)
    (atMost : s ≤ 2*7) : u=14 ∧ s=14 := by omega

#print axioms gapNN
#print axioms repairedBinary
#print axioms forcing
#print axioms atMostOneSix
#print axioms atMostOneSeven
#print axioms sevenSaturation
end AugmentedRepairAudit
