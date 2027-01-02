import ExactDyadicWrap
import WideRightCore

/-! Exact wide right strip for the official A335898 sequence, shifted by
three in the dyadic level. -/
namespace A335898Dyadic
open OMA.S_oeis_a335898
open A335898WideRight

def PreviousRight : Nat → Nat
  | 0 => 28
  | j+1 => Right j

private theorem twoV (j : Nat) : V (j+1)=2*V j := by
  unfold V
  rw [show j+1+3=j+3+1 by omega,pow_succ,Nat.mul_comm]

private theorem posV (j : Nat) : 2 ≤ V j := by
  change (2 : Nat)^1 ≤ 2^(j+3)
  exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (by omega : 1 ≤ j+3)

private theorem right_eq (j : Nat) : Right j=V j*(PreviousRight j+1) := by
  cases j with
  | zero => decide
  | succ j => simp only [Right,PreviousRight,twoV]

private theorem strict_margin (j : Nat) : 2*Left j+3 ≤ Right j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have v := posV j
    have z := Nat.mul_le_mul_left (2*V j) (show 2*(Left j+1)+2 ≤ Right j+1 by omega)
    have e : (2*V j)*(2*(Left j+1)+2)=2*((2*V j)*(Left j+1))+4*V j := by ring
    rw [e] at z
    simp only [Left,Right]
    split <;> omega

private theorem ends (j : Nat) : a (Right j-1)=V j ∧ a (Right j)=V j := by
  have z := strict_margin j
  exact ⟨(principal_plateau j).1 _ (by omega) (by omega),
    (principal_plateau j).1 _ (by omega) le_rfl⟩

set_option maxRecDepth 3500 in
set_option maxHeartbeats 3000000 in
/-- Exact forcing-word expression across the whole wide strip. -/
theorem exact_wide_right (j : Nat) :
    ∀ u, u ≤ PreviousRight j+1 →
      a (Right j+u) = V j + (cool (forcing a (V j/2) (PreviousRight j) (V j)) (u-1)).toNat+
        (cool (forcing a (V j/2) (PreviousRight j) (V j)) u).toNat := by
  induction j with
  | zero =>
    have hOld : ∀ i, 13 < i → i ≤ 28 → a i=4 := by
      intro i x y
      interval_cases i <;> decide +kernel
    have hStrip : ∀ t, 1 ≤ t → t ≤ 6+1 → a (28+t)=4 ∨ a (28+t)=4+1 := by
      intro t x y
      interval_cases t <;> decide +kernel
    exact right_wide_step a rec2 (v:=V 0) (w:=4) (D:=13) (P:=6) (Q:=28) (R:=Right 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) hOld hStrip
      (ends 0).1 (ends 0).2
  | succ j ih =>
    have half : V (j+1)/2=V j := by rw [twoV]; omega
    have hMargin := strict_margin j
    have hStrip (t : Nat) (ht : 1 ≤ t) (hu : t ≤ PreviousRight j+1) :
        a (Right j+t)=V j ∨ a (Right j+t)=V j+1 := by
      have e := ih t hu
      have sep := cool_disjoint (forcing a (V j/2) (PreviousRight j) (V j)) (t-1)
      rw [show t-1+1=t by omega] at sep
      omega
    rw [half]
    exact right_wide_step a rec2 (v:=V (j+1)) (w:=V j) (D:=Left j)
      (P:=PreviousRight j) (Q:=Right j) (R:=Right (j+1)) (posV _) (twoV j)
      (right_eq j) (right_eq (j+1)) (by omega) (principal_plateau j).1
      hStrip (ends (j+1)).1 (ends (j+1)).2

theorem exact_wide_right_binary (j u : Nat) (h : u ≤ PreviousRight j+1) :
    a (Right j+u)=V j ∨ a (Right j+u)=V j+1 := by
  by_cases hu : u=0
  · subst u
    exact Or.inl (by simpa using (ends j).2)
  · have e := exact_wide_right j u h
    have sep := cool_disjoint (forcing a (V j/2) (PreviousRight j) (V j)) (u-1)
    rw [show u-1+1=u by omega] at sep
    omega

#print axioms exact_wide_right
#print axioms exact_wide_right_binary

end A335898Dyadic
