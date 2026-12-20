import Std
set_option autoImplicit false
namespace ErdosMatchingCentered

theorem center_pair_gap (w t x : Rat) :
    (w*w-x*x)*(t*t) - (t*t-x*x)*(w*w) =
      (w-t)*(w+t)*(x*x) := by
  grind

theorem shifted_pair_gap (w t d x : Rat) :
    (w*w)*((t+d)*(t+d)-x*x) - (t*t)*((w+d)*(w+d)-x*x) =
      (w-t)*(2*w*t*d + (w+t)*(d*d-x*x)) := by
  grind

theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have he : (-x)*(-x) = x*x := by grind
    simpa only [he] using Rat.mul_nonneg hn hn

theorem centered_pair_lower (w t x : Rat) (hw : 0 ≤ w) (ht : 0 ≤ t) (hwt : t ≤ w) :
    (t*t-x*x)*(w*w) ≤ (w*w-x*x)*(t*t) := by
  have h₁ : 0 ≤ w-t := by grind
  have h₂ : 0 ≤ w+t := by grind
  have h₃ := square_nonneg x
  have h₄ : 0 ≤ (w-t)*(w+t)*(x*x) :=
    Rat.mul_nonneg (Rat.mul_nonneg h₁ h₂) h₃
  have h₅ := center_pair_gap w t x
  grind

theorem shifted_pair_upper (w t d x a : Rat)
    (ht : 0 ≤ t) (hwt : t ≤ w) (hsq : x*x ≤ a*a)
    (hd : t*d = a*a) :
    (t*t)*((w+d)*(w+d)-x*x) ≤ (w*w)*((t+d)*(t+d)-x*x) := by
  have hp : 0 ≤ w-t := by grind
  have hq : 0 ≤ w+t := by grind
  have hdd := square_nonneg d
  have haa := square_nonneg a
  have hda : 0 ≤ a*a+d*d-x*x := by grind
  have hg : 0 ≤ (w-t)*(a*a)+(w+t)*(a*a+d*d-x*x) := by
    have h₁ := Rat.mul_nonneg hp haa
    have h₂ := Rat.mul_nonneg hq hda
    grind
  have hi : 2*w*t*d + (w+t)*(d*d-x*x) =
      (w-t)*(a*a)+(w+t)*(a*a+d*d-x*x) := by
    grind
  have hj := Rat.mul_nonneg hp hg
  have hk := shifted_pair_gap w t d x
  rw [← hi, ← hk] at hj
  grind


/-- Rank advance: x is the falling-factor argument y-j. -/
theorem rank_shift_nonnegative (x l s : Rat) (h : l*(s+1) ≤ x) :
    x*(x+s-l) ≤ (x+s+1)*(x-l) := by
  have e : (x+s+1)*(x-l)-x*(x+s-l) = x-l*(s+1) := by grind
  have h' : 0 ≤ x-l*(s+1) := by grind
  grind

theorem rank_three_anchor (s : Rat) (hs : 40 ≤ s) :
    77*(14*s+10) ≤ 57*(19*s+10) := by grind

theorem rank_three_rational :
    (7/3 : Rat) < (77/57)*(77/57)*(77/57) := by grind

theorem rank_all_rational :
    7 * 140^40 < 3 * 143^40 := by decide +kernel

theorem rank_all_partial_binomial :
    (7/3 : Rat) < 7848077159/3361400000 := by grind

theorem graph_upper_cross (s : Rat) (hs : 40 ≤ s) :
    71*(14*s-5) ≤ 111*(9*s-5) := by grind

theorem graph_gate_cross (s : Rat) (hs : 40 ≤ s) :
    101*(2*s+2) ≤ 41*(5*s+2) := by grind

/-- Abstract elimination of the inherited/baseline bounds. The arithmetic
hypotheses are discharged by the real/rational argument in the writeup. -/
theorem recursive_memory_irrelevant (S : Nat) (B T : Nat → Nat)
    (hbase : T 2 ≤ B 2)
    (hhost : ∀ l : Nat, 2 ≤ l → l*S ≤ B l)
    (hgap : ∀ l : Nat, 2 ≤ l → B l+S ≤ B (l+1))
    (hstep : ∀ l : Nat, 2 ≤ l → T (l+1) = max (max (T l) (l*S)) (B l)+S) :
    ∀ l : Nat, 2 ≤ l → T (l+1) = B l+S := by
  have memoryBound (k : Nat) : T (k+2) ≤ B (k+2) := by
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have h := hhost (k+2) (by omega)
      have hh := hgap (k+2) (by omega)
      have hm : max (max (T (k+2)) ((k+2)*S)) (B (k+2)) = B (k+2) :=
        Nat.max_eq_right (Nat.max_le.mpr ⟨ih,h⟩)
      have ht := hstep (k+2) (by omega)
      rw [hm] at ht
      calc
        T (k+1+2) = T (k+2+1) := congrArg T (by omega)
        _ = B (k+2)+S := ht
        _ ≤ B (k+2+1) := hh
        _ = B (k+1+2) := congrArg B (by omega)
  intro l hl
  have h' := memoryBound (l-2)
  have e : l-2+2 = l := by omega
  rw [e] at h'
  have hm : max (max (T l) (l*S)) (B l) = B l :=
    Nat.max_eq_right (Nat.max_le.mpr ⟨h',hhost l hl⟩)
  rw [hstep l hl, hm]

theorem graph_upper_rational : (111/71 : Rat)*(111/71) < 101/41 := by grind

theorem graph_lower_polynomial (s : Rat) (hs : 40 ≤ s) :
    5*(3*s+4)*(3*s+4) < 2*(5*s+4)*(5*s+4) := by
  have h₀ := Rat.mul_nonneg (show 0 ≤ (5 : Rat) by grind) (square_nonneg (s-40))
  have h₁ : 0 ≤ 360*(s-40) := by grind
  have h₂ : 2*(5*s+4)*(5*s+4)-5*(3*s+4)*(3*s+4) =
      5*(s-40)*(s-40)+360*(s-40)+6352 := by grind
  grind

#print axioms centered_pair_lower
#print axioms shifted_pair_upper
#print axioms graph_lower_polynomial
#print axioms rank_shift_nonnegative
#print axioms rank_all_rational
#print axioms recursive_memory_irrelevant
end ErdosMatchingCentered

namespace ErdosMatchingCentered
set_option maxRecDepth 2000
set_option maxHeartbeats 0

def slopeNumerator (s : Nat) : Nat := (1443 + ((1560+s-1)/s))*s-30

def SlopeCert (s : Nat) : Bool :=
  let m := slopeNumerator s
  decide (1000*(s+1) ≤ m ∧ (s+1)*m^s < (2*s+1)*(m-1000)^s)

theorem all_slope_certificates : (List.range' 40 260).all SlopeCert = true := by decide +kernel
#print axioms all_slope_certificates
end ErdosMatchingCentered
