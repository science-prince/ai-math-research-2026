import Mathlib.Data.Nat.Choose.Basic
import Std

namespace DeeperBoardCharge

-- Rank-five audit only: support table counted by multiplying the block polynomials.
def board : List (Nat × Nat × Nat) :=
 [(1,1,25), (1,2,150), (2,2,250), (1,3,400), (2,3,2000),
  (3,3,1250), (1,4,625), (2,4,7500), (3,4,12500), (4,4,3125)]

def weight (s b c d : Nat) : Rat :=
 ((b.choose (5-d)) : Rat) / ((s-c).choose (5-c) : Rat)

def upper (s b h : Nat) : Rat :=
 (board.filterMap (fun (c,d,n) => if h ≤ d-c then some ((n : Rat) * weight s b c d) else none)).sum

def ell0 (s b : Nat) : Rat :=
 weight s b 4 4 + 2/5 * weight s b 3 3 + 2/25 * weight s b 2 2 + 1/125 * weight s b 1 1

def ell1 (s b : Nat) : Rat :=
 weight s b 3 4 + 1/5 * weight s b 2 3 + 1/50 * weight s b 1 2

def CF (s b : Nat) : Rat := (28/5) * ell1 s b
def CJ (s b : Nat) : Rat := (18/5) * ((s-4 : Nat) : Rat) * ell1 s b

-- If a violating board has full missing count ≥ m, then its J loss
-- cannot exceed either Jmax or gross weight minus m.
def excess (mass jmax f j residue m : Rat) : Prop :=
 (1-f)*m > residue + max 0 (j-1) * max 0 (min jmax (mass-m))

instance (mass jmax f j residue m : Rat) :
    Decidable (excess mass jmax f j residue m) := by unfold excess; infer_instance

def diag0 (s b : Nat) : Prop :=
 upper s b 1 < (1 - 5*ell0 s b)*256

instance (s b : Nat) : Decidable (diag0 s b) := by unfold diag0; infer_instance

def diag1 (s b : Nat) : Prop :=
 excess (upper s b 0) (12500 / ((s-4 : Nat) : Rat)) (5*ell0 s b + CF s b) (CJ s b) (upper s b 2) 256

instance (s b : Nat) : Decidable (diag1 s b) := inferInstanceAs (Decidable (excess ..))

def mask0 (s b : Nat) : Prop := upper s b 1 < 81
instance (s b : Nat) : Decidable (mask0 s b) := by unfold mask0; infer_instance

def mask1 (s b : Nat) : Prop :=
 excess (upper s b 1) (12500 / ((s-4 : Nat) : Rat)) (CF s b) (CJ s b) (upper s b 2) 81

instance (s b : Nat) : Decidable (mask1 s b) := inferInstanceAs (Decidable (excess ..))

def finale (s b : Nat) : Prop :=
 upper s b 2 < (1-max (CF s b) (CJ s b)) * (625 / ((s-4 : Nat) : Rat))

instance (s b : Nat) : Decidable (finale s b) := by unfold finale; infer_instance

def finaleMask (s b : Nat) : Prop :=
 upper s b 2 <
 (1 - max ((16/5)*ell1 s b)
       (max ((6/5)*((s-4 : Nat) : Rat)*ell1 s b) ((3/8)*((s-4 : Nat) : Rat)*ell1 s b))) * (625/((s-4 : Nat) : Rat))

instance (s b : Nat) : Decidable (finaleMask s b) := by unfold finaleMask; infer_instance

theorem n206and207 : (diag0 40 2 ∧ finale 40 2) ∧ (diag0 40 3 ∧ finale 40 3) := by decide +kernel
theorem n208 : diag0 40 4 ∧ mask0 40 4 ∧ finaleMask 40 4 := by decide +kernel
theorem n209 : diag1 40 5 ∧ mask1 40 5 ∧ finaleMask 40 5 := by decide +kernel
theorem n209_strict_branch : ¬ diag0 40 5 ∧ ¬ mask0 40 5 := by decide +kernel

-- Third degree of the positive exponential Taylor series as an exact rational
-- obstruction to the old analytic sufficient gate at b = 4 and 5.
def expLower (x : Rat) : Rat := 1+x+x^2/2+x^3/6

theorem outside_old_exp : 1 < 5*(expLower (4/36)-1)*expLower (25/36) ∧
  1 < 5*(expLower (5/36)-1)*expLower (25/36) := by decide +kernel

theorem rank5Coefficients :
 (10*4*4^3 : Rat)*2/(4^3*5^2) = 16/5 ∧
 (6*3*5*4^2 : Rat)/(3*4^2*5^2) = 6/5 ∧
 (30*6*4^2 : Rat)/(3*4^2*5^2) = 12/5 ∧
 (6*10*4^2 : Rat)*2/(4*4^2*5^2) + (12*6*5*4 : Rat)/(4*3*4*5^2) = 12/5 := by decide +kernel

#print axioms n206and207
#print axioms n208
#print axioms n209
#print axioms n209_strict_branch
#print axioms outside_old_exp
#print axioms rank5Coefficients
/-- Once every split of a genuine short trace forces loss at least p,
    a strict rational charging budget rules out excess short weight. -/
theorem charge_forces (l w a r p : Rat)
    (hwl : l < w) (hwr : w ≤ a*l+r) (ha : a ≤ 1) (hp : p ≤ l)
    (hbudget : r < (1-a)*p) : False := by
  have hh := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ l-p by grind)
  have hi : (1-a)*(l-p) = l-a*l-((1-a)*p) := by grind
  rw [hi] at hh
  grind

/-- The exact gross-weight cap used to test whether the full-hole count can reach m. -/
theorem elimination_from_cap (f j gross jmax u m fm jm : Rat)
    (hfm : m ≤ fm) (hjm : 0 ≤ jm) (hjmmax : jm ≤ jmax)
    (hcost : fm + jm ≤ gross)
    (hcharge : fm + jm ≤ f * fm + j * jm + u)
    (hf : 0 ≤ 1-f) (hguard : excess gross jmax f j u m) : False := by
  unfold excess at hguard
  have hcap0 : jm ≤ gross-m := by grind
  have hcap : jm ≤ max 0 (min jmax (gross-m)) := by
    grind
  have hnon := Rat.mul_nonneg hf (show 0 ≤ fm-m by grind)
  have hsub : (1-f)*(fm-m) = (1-f)*fm-(1-f)*m := by grind
  rw [hsub] at hnon
  by_cases hj : j ≤ 1
  · have hterm := Rat.mul_nonneg (show 0 ≤ 1-j by grind) hjm
    have he : (1-j)*jm = jm-j*jm := by grind
    rw [he] at hterm
    have hmj : max 0 (j-1) = 0 := by rw [Rat.max_def]; split <;> grind
    rw [hmj] at hguard
    grind
  · have hterm := Rat.mul_nonneg (show 0 ≤ j-1 by grind)
        (show 0 ≤ max 0 (min jmax (gross-m)) - jm by grind)
    have he : (j-1)*(max 0 (min jmax (gross-m)) - jm) =
        (j-1)*max 0 (min jmax (gross-m)) - (j*jm-jm) := by grind
    rw [he] at hterm
    have hmj : max 0 (j-1) = j-1 := by rw [Rat.max_def]; split <;> grind
    rw [hmj] at hguard
    grind

#print axioms charge_forces
#print axioms elimination_from_cap

end DeeperBoardCharge
