import Lean

/-!
Integer arithmetic for the order-shell abundance exclusions of MSE 3779447.
This module verifies finite weighted budget composition and cutoff arithmetic.
It does not formalize cyclotomic order extraction or the full divisor-sum conjecture.
-/
namespace OddSigmaShellV1

def budget (ell H : Int) : Nat → Int
  | 0 => 0
  | n+1 => ell * budget ell H n + ((n : Int)+1)*H+1

def tailNum (ell H : Int) (n : Nat) : Int :=
  (n : Int)*H*(ell-1)+ell*H+(ell-1)

theorem budget_identity (ell H : Int) (n : Nat) :
    (ell-1)*(ell-1)*budget ell H n + tailNum ell H n =
      (ell*H+(ell-1))*ell^n := by
  induction n with
  | zero => simp [budget, tailNum]
  | succ n ih =>
    have hn : ((n+1 : Nat) : Int) = (n : Int)+1 := by omega
    calc
      (ell-1)*(ell-1)*budget ell H (n+1) + tailNum ell H (n+1) =
          ell * ((ell-1)*(ell-1)*budget ell H n+tailNum ell H n) := by
        simp only [budget, tailNum, hn]
        grind
      _ = (ell*H+(ell-1))*ell^(n+1) := by rw [ih, Int.pow_succ]; grind

theorem global_budget (ell H : Int) (n : Nat) (hell : 2 ≤ ell)
    (hH0 : 0 ≤ H) (hH : 2*H ≤ ell-1) :
    2*(ell-1)*budget ell H n ≤ (ell+2)*ell^n := by
  have hL : 0 ≤ ell-1 := by omega
  have hLp : 0 < ell-1 := by omega
  have hTail : 0 ≤ tailNum ell H n := by
    unfold tailNum
    exact Int.add_nonneg (Int.add_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (by omega) hH0) hL)
      (Int.mul_nonneg (by omega) hH0)) hL
  have hId := budget_identity ell H n
  have hb : (ell-1)*(ell-1)*budget ell H n ≤ (ell*H+(ell-1))*ell^n := by omega
  have hP : 0 ≤ ell^n := Int.pow_nonneg (by omega)
  have hc : 2*(ell*H+(ell-1)) ≤ (ell-1)*(ell+2) := calc
    2*(ell*H+(ell-1)) = ell*(2*H)+2*(ell-1) := by grind
    _ ≤ ell*(ell-1)+2*(ell-1) :=
      Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left hH (by omega)) _
    _ = (ell-1)*(ell+2) := by grind
  have hu : (ell-1)*(2*(ell-1)*budget ell H n) ≤ (ell-1)*((ell+2)*ell^n) := calc
    (ell-1)*(2*(ell-1)*budget ell H n) = 2*((ell-1)*(ell-1)*budget ell H n) := by grind
    _ ≤ 2*((ell*H+(ell-1))*ell^n) := Int.mul_le_mul_of_nonneg_left hb (by decide)
    _ = (2*(ell*H+(ell-1)))*ell^n := by grind
    _ ≤ ((ell-1)*(ell+2))*ell^n := Int.mul_le_mul_of_nonneg_right hc hP
    _ = (ell-1)*((ell+2)*ell^n) := by grind
  by_cases hh : 2*(ell-1)*budget ell H n ≤ (ell+2)*ell^n
  · exact hh
  · have hv := Int.mul_lt_mul_of_pos_left (show (ell+2)*ell^n < 2*(ell-1)*budget ell H n by omega) hLp
    omega

def agg (D : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => agg D n * D (n+1)

theorem agg_nonneg (D : Nat → Int) (hD : ∀ n : Nat, 0 ≤ D (n+1)) (n : Nat) :
    0 ≤ agg D n := by
  induction n with
  | zero => simp [agg]
  | succ n ih => exact Int.mul_nonneg ih (hD n)

theorem agg_mono (D U : Nat → Int) (hD : ∀ n : Nat, 0 ≤ D (n+1))
    (hU : ∀ n : Nat, 0 ≤ U (n+1) ∧ U (n+1) ≤ D (n+1)) (n : Nat) :
    agg U n ≤ agg D n := by
  induction n with
  | zero => simp [agg]
  | succ n ih =>
    change agg U n * U (n+1) ≤ agg D n * D (n+1)
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right ih (hU n).1)
      (Int.mul_le_mul_of_nonneg_left (hU n).2 (agg_nonneg D hD n))

/-- Finite union bound for unequal reciprocal denominators, carried by shell number. -/
theorem shell_deficit (ell H : Int) (D U : Nat → Int) (hell : 0 ≤ ell)
    (hD : ∀ n : Nat, 0 ≤ D (n+1))
    (hU : ∀ n : Nat, 0 ≤ U (n+1) ∧ U (n+1) ≤ D (n+1))
    (hLocal : ∀ n : Nat, 2*ell^(n+1)*(D (n+1)-U (n+1)) ≤
      (((n : Int)+1)*H+1)*D (n+1)) (n : Nat) :
    2*ell^n*(agg D n-agg U n) ≤ budget ell H n * agg D n := by
  induction n with
  | zero => simp [agg,budget]
  | succ n ih =>
    let A := agg D n
    let B := agg U n
    let x := D (n+1)
    let y := U (n+1)
    let c := ((n:Int)+1)*H+1
    have hAB : B ≤ A := agg_mono D U hD hU n
    have hA : 0 ≤ A := agg_nonneg D hD n
    have hx : 0 ≤ x := hD n
    have hxy : 0 ≤ x-y := by
      have hh : y ≤ x := (hU n).2
      omega
    have hLoc : 2*ell^(n+1)*(x-y) ≤ c*x := hLocal n
    have hBas : 2*ell^n*(A-B) ≤ budget ell H n * A := ih
    have hDiff : A*x-B*y ≤ (A-B)*x+A*(x-y) := calc
      A*x-B*y = (A-B)*x+B*(x-y) := by grind
      _ ≤ (A-B)*x+A*(x-y) :=
        Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right hAB hxy) _
    have hMul : 0 ≤ 2*ell^(n+1) := Int.mul_nonneg (by decide) (Int.pow_nonneg hell)
    change 2*ell^(n+1)*(A*x-B*y) ≤ budget ell H (n+1)*(A*x)
    calc
      2*ell^(n+1)*(A*x-B*y) ≤ 2*ell^(n+1)*((A-B)*x+A*(x-y)) :=
        Int.mul_le_mul_of_nonneg_left hDiff hMul
      _ = ell*(2*ell^n*(A-B))*x + A*(2*ell^(n+1)*(x-y)) := by
        rw [Int.pow_succ]
        grind
      _ ≤ ell*(budget ell H n * A)*x + A*(c*x) :=
        Int.add_le_add
          (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hBas hell) hx)
          (Int.mul_le_mul_of_nonneg_left hLoc hA)
      _ = budget ell H (n+1)*(A*x) := by
        simp only [budget, c]
        grind

theorem exceptional_envelope (ell H P U : Int) (n : Nat)
    (hell : 7 ≤ ell) (hH0 : 0 ≤ H) (hH : 2*H ≤ ell-1)
    (hP : 0 ≤ P) (h : 2*ell^n*(P-U) ≤ budget ell H n * P) :
    8*ell*P ≤ 15*(ell-1)*U := by
  have hd : 0 < ell^n := Int.pow_pos (by omega)
  have hc : 0 ≤ 2*(ell-1) := by omega
  have hb := global_budget ell H n (by omega) hH0 hH
  have hWide : ell^n*(4*(ell-1)*(P-U)) ≤ ell^n*((ell+2)*P) := calc
    ell^n*(4*(ell-1)*(P-U)) = (2*(ell-1))*(2*ell^n*(P-U)) := by grind
    _ ≤ (2*(ell-1))*(budget ell H n * P) := Int.mul_le_mul_of_nonneg_left h hc
    _ = (2*(ell-1)*budget ell H n)*P := by grind
    _ ≤ ((ell+2)*ell^n)*P := Int.mul_le_mul_of_nonneg_right hb hP
    _ = ell^n*((ell+2)*P) := by grind
  have hNarrow : 4*(ell-1)*(P-U) ≤ (ell+2)*P := by
    by_cases hh : 4*(ell-1)*(P-U) ≤ (ell+2)*P
    · exact hh
    · have hv := Int.mul_lt_mul_of_pos_left (show (ell+2)*P < 4*(ell-1)*(P-U) by omega) hd
      omega
  have hSplit : (3*ell-6)*P + (ell+2)*P = 4*(ell-1)*(P-U)+4*(ell-1)*U := by grind
  have hRatio : (3*ell-6)*P ≤ 4*(ell-1)*U := by omega
  have hf : 32*ell ≤ 15*(3*ell-6) := by omega
  have hz : 4*(8*ell*P) ≤ 4*(15*(ell-1)*U) := calc
    4*(8*ell*P) = (32*ell)*P := by grind
    _ ≤ (15*(3*ell-6))*P := Int.mul_le_mul_of_nonneg_right hf hP
    _ = 15*((3*ell-6)*P) := by grind
    _ ≤ 15*(4*(ell-1)*U) := Int.mul_le_mul_of_nonneg_left hRatio (by decide)
    _ = 4*(15*(ell-1)*U) := by grind
  omega

/-- Exact tests for the rational costs of the first few small shells. -/
theorem small_shell_cross_gaps :
    10*342578743685 < (3812798742493 : Int) ∧
    10*184835702933533699 < (1862645149230957031 : Int) ∧
    10*37086022167224303599 < (405631866441569630491 : Int) ∧
    9 < (11 : Int) ∧ 9*82 < (781 : Int) ∧ 9 < (2801 : Int) ∧ 9 < (3221 : Int) := by decide

theorem small_shell_final_cross_gaps :
    8*405 < (15*218 : Int) ∧ 3*439 < (1440 : Int) ∧ 8*93024 < (15*50449 : Int) := by decide

end OddSigmaShellV1

#print axioms OddSigmaShellV1.budget_identity
#print axioms OddSigmaShellV1.global_budget
#print axioms OddSigmaShellV1.agg_nonneg
#print axioms OddSigmaShellV1.agg_mono
#print axioms OddSigmaShellV1.shell_deficit
#print axioms OddSigmaShellV1.exceptional_envelope
#print axioms OddSigmaShellV1.small_shell_cross_gaps
#print axioms OddSigmaShellV1.small_shell_final_cross_gaps
