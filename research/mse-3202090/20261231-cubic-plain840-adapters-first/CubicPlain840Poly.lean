import CubicVerifiedRoots
import CubicPlain840Constants
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/- Candidate, not a checked Mathlib module.  It is deliberately independent
   of the same-minor application: the polynomial bound is unconditional
   for every literal column map, with no selected-column count needed. -/
namespace CubicPlain840Poly

open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree)
open CubicCanonicalArchMajorant (centerW)
open CubicPermutationWindow (SignedPermutation)

noncomputable section

def width (R S m : Nat) : Nat := (R-1)*m+(S-1)
def halfWidth (R S m : Nat) : ℝ := (width R S m:ℝ)/2
def ctr (R S m : Nat) : ℂ := Complex.ofReal (halfWidth R S m)

theorem halfWidth_nonneg (R S m : Nat) : 0≤halfWidth R S m := by
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem column_bound {K L R S : Nat} (m : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (j : Fin (K*L)) :
    ‖centerW m (ctr R S m) cols j‖≤halfWidth R S m := by
  let n : Nat := (cols j).1.val*m+(cols j).2.val
  have hn : n≤width R S m :=
    CubicPlain840Constants.index_in_width (m:=m) (cols j).1.isLt (cols j).2.isLt
  have hR : (n:ℝ)≤(width R S m:ℝ) := by exact_mod_cast hn
  have h0 : (0:ℝ)≤(n:ℝ) := Nat.cast_nonneg _
  change ‖(n:ℂ)-Complex.ofReal (halfWidth R S m)‖≤halfWidth R S m
  rw [←Complex.ofReal_natCast n,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  unfold halfWidth
  constructor <;> linarith

private theorem list_prod_map_nonneg {I : Type} (f : I→ℝ) (hf : ∀i,0≤f i) (xs : List I) :
    0≤(xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons x ys ih => simpa only [List.map_cons,List.prod_cons] using mul_nonneg (hf x) ih

private theorem list_prod_map_mono {I : Type} (f g : I→ℝ)
    (hf : ∀i,0≤f i) (hfg : ∀i,f i≤g i) (xs : List I) : (xs.map f).prod≤(xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    simpa only [List.map_cons,List.prod_cons] using mul_le_mul (hfg x) ih
      (list_prod_map_nonneg f hf ys) ((hf x).trans (hfg x))

def bound {K L : Nat} (R S m : Nat) : ℝ :=
  ((List.finRange (K*L)).map (fun i =>
    (halfWidth R S m)^(rowDegree i)*(fac (rowDegree i):ℝ)⁻¹)).prod

theorem bound_nonneg {K L : Nat} (R S m : Nat) :
    0≤bound (K:=K) (L:=L) R S m := by
  unfold bound
  apply list_prod_map_nonneg
  intro i
  exact mul_nonneg (pow_nonneg (halfWidth_nonneg R S m) _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem all_column_polynomials {K L R S : Nat} (m : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (v : SignedPermutation (K*L)) :
    ((List.finRange (K*L)).map (fun i =>
      ‖centerW m (ctr R S m) cols (v.fn i)‖^(rowDegree i)*
        (fac (rowDegree i):ℝ)⁻¹)).prod≤bound (K:=K) (L:=L) R S m := by
  unfold bound
  refine list_prod_map_mono _ _ ?_ ?_ _
  · intro i
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro i
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (column_bound m cols (v.fn i)) _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))

#print axioms column_bound
#print axioms bound_nonneg
#print axioms all_column_polynomials

end

end CubicPlain840Poly
