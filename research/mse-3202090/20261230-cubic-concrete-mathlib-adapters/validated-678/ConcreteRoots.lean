import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import CubicVerifiedRoots

/- Concrete instance experiment on the pinned Lean/Mathlib toolchain.
It targets the archived t ≥ 750 packet, not the full cubic theorem. -/
noncomputable section
namespace CubicConcreteRoots
open scoped ComplexConjugate

def realEmbedding : CubicScalarEmbedding.Embedding Complex.ofReal where
  inj := Complex.ofReal_injective
  zero := Complex.ofReal_zero
  one := Complex.ofReal_one
  add := Complex.ofReal_add
  mul := Complex.ofReal_mul
  sub := Complex.ofReal_sub
  nat := Complex.ofReal_natCast
  int := Complex.ofReal_intCast

def complexMagnitude : CubicFiniteMagnitude.Magnitude (fun z : ℂ => ‖z‖) where
  zero := norm_zero
  one := norm_one
  nonnegative := norm_nonneg
  sum_le := norm_add_le
  multiply := Complex.norm_mul
  inverse := fun z => norm_inv z
  naturals := Complex.norm_natCast

def actualComplexOps :
    CubicActualConjugates750.ComplexOps Complex.ofReal conj (fun z : ℂ => ‖z‖) Complex.I where
  iSquare := Complex.I_mul_I
  iConj := Complex.conj_I
  realConj := Complex.conj_ofReal
  conj_add := map_add _
  conj_mul := map_mul _
  conj_inv := map_inv₀ _
  norm_conj := Complex.norm_conj
  multiply_conj := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  real_positive_mag := fun _ hx => Complex.norm_of_nonneg hx

theorem ordinary_positive_cuberoot (u : ℝ) (hu : 0≤u) :
    ∃ v : ℝ, 0≤v ∧ v*v*v=u := by
  let v : ℝ := u ^ (1/3:ℝ)
  refine ⟨v, Real.rpow_nonneg hu _, ?_⟩
  calc
    v*v*v=v^3 := by ring
    _ = u ^ ((1/3:ℝ)*(3:ℕ)) := (Real.rpow_mul_natCast hu (1/3:ℝ) 3).symm
    _ = u := by norm_num

def realRadicals : CubicCardano750.RealRadicals (E:=ℝ) where
  sqrt := fun x hx => ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.mul_self_sqrt hx⟩
  cbrt := ordinary_positive_cuberoot

theorem concrete_roots (q : ℕ) (hq : (750:ℝ)^3≤(q:ℝ)) :
    Nonempty (CubicActualConjugates750.CubicRoots q Complex.ofReal (fun z : ℂ => ‖z‖)) :=
  CubicActualConjugates750.construct_cubic_packet realRadicals q hq
    Complex.ofReal realEmbedding conj (fun z : ℂ => ‖z‖) complexMagnitude
    Complex.I actualComplexOps

#print axioms realEmbedding
#print axioms complexMagnitude
#print axioms actualComplexOps
#print axioms ordinary_positive_cuberoot
#print axioms realRadicals
#print axioms concrete_roots
end CubicConcreteRoots
