
namespace CubicSpecificRoots

open Lean.Grind Std CubicOrderCore CubicActualRootValues CubicSameActualMinor
  CubicScalarEmbedding
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Field F]

def upperRoot (u v I : F) : F := (u+I*v)*(2:F)⁻¹
def lowerRoot (u v I : F) : F := (u-I*v)*(2:F)⁻¹

theorem split_pair (u v I : F) (two : (2:F)≠0) (hI : I*I= -1) (hv : v*v=3*u*u-4) :
    upperRoot u v I+lowerRoot u v I=u ∧ upperRoot u v I*lowerRoot u v I=u*u-1 := by
  have I2 := Field.mul_inv_cancel two
  constructor
  · unfold upperRoot lowerRoot
    grind only
  · unfold upperRoot lowerRoot
    have inv4 : (4:F)*((2:F)⁻¹*(2:F)⁻¹)=1 := by grind only
    grind only

theorem vieta_implies_root (q x y z : F) (h1 : x+y+z=0)
    (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  have e (t : F) : (t-x)*(t-y)*(t-z)=t*t*t-t+q := by grind only
  constructor
  · have h := e x
    have d : x-x=0 := by grind only
    rw [d,Semiring.zero_mul,Semiring.zero_mul] at h
    exact h.symm
  · constructor
    · have h := e y
      have d : y-y=0 := by grind only
      rw [d,Semiring.mul_zero,Semiring.zero_mul] at h
      exact h.symm
    · have h := e z
      have d : z-z=0 := by grind only
      rw [d,Semiring.mul_zero] at h
      exact h.symm

theorem actual_cubic_split (q u v I : F)
    (two : (2:F)≠0) (hI : I*I= -1) (hC : u*u*u-u=q) (hv : v*v=3*u*u-4) :
    let x := -u
    let y := upperRoot u v I
    let z := lowerRoot u v I
    x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -q ∧
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  obtain ⟨s,p⟩ := split_pair u v I two hI hv
  obtain ⟨a,b,c⟩ := explicit_cubic_symmetric q u _ _ hC s p
  exact ⟨a,b,c,vieta_implies_root q _ _ _ a b c⟩

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem real_root_unit_gt_one (q u : E) (hu : 0<u) (hq : 0<q) (h : u*u*u-u=q) :
    1<u := by
  apply Classical.byContradiction
  intro no
  have hu1 : u≤1 := by grind only
  have hu0 := Preorder.le_of_lt hu
  have a := OrderedRing.mul_le_mul_of_nonneg_left hu1 hu0
  rw [Semiring.mul_one] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_right a hu0
  have c := IsPreorder.le_trans _ _ _ b a
  grind only


#print axioms split_pair
#print axioms vieta_implies_root
#print axioms actual_cubic_split
#print axioms real_root_unit_gt_one

end CubicSpecificRoots
