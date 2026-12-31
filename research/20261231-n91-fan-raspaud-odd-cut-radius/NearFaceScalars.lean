import Init
import Init.Omega

/- Scalar core only. H=h-5 is the nonnegative shifted cut threshold. -/
namespace FanRaspaudNearFace

theorem main (H r f nu m tau eA eB u R ell fA fB : Int)
    (hh : 0 ≤ H) (heB : 2*ell ≤ eB) (hu : (H+4)*m ≤ u) (hu0 : 0 ≤ u)
    (hell : ell ≤ 2*r+(nu+m))
    (hb : eA+eB+u+R+(H+5)*(2*r) = 2*f)
    (hj : (H+5)*(2*r)+eA+eB+u ≤ fA+fB)
    (hfa : fA+(H+3)*nu ≤ R+m+2*eA)
    (hfb : fB ≤ 2*r+nu+m+(H+2)*ell+eB+2*tau) :
    (H+9)*r+nu+m ≤ f+tau := by
  have ht := Int.mul_le_mul_of_nonneg_left hell hh
  rw [Int.mul_add, Int.mul_add] at ht
  have hh2 : H*(2*r) = 2*(H*r) := by
    rw [Int.mul_comm 2 r, ← Int.mul_assoc, Int.mul_comm (H*r) 2]
  rw [Int.add_mul,hh2] at hb hj
  rw [Int.add_mul] at hu hfa hfb ⊢
  rw [hh2] at ht
  omega

theorem smallOverlapForcesSaturation (h r f nu m tau : Int)
    (hh : 5 ≤ h) (hr : 1 ≤ r) (hn : 0 ≤ nu) (hm : 0 ≤ m)
    (hb : (h+4)*r+nu+m ≤ f+tau) (hf : f ≤ h+3) :
    1 ≤ tau := by
  have hmul := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ h+4 by omega)
  rw [Int.mul_one] at hmul
  omega

#print axioms main
#print axioms smallOverlapForcesSaturation

end FanRaspaudNearFace
