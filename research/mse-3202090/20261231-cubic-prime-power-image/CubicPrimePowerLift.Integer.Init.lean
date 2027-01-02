import Init
namespace CubicPrimePowerLift
open Lean.Grind Std

def cubicZ (x : Int) : Int := x*x*x-x
def slopeZ (x : Int) : Int := 3*x*x-1

theorem cubicZ_add (x h : Int) :
    cubicZ (x+h)=cubicZ x+h*slopeZ x+3*x*h*h+h*h*h := by
  unfold cubicZ slopeZ
  grind only

theorem slopeZ_add (x h : Int) :
    slopeZ (x+h)=slopeZ x+6*x*h+3*h*h := by
  unfold slopeZ
  grind only

theorem lift_exact_step (p c r x t u inv b : Int)
    (hc : c=p*r) (hu : cubicZ x-t=c*u) (hinv : slopeZ x*inv=1+p*b) :
    ∃ y j v d : Int, y-x=p*j ∧ cubicZ y-t=(p*c)*v ∧ slopeZ y*inv=1+p*d := by
  let k : Int := -u*inv
  have HK : k*slopeZ x=-u*(1+p*b) := calc
    _ = -u*(slopeZ x*inv) := by dsimp [k]; grind only
    _ = _ := by rw [hinv]
  have lead : c*u+c*k*slopeZ x=-(p*c)*(u*b) := calc
    _ = c*(u+k*slopeZ x) := by grind only
    _ = _ := by rw [HK]; grind only
  have tail : 3*x*(c*k)*(c*k)+(c*k)*(c*k)*(c*k)=(p*c)*(3*x*r*k*k+c*r*k*k*k) := by
    rw [hc]
    grind only
  refine ⟨x+c*k,r*k,-u*b+3*x*r*k*k+c*r*k*k*k,
    b+6*x*r*k*inv+3*c*r*k*k*inv,?_,?_,?_⟩
  · rw [hc]; grind only
  · rw [cubicZ_add]
    calc
      _ = (c*u+c*k*slopeZ x)+(3*x*(c*k)*(c*k)+(c*k)*(c*k)*(c*k)) := by
        rw [←hu]; grind only
      _ = _ := by rw [lead,tail]; grind only
  · rw [slopeZ_add]
    calc
      _ = slopeZ x*inv+(6*x*(c*k)+3*(c*k)*(c*k))*inv := by grind only
      _ = _ := by rw [hinv,hc]; grind only

theorem lift_exact_all (p x t w inv b : Int)
    (hroot : cubicZ x-t=p*w) (hinv : slopeZ x*inv=1+p*b) :
    ∀ n : Nat, ∃ y j v d : Int, y-x=p*j ∧ cubicZ y-t=p^(n+1)*v ∧
      slopeZ y*inv=1+p*d := by
  intro n
  induction n with
  | zero =>
    refine ⟨x,0,w,b,by simp,?_,hinv⟩
    have e : p^1=p := by rw [Int.pow_succ] <;> grind only
    simpa only [Nat.zero_add,e] using hroot
  | succ n ih =>
    obtain ⟨z,j0,v0,d0,shift,root,inverse⟩ := ih
    have fac : p^(n+1)=p*p^n := by rw [Int.pow_succ]; grind only
    obtain ⟨y,j,v,d,shift',lifted,inverse'⟩ :=
      lift_exact_step p (p^(n+1)) (p^n) z t v0 inv d0 fac root inverse
    refine ⟨y,j+j0,v,d,?_,?_,inverse'⟩
    · grind only
    · have eq : p^(n+1+1)=p*(p^(n+1)) := by rw [Int.pow_succ]; grind only
      rw [eq]
      exact lifted

theorem odd_cubic_factor (z : Int) :
    cubicZ (3+4*z)=8*(3+13*z+18*z*z+8*z*z*z) := by
  unfold cubicZ
  grind only

theorem odd_cubic_quotient_slope (z : Int) :
    13+36*z+24*z*z=1+2*(6+18*z+12*z*z) := by
  grind only

#print axioms odd_cubic_factor
#print axioms odd_cubic_quotient_slope
#print axioms cubicZ_add
#print axioms slopeZ_add
#print axioms lift_exact_step
#print axioms lift_exact_all
end CubicPrimePowerLift
