import Lean

namespace GibbsConstant

-- The common entropy term disappears from the per-rank likelihood ratio.
theorem score_difference (hn a b e k mn vn p q : Rat) :
    (-hn-a*(e-mn)+p)-(-hn-b*(k-vn)+q)
      = b*(k-vn)-a*(e-mn)+p-q := by grind

theorem rounding_recursion (b k center a e c y A z phase : Rat)
    (h : b*phase = b*(k-center) - (a*e+c+y+A*z*z)) :
    b*(k-center)-a*e=c+y+A*z*z+b*phase := by grind

theorem centered_quadratic (a b z d : Rat) :
    (a*z+b*d)*(a*z+b*d)-(a*z)*(a*z)
      = 2*a*b*z*d+b*b*d*d := by grind

theorem variance_constant (v vscaled coeff : Rat)
    (h : 2*v*coeff=vscaled-1) :
    2*(v*coeff)=vscaled-1 := by grind

theorem centered_two_variance (x y m : Rat) :
    (x-m)*(x-m)+(y-m)*(y-m)
      = x*x+y*y-2*m*(x+y)+2*m*m := by grind

theorem centered_three (x y z m q : Rat) (h : x+y+z=3*m) :
    (x-q)*(x-q)+(y-q)*(y-q)+(z-q)*(z-q)
      = (x-m)*(x-m)+(y-m)*(y-m)+(z-m)*(z-m)+3*(m-q)*(m-q) := by grind

-- Pairwise nonpositive covariance for uniform fixed-weight labels.
theorem no_replacement_covariance (N K : Rat) :
    (K*(K-1))*N - K*K*(N-1) = -K*(N-K) := by grind

theorem two_exchange (p q a b : Rat) :
    (p*a+q*b)-(p*b+q*a)=(p-q)*(a-b) := by grind

theorem balanced_upper_gap (x y q : Rat) :
    (x-q)*(x-q)+(y-q)*(y-q)
      = (x-y)*(x-y)/2+2*((x+y)/2-q)*((x+y)/2-q) := by grind

-- This is the reduction of the d-phase mean after summing the gap offsets.
theorem phase_mean_num (d r g : Rat) :
    d*(1-r)-(d-1)/2 = (d-1)/2+g ↔ g=1-d*r := by grind

theorem symmetrized_gaussian (r s lr : Rat) :
    (r-1-lr)/2+(s-1+lr)/2=(r+s-2)/2 := by grind

theorem affinity_log_cancel (a b eta u v lR : Rat) :
    -eta*(-lR/2+(a-b)/2+v-u)+eta*a/2-eta*b/2
      = eta*lR/2+eta*(u-v) := by grind

theorem two_slope_sum (a b La Lb ma mb r s lr : Rat) :
    ((r-1-lr)/2 + Lb-La+ma+b/2)
      + ((s-1+lr)/2+La-Lb+mb+a/2)
       = (r+s-2)/2+(ma+a/2)+(mb+b/2) := by grind

theorem shell_overlap_split (l m r : Int) :
    r-l=(m-l)+(r-m) := by omega

theorem rank_equivalence (l r k : Nat) (hl : l < k) (hr : k ≤ r) :
    k-l ≤ r-l ∧ l+(k-l)=k := by omega

#print axioms score_difference
#print axioms rounding_recursion
#print axioms centered_quadratic
#print axioms variance_constant
#print axioms centered_two_variance
#print axioms centered_three
#print axioms no_replacement_covariance
#print axioms two_exchange
#print axioms balanced_upper_gap
#print axioms phase_mean_num
#print axioms symmetrized_gaussian
#print axioms affinity_log_cancel
#print axioms two_slope_sum
#print axioms shell_overlap_split
#print axioms rank_equivalence

end GibbsConstant
