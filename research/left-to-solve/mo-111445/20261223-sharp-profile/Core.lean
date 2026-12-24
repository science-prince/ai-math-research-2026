import Lean

namespace SharpBand

theorem moving_square (a b s x h : Rat) :
    a*a + (b+s*(x+h)-b)*(b+s*(x+h)-b) - (a*a+(s*h)*(s*h))
      = s*s*(x*x+2*x*h) := by grind

theorem centered_two (x y : Rat) :
    2*(x*x+y*y)-(y-x)*(y-x)=(x+y)*(x+y) := by grind

theorem centered_three (x y z t : Rat) :
    (x+t)*(x+t)+(y+t)*(y+t)+(z+t)*(z+t)
      = x*x+y*y+z*z+2*t*(x+y+z)+3*t*t := by grind

theorem inward_shift_three (a b t beta : Rat) :
    (t+beta)*(t+beta)+(t+a+beta)*(t+a+beta)+(t+a+b+beta)*(t+a+b+beta)
      -((beta*beta)+(a+beta)*(a+beta)+(a+b+beta)*(a+b+beta))
     = t*(3*t+6*beta+4*a+2*b) := by grind

theorem product_gap (C q x y z : Rat) :
    (q+C*x)*(q+C*y)*(q+C*z)-q*q*q =
       C*q*q*(x+y+z)+C*C*q*(x*y+x*z+y*z)+C*C*C*x*y*z := by grind

theorem scale_three (r a b : Rat) :
    (r*a)*(r*b)*(r*(a+b))=r*r*r*(a*b*(a+b)) := by grind

theorem three_cost_num (a b : Rat) :
    b+(a+b)+a=2*(a+b) := by grind

theorem reciprocal_midpoint_num (a b : Rat) :
    (a+b)*(a+b)-4*a*b=(a-b)*(a-b) := by grind

theorem convex_square (a b p : Rat) :
    p*a*a+(1-p)*b*b-(p*a+(1-p)*b)*(p*a+(1-p)*b)
      = p*(1-p)*(a-b)*(a-b) := by grind

theorem three_linear_cost (a b : Rat) :
    (2*a+b)*(2*a+b)-8*a*b=(2*a-b)*(2*a-b) := by grind

theorem shifted_three_quad (a b : Rat) :
    a*a+(a+b)*(a+b)=2*a*a+2*a*b+b*b := by grind

theorem three_quad_cost (a b c : Rat) (hc : c*c=2) :
    a*a+(a+b)*(a+b)-(2+2*c)*a*b=(c*a-b)*(c*a-b) := by grind

theorem three_projection_weights (d0 d1 d2 a b : Rat) :
    (d0*a*(a+b)-d1*(a+b)+d2) * b
      +(d1*b-d2)*(a+b)+d2*a = d0*a*b*(a+b) := by grind

theorem projection_gap_scale_two (d s x y : Rat) :
    (d+s*x)*(d+s*x)-d*d+((d+s*y)*(d+s*y)-d*d)
     = 2*d*s*(x+y)+s*s*(x*x+y*y) := by grind

#print axioms moving_square
#print axioms centered_two
#print axioms centered_three
#print axioms inward_shift_three
#print axioms product_gap
#print axioms scale_three
#print axioms three_cost_num
#print axioms reciprocal_midpoint_num
#print axioms convex_square
#print axioms three_linear_cost
#print axioms shifted_three_quad
#print axioms three_quad_cost
#print axioms three_projection_weights
#print axioms projection_gap_scale_two

end SharpBand
