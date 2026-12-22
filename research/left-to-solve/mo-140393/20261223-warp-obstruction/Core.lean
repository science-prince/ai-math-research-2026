import Lean

namespace WarpedCylinders

theorem normalization_rr (w wr s ss : Rat) (h : s*s = w) (hd : 2*s*ss = wr) :
    2*w*ss-s*wr = 0 := by grind

theorem raw_tt_coeff (k a b S : Rat) :
    (2*a - (2*(b/2) + (-k)*a))*S = ((k+2)*a-b)*S := by grind

theorem raw_pp_coeff (b S : Rat) : 2*(b/2)*S = b*S := by grind

theorem equal_constant_jet (c d S V Vtt Stt : Rat)
    (h1 : (2*c-d)*S+Stt = 0) (h2 : d*S+Stt = 0)
    (h3 : -c*V-Vtt = 0) :
    2*(c-d)*S = 0 ∧ Stt = -d*S ∧ Vtt = -c*V := by
  constructor
  · grind
  constructor <;> grind

theorem unequal_constant_jet (c d S Stt : Rat) (h : c ≠ d)
    (h1 : (2*c-d)*S+Stt = 0) (h2 : d*S+Stt = 0) : S = 0 := by grind

theorem radial_tt_correction (j a e At : Rat)
    (hr : e = (-2*j)*a) :
    j*(-2*a-2*At) = e-2*(j*At) := by grind

theorem radial_tp_correction (j Ap Bt : Rat) :
    j*(-Ap+Bt) = -(j*Ap)-(-j*Bt) := by grind

theorem radial_pp_correction (j a e Bp : Rat)
    (hr : e = (-2*j)*a) :
    j*(2*a+2*Bp) = -e-2*(-j*Bp) := by grind

theorem inverse_first_jet (g0 g1 d0 d1 : Rat)
    (h0 : g0*d0=1) (h1 : g0*d1+g1*d0=0) :
    d1 = -g1*d0*d0 := by grind

theorem sqrt_first_jet (a u : Rat) (h : u+u=a) : u=a/2 := by grind

theorem obstruction_detects (k a b S : Rat)
    (hk : 0 < k) (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : ((k+2)*a-b)*S=0) (h2 : b*S=0) : S=0 := by
  rcases hab with ha | hb
  · have hj : k + 2 ≠ 0 := by grind
    have hz : (k+2)*(a*S)=0 := by grind
    grind
  · grind

theorem quadratic_model (c r s I J : Rat) (hs : s*s=r*r+c)
    (hi : c*I=1-r/s) (hj : c*J=s/r-1) (hr : r ≠ 0) (hn : s ≠ 0) :
    2*(r*r+c)-2*r*s=2*c*((r*r+c)*I) ∧
      2*r*s-2*r*r=2*c*(r*r*J) := by
  constructor <;> grind

theorem mixed_model (c r s I J : Rat) (hs : s*s=r*r+c)
    (hi : c*I=1-r/s) (hj : c*J=s/r-1) (hr : r ≠ 0) (hn : s ≠ 0) :
    c*((r*r+c)*I+r*r*J)=c := by grind

theorem corrected_tt (j m g E U : Rat)
    (he : j*(m-g)=E-2*U) :
    j*m-E+2*U=j*g := by grind

theorem corrected_tp (j m g U V : Rat)
    (he : j*(m-g) = -U-V) :
    j*m+U+V=j*g := by grind

theorem corrected_pp (j m g E V : Rat)
    (he : j*(m-g) = -E-2*V) :
    j*m+E+2*V=j*g := by grind

#print axioms normalization_rr
#print axioms raw_tt_coeff
#print axioms raw_pp_coeff
#print axioms equal_constant_jet
#print axioms unequal_constant_jet
#print axioms radial_tt_correction
#print axioms radial_tp_correction
#print axioms radial_pp_correction
#print axioms inverse_first_jet
#print axioms sqrt_first_jet
#print axioms obstruction_detects
#print axioms quadratic_model
#print axioms mixed_model
#print axioms corrected_tt
#print axioms corrected_tp
#print axioms corrected_pp

end WarpedCylinders
