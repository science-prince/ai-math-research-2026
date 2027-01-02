import CubicPlain840RealLog
import Mathlib.Tactic

/- Unrun terminal adapter for the 840 route.  It starts with the concrete
   sandwich after bounding all three upper factors by the same scalar; no
   analytic geometry, positivity or finite certificate is inferred from
   syntax alone. -/
noncomputable section
namespace CubicPlain840Terminal

def cap (f V : ℝ) (P : Nat) (A : ℝ) : ℝ :=
  f*V*(129/10:ℝ)^P*Real.exp (A+1)

theorem take_logs_uniform_triple {r q f V A : ℝ} {G D P : Nat}
    (r0 : 0<r) (q0 : 0<q) (fp : 0<f) (Vp : 0<V)
    (h : (r^G)^3≤q^(2*D)*(cap f V P A)^3) :
    (G:ℝ)*Real.log r≤
      ((2*(D:ℝ))/3)*Real.log q+Real.log f+Real.log V+
       (P:ℝ)*Real.log (129/10:ℝ)+A+1 := by
  have rr : 0<r^G := pow_pos r0 _
  have qp : 0<q^(2*D) := pow_pos q0 _
  have c : 0<cap f V P A := by unfold cap; positivity
  have e := Real.log_le_log (pow_pos rr 3) h
  have hc : Real.log (cap f V P A)=
      Real.log f+Real.log V+(P:ℝ)*Real.log (129/10:ℝ)+(A+1) := by
    unfold cap
    simp (disch := positivity) only [Real.log_mul,Real.log_exp,Real.log_pow]
  rw [Real.log_mul qp.ne' (pow_pos c 3).ne',Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow,hc] at e
  push_cast at e
  nlinarith only [e]

theorem terminal_contradiction (K P G D : Nat) (q f V A x : ℝ)
    (K1 : 0<K) (q0 : 0<q) (f0 : 0<f) (V0 : 0<V)
    (hdeg : 160000*P+2061276*K^2=G)
    (qlog : Real.log q=3*x)
    (hfac : Real.log f+1<((K:ℝ)*((6*K:Nat):ℝ)/2)*(21/10000:ℝ))
    (hpoly : Real.log V<((K:ℝ)*((6*K:Nat):ℝ)/2)*(477/100:ℝ))
    (hcost : 2*(D:ℝ)*x+A<((K:ℝ)*((6*K:Nat):ℝ)/2)*(3099/500:ℝ))
    (hn : (CubicPlain840RealLog.smallRadius^G)^3≤q^(2*D)*(cap f V P A)^3) : False := by
  have Cr := CubicPlain840RealLog.smallRadius_greater_one
  have logg := take_logs_uniform_triple (lt_trans zero_lt_one Cr) q0 f0 V0 hn
  rw [CubicPlain840RealLog.log_smallRadius,qlog] at logg
  have hb : ((K:ℝ)*((6*K:Nat):ℝ)/2)>0 := by
    have k0 : (0:ℝ)<(K:ℝ) := by exact_mod_cast K1
    have n0 : (0:ℝ)<((6*K:Nat):ℝ) := by
      push_cast
      positivity
    positivity
  let Z : ℝ := (K:ℝ)*((6*K:Nat):ℝ)/2
  have hg := congrArg (fun n : Nat => (n:ℝ)) hdeg
  push_cast at hg
  have coeff : (G:ℝ)/160000-(P:ℝ)=Z*(2061276/480000:ℝ) := by
    dsimp only [Z]
    push_cast
    nlinarith only [hg]
  have le' : ((G:ℝ)/160000-(P:ℝ))*Real.log (129/10:ℝ)≤
      (Real.log f+1)+Real.log V+(2*(D:ℝ)*x+A) := by
    nlinarith only [logg]
  rw [coeff,mul_assoc] at le'
  have lo : (439223561/40000000:ℝ)<(2061276/480000:ℝ)*Real.log (129/10:ℝ) := by
    have h := CubicPlain840RealLog.log_rho_lower
    linarith only [h]
  have hlow := mul_lt_mul_of_pos_left lo hb
  change Z*(439223561/40000000:ℝ)<Z*((2061276/480000:ℝ)*Real.log (129/10:ℝ)) at hlow
  change Real.log f+1<Z*(21/10000:ℝ) at hfac
  change Real.log V<Z*(477/100:ℝ) at hpoly
  change 2*(D:ℝ)*x+A<Z*(3099/500:ℝ) at hcost
  have Hz : (0:ℝ)<Z := hb
  linarith only [hlow,le',hfac,hpoly,hcost,Hz]

#print axioms take_logs_uniform_triple
#print axioms terminal_contradiction

end CubicPlain840Terminal
