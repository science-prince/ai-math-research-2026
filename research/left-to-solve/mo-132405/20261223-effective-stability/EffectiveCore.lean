import Lean
namespace EffectiveTreeSpectrum

/-- Edge/attachment budget. This is a cardinality identity only. -/
theorem exterior_budget (s v n e e0 a c ell p : Nat)
    (hn : n = s+v+p) (he : n+0 = 1+e+e0+a+p)
    (hv : v = e0+c) (ha : a=c+ell) :
    s = 1+e+ell := by omega

theorem degree_budget (e e0 a p n : Nat)
    (h : n = 1+e+e0+a+p) :
    (2*e+a+p)+1+e0 = n+e := by omega

theorem exterior_nonleaf_budget (k c r : Nat)
    (h : c+1 ≤ r+2*k) (hr : r < 8*k*k) (hk : 1 ≤ k) :
    c ≤ 10*k*k := by
  have hkk : k ≤ k*k := by
    simpa using Nat.mul_le_mul_right k hk
  have h2 : 2*k ≤ 2*(k*k) := Nat.mul_le_mul_left 2 hkk
  have h3 : 8*k*k + 2*(k*k) = 10*k*k := by grind
  omega

theorem too_many_large_bundles (k m r : Nat)
    (hk : 1 ≤ k) (hm : 10*k*k < m) (hr : m ≤ r+k) :
    8*k*k < r := by
  have hkk : k ≤ k*k := by
    simpa using Nat.mul_le_mul_right k hk
  have h2 : 2*(k*k) = 10*k*k-8*k*k := by grind
  omega

/-- A bounded disjoint band count cannot occupy all k intervals. -/
theorem missing_band (k inside : Nat) (h : inside+1 ≤ k)
    (h' : k ≤ inside) : False := by omega

/-- Scalar estimate for the diagonal Rayleigh part. -/
theorem attach_rayleigh_gap (a B w : Rat) (h : a-B ≥ 1-w)
    (hg : a-B < 1/2) : (1/2 : Rat) < w := by grind

theorem large_degree (d a v : Nat) (lam : Rat)
    (hlo : (v:Rat)+(a:Rat)-(1/2:Rat) < lam)
    (hhi : lam ≤ (2*d:Nat)+(a:Rat)) : v ≤ 2*d := by
  by_cases hh : v ≤ 2*d
  · exact hh
  · have hh' : 2*d+1 ≤ v := by omega
    have hf : ((2*d+1:Nat):Rat) ≤ (v:Rat) := Rat.natCast_le_natCast.mpr hh'
    rw [Rat.natCast_add] at hf
    exfalso
    grind

/-- Gap comparison after multiplying by the positive denominator. -/
theorem gap_cleared (v a k : Nat) (hv : 1 ≤ v) (ha : a ≤ k) :
    v+a ≤ (k+1)*v := by
  have h : a ≤ k*v := by
    exact Nat.le_trans ha (by simpa using Nat.mul_le_mul_left k hv)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem gap_scale (V K G E δ : Rat)
    (hg : 4*K*V*G=1) (he : 16*K*V*E=1) (hδ : 8*K*V*δ ≤ 1)
    (hp : 0 < K*V) : δ < G-E := by
  have hf : (K*V)*G = 1/4 := by grind
  have he' : (K*V)*E = 1/16 := by grind
  have hd : (K*V)*δ ≤ 1/8 := by grind
  apply Rat.not_le.mp
  intro h
  have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hp)
  grind

theorem young_gap_identity (x y η : Rat) :
    η*(η*x*x-2*x*y)+y*y = (η*x-y)*(η*x-y) := by grind

theorem spectral_error_budget (k s : Nat) (h : s ≤ k) :
    4*s+2*(k-s) ≤ 4*k := by omega

theorem residual_budget (n k s e e0 ell j : Nat)
    (hS : s=1+e+ell) (hJ : k=s+j) :
    (n+s+e)+(e0+2*j+ell)=n+2*k+e0-1 := by omega

theorem square_root_gap_cleared (x y : Rat)
    (hx : 7/5 ≤ x) (hy : y ≤ 7/4) : 1/20 ≤ 2*x-1-y := by grind

theorem star_comparison_gap (t u k : Rat) (h1 : u-t ≥ 1/20)
    (h2 : u+t ≥ 2*k) (hk : 0 ≤ k) :
    k/10 ≤ u*u-t*t := by
  have ha : 0 ≤ 2*k := by grind
  have hb : 0 ≤ u+t := Rat.le_trans ha h2
  have hc := Rat.mul_le_mul_of_nonneg_right h1 hb
  have hd := Rat.mul_le_mul_of_nonneg_left h2 (by grind : (0:Rat) ≤ 1/20)
  grind

#print axioms exterior_budget
#print axioms degree_budget
#print axioms exterior_nonleaf_budget
#print axioms too_many_large_bundles
#print axioms missing_band
#print axioms attach_rayleigh_gap
#print axioms large_degree
#print axioms gap_cleared
#print axioms gap_scale
#print axioms young_gap_identity
#print axioms spectral_error_budget
#print axioms residual_budget
#print axioms square_root_gap_cleared
#print axioms star_comparison_gap
end EffectiveTreeSpectrum
