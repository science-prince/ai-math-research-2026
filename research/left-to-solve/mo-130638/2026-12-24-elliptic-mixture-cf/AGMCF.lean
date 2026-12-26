import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace AGMCF

theorem step_width (a z l u p q : Rat)
    (hp : (1-a*z*l)*p = 1) (hq : (1-a*z*u)*q = 1) :
    q-p = a*z*(u-l)*p*q := by
  have hl := congrArg (· * q) hp
  have hu := congrArg (p * ·) hq
  grind

theorem endpoint_pair (a b x y m : Rat)
    (hs : a+b=1/2) (hm : (1-b*x)*m=1) (hy : (1-a*m)*y=1) :
    (a+b*(2-x))*(2-y) = b*(2-x) := by
  have h := congrArg ((1-b*x)* ·) hy
  have h' := congrArg (· * (a*y)) hm
  grind

theorem endpoint_reciprocal (a b r s w v : Rat)
    (hs : (a+b*r)*s=b*r) (hr : r*w=1) (hv : s*v=1) :
    b*v=b+a*w := by
  have hs' := congrArg (· * (w*v)) hs
  grind

theorem coefficients_sum (n a b : Rat) (_hn : 0 ≤ n)
    (ha : 8*(n+1)*a=2*n+1) (hb : 8*(n+1)*b=2*n+3) :
    a+b=1/2 := by
  have h0 : 8*(n+1) ≠ 0 := by grind
  have h₁ : (8*(n+1))*(a+b-1/2)=0 := by grind
  rcases Rat.mul_eq_zero.mp h₁ with h | h <;> grind

theorem endpoint_limits (a b c : Rat) (h : a+b=1/2)
    (h₁ : a*c=1/2) :
    (1-a*c)*2=1 ∧ (1-b*2)*c=1 := by
  have hh := congrArg (· * c) h
  constructor <;> grind

theorem weighted_harmonic (j a b w v : Rat) (hj : 0 ≤ j)
    (ha : 8*(j+1)*a=2*j+1) (hb : 8*(j+1)*b=2*j+3)
    (hn : b*v=b+a*w)
    (wf vf unit : Rat) (h_wf : (2*j+3)*wf = w) (h_vf : (2*j+1)*vf = v)
    (h_unit : (2*j+1)*unit = 1) :
    vf = unit+wf := by
  have h := congrArg ((8*(j+1))* ·) hn
  have h₁ : (2*j+3)*(2*j+1)*(vf-unit-wf)=0 := by grind
  rcases Rat.mul_eq_zero.mp h₁ with h | h
  · rcases Rat.mul_eq_zero.mp h with h | h <;> grind
  · grind

def window (f : Nat → Rat) (j : Nat) : Nat → Rat
  | 0 => f j
  | m+1 => f j+window f (j+1) m

theorem backward_sum (w f : Nat → Rat) (j m : Nat)
    (last : w (j+m)=f (j+m))
    (step : ∀ i, i<m → w (j+i)=f (j+i)+w (j+i+1)) :
    w j=window f j m := by
  induction m generalizing j with
  | zero => simpa [window] using last
  | succ m ih =>
    have hj : w j = f j+w (j+1) := by
      simpa only [Nat.add_zero] using step 0 (Nat.zero_lt_succ m)
    have hlast : w ((j+1)+m) = f ((j+1)+m) := by
      rw [show (j+1)+m = j+(m+1) by omega]
      exact last
    have hs : ∀ i, i<m → w ((j+1)+i)=f ((j+1)+i)+w ((j+1)+i+1) := by
      intro i hi
      rw [show (j+1)+i = j+(i+1) by omega]
      exact step (i+1) (by omega)
    rw [window, hj, ih (j+1) hlast hs]

theorem power_nonnegative (z : Rat) (hz : 0≤z) (m : Nat) : 0≤ z^m := by
  induction m with
  | zero => grind
  | succ m ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    exact Rat.mul_nonneg ih hz

theorem propagates_width (a b d e : Nat → Rat) (z : Rat) (hz : 0≤z) (j m : Nat)
    (ht : d (j+m)≤e (j+m))
    (h₁ : ∀ i, i<m → 0≤a (j+i) ∧ a (j+i)≤b (j+i) ∧ 0≤e (j+i+1))
    (h₂ : ∀ i, i<m → d (j+i)=z*a (j+i)*d (j+i+1) ∧
                            e (j+i)=b (j+i)*e (j+i+1)) :
    d j≤z^m*e j := by
  induction m generalizing j with
  | zero =>
    have h : (z^0 : Rat)=1 := by grind
    simpa only [h, Rat.one_mul, Nat.add_zero] using ht
  | succ m ih =>
    have ht' : d ((j+1)+m)≤e ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact ht
    have h₁' : ∀ i, i<m → 0≤a ((j+1)+i) ∧ a ((j+1)+i)≤b ((j+1)+i) ∧ 0≤e ((j+1)+i+1) := by
      intro i hi
      rw [show (j+1)+i=j+(i+1) by omega]
      exact h₁ (i+1) (by omega)
    have h₂' : ∀ i, i<m → d ((j+1)+i)=z*a ((j+1)+i)*d ((j+1)+i+1) ∧
                                e ((j+1)+i)=b ((j+1)+i)*e ((j+1)+i+1) := by
      intro i hi
      rw [show (j+1)+i=j+(i+1) by omega]
      exact h₂ (i+1) (by omega)
    have h₃ := ih (j+1) ht' h₁' h₂'
    have ⟨ha,hab,he⟩ := h₁ 0 (Nat.zero_lt_succ m)
    have ⟨hd,heq⟩ := h₂ 0 (Nat.zero_lt_succ m)
    simp only [Nat.add_zero] at ha hab he hd heq
    have hh := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.mul_nonneg hz ha)
    have hab' := Rat.mul_le_mul_of_nonneg_right hab he
    have hm : 0 ≤ z^(m+1) := power_nonnegative z hz (m+1)
    have hv := Rat.mul_le_mul_of_nonneg_left hab' hm
    rw [Lean.Grind.Semiring.pow_succ] at hv ⊢
    rw [heq,hd]
    grind

theorem mixed_fraction_symmetry (u t b c : Rat)
    (hu : (1-t*(2*u-1))*b = (1+t)*(1-u))
    (hc : (1+t*(2*u-1))*c = (1+t)*u) :
    (1-t*t*(2*u-1)*(2*u-1))*(b+c-1) = t*(1-(2*u-1)*(2*u-1)) := by
  have h := congrArg (· * (1+t*(2*u-1))) hu
  have hl := congrArg (· * (1-t*(2*u-1))) hc
  grind


theorem coefficient_binary_layer (p e w : Nat)
    (hp : p = 2*e) :
    (2*p-1)*w - (p-1)*w = p*w := by
  cases e with
  | zero => subst p; simp
  | succ e =>
    have h : 1≤p := by omega
    have q₁ : 2*p-1 = (p-1)+p := by omega
    rw [q₁,Nat.add_mul]
    omega

theorem reciprocal_quadratic_tail (q s0 s1 s2 v : Rat)
    (h0 : (1-q)*s0 = 1)
    (h1 : (1-q)*s1 = q*s0)
    (h2 : (1-q)*s2 = q*(s0+2*s1))
    (h : v*(1-q)*(1-q)*(1-q) = q*(1+q))
    (hn : 1-q ≠ 0) :
    s2=v := by
  have h' : (s2-v)*(1-q)*(1-q)*(1-q)=0 := by grind
  rcases Rat.mul_eq_zero.mp h' with h | h
  · rcases Rat.mul_eq_zero.mp h with h | h
    · rcases Rat.mul_eq_zero.mp h with h | h <;> grind
    · contradiction
  · contradiction

theorem nome_modulus (a s t : Rat) (h : t*(1+s)=1-s)
    (hw : a*(1+t)*(1+t)=4*t) (hn : (1+t)*(1+t) ≠ 0) :
    a=1-s*s := by
  have hs : (1+t)*(1+s)=2 := by grind
  have hs' : (1-t)*(1+s)=2*s := by grind
  have he : ((1-s*s)*(1+t)*(1+t))=4*t := by
    have w₁ := congrArg (· * (1+t)) hs
    have w₂ := congrArg (· * (1-t)) hs'
    have w₃ : s*(1+t)=1-t := by grind
    grind
  have h0 : (a-(1-s*s))*((1+t)*(1+t))=0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h | h <;> grind

end AGMCF
#print axioms AGMCF.step_width
#print axioms AGMCF.endpoint_pair
#print axioms AGMCF.endpoint_reciprocal
#print axioms AGMCF.coefficients_sum
#print axioms AGMCF.endpoint_limits
#print axioms AGMCF.weighted_harmonic
#print axioms AGMCF.backward_sum
#print axioms AGMCF.power_nonnegative
#print axioms AGMCF.propagates_width
#print axioms AGMCF.mixed_fraction_symmetry
#print axioms AGMCF.coefficient_binary_layer
#print axioms AGMCF.reciprocal_quadratic_tail
#print axioms AGMCF.nome_modulus
