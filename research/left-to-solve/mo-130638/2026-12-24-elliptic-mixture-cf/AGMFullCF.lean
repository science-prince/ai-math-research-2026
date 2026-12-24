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


structure BracketData where
  coeff : Nat → Rat
  cap : Nat → Rat
  nonneg : ∀ j, 0≤coeff j
  one_le : ∀ j, 1≤cap j
  endpoint : ∀ j, (1-coeff j*cap (j+1))*cap j=1

def oneStep (d : BracketData) (j : Nat) (z x : Rat) : Rat :=
  (1-d.coeff j*z*x)⁻¹

def evaluate (d : BracketData) (z : Rat) (j : Nat) : Nat → Rat → Rat
  | 0, x => x
  | m+1, x => oneStep d j z (evaluate d z (j+1) m x)

theorem step_denominator (d : BracketData) (j : Nat) (z x : Rat)
    (hz : 0≤z ∧ z≤1) (hx : 1≤x ∧ x≤d.cap (j+1)) :
    0<1-d.coeff j*z*x := by
  have hc : 0<d.cap j := by have := d.one_le j; grind
  have hmin := Lean.Grind.Field.eq_inv_of_mul_eq_one (d.endpoint j)
  have hp : 0<1-d.coeff j*d.cap (j+1) := by
    rw [hmin]
    exact Rat.inv_pos.mpr hc
  have h := Rat.mul_le_mul_of_nonneg_right hz.2 (show 0≤x by grind)
  have hu : z*x≤d.cap (j+1) := by grind
  have hh := Rat.mul_le_mul_of_nonneg_left hu (d.nonneg j)
  grind

theorem step_identity (d : BracketData) (j : Nat) (z x : Rat)
    (hz : 0≤z ∧ z≤1) (hx : 1≤x ∧ x≤d.cap (j+1)) :
    (1-d.coeff j*z*x)*oneStep d j z x=1 := by
  unfold oneStep
  apply Rat.mul_inv_cancel
  have h := step_denominator d j z x hz hx
  grind

theorem step_mono (d : BracketData) (j : Nat) (z w x y : Rat)
    (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1) (hzw : z≤w)
    (hx : 1≤x ∧ x≤d.cap (j+1)) (hy : 1≤y ∧ y≤d.cap (j+1)) (hxy : x≤y) :
    oneStep d j z x ≤ oneStep d j w y := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hxy hz.1
  have h₂ := Rat.mul_le_mul_of_nonneg_right hzw (show 0≤y by grind)
  have h₃ : z*x≤w*y := by grind
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (d.nonneg j)
  have hden : 1-d.coeff j*w*y ≤ 1-d.coeff j*z*x := by grind
  have hxid := step_identity d j z x hz hx
  have hyid := step_identity d j w y hw hy
  have hp := step_denominator d j w y hw hy
  have hpos : 0<oneStep d j z x := Rat.inv_pos.mpr (step_denominator d j z x hz hx)
  have h₅ := Rat.mul_le_mul_of_nonneg_right hden (show 0≤oneStep d j z x by grind)
  apply Classical.byContradiction
  intro hbad
  have hbad' : oneStep d j w y < oneStep d j z x := by grind
  have h₆ := Rat.mul_lt_mul_of_pos_left hbad' hp
  grind

theorem step_bounds (d : BracketData) (j : Nat) (z x : Rat)
    (hz : 0≤z ∧ z≤1) (hx : 1≤x ∧ x≤d.cap (j+1)) :
    1≤oneStep d j z x ∧ oneStep d j z x≤d.cap j := by
  have hpos := step_denominator d j z x hz hx
  have hy := step_identity d j z x hz hx
  have hsmall := Rat.mul_nonneg (Rat.mul_nonneg (d.nonneg j) hz.1) (show 0≤x by grind)
  have hmiddle : 1-d.coeff j*z*x ≤ 1 := by grind
  have hnon : 0≤oneStep d j z x := by
    have h : 0<oneStep d j z x := Rat.inv_pos.mpr hpos
    grind
  have ho := Rat.mul_le_mul_of_nonneg_right hmiddle hnon
  have ho₁ := step_mono d j z 1 x (d.cap (j+1)) hz (by grind) hz.2 hx
    ⟨d.one_le _, by grind⟩ hx.2
  have hcap : oneStep d j 1 (d.cap (j+1)) = d.cap j := by
    unfold oneStep
    have h := Lean.Grind.Field.eq_inv_of_mul_eq_one
      (show d.cap j*(1-d.coeff j*d.cap (j+1))=1 by have := d.endpoint j; grind)
    simpa [Rat.mul_one] using h.symm
  rw [hcap] at ho₁
  exact ⟨by grind,ho₁⟩

theorem evaluate_bounds (d : BracketData) (z : Rat) (j m : Nat) (x : Rat)
    (hz : 0≤z ∧ z≤1) (hx : 1≤x ∧ x≤d.cap (j+m)) :
    1≤evaluate d z j m x ∧ evaluate d z j m x≤d.cap j := by
  induction m generalizing j with
  | zero => simpa [evaluate] using hx
  | succ m ih =>
    have hi : 1≤x ∧ x≤d.cap ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact hx
    exact step_bounds d j z _ hz (ih (j+1) hi)

theorem evaluate_mono (d : BracketData) (z w : Rat) (j m : Nat) (x y : Rat)
    (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1) (hzw : z≤w)
    (hx : 1≤x ∧ x≤d.cap (j+m)) (hy : 1≤y ∧ y≤d.cap (j+m)) (hxy : x≤y) :
    evaluate d z j m x≤evaluate d w j m y := by
  induction m generalizing j with
  | zero => exact hxy
  | succ m ih =>
    have hx' : 1≤x ∧ x≤d.cap ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact hx
    have hy' : 1≤y ∧ y≤d.cap ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact hy
    exact step_mono d j z w _ _ hz hw hzw
      (evaluate_bounds d z (j+1) m x hz hx')
      (evaluate_bounds d w (j+1) m y hw hy') (ih (j+1) hx' hy')

theorem fixed_endpoint (d : BracketData) (j m : Nat) :
    evaluate d 1 j m (d.cap (j+m))=d.cap j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [evaluate, show j+(m+1)=(j+1)+m by omega, ih]
    unfold oneStep
    have h := Lean.Grind.Field.eq_inv_of_mul_eq_one
      (show d.cap j*(1-d.coeff j*d.cap (j+1))=1 by have := d.endpoint j; grind)
    simpa [Rat.mul_one] using h.symm

theorem mul_mono_nonnegative (a b c d : Rat)
    (h₁ : a≤b) (h₂ : c≤d) (hc : 0≤c) (hb : 0≤b) : a*c≤b*d := by
  have h₃ := Rat.mul_le_mul_of_nonneg_right h₁ hc
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₂ hb
  grind

theorem certificate_width (d : BracketData) (z : Rat) (j m : Nat) (x y : Rat)
    (hz : 0≤z ∧ z≤1) (hx : 1≤x ∧ x≤d.cap (j+m)) (hy : 1≤y ∧ y≤d.cap (j+m))
    (hxy : x≤y) :
    evaluate d z j m y - evaluate d z j m x ≤
      z^m * (evaluate d 1 j m y - evaluate d 1 j m x) := by
  induction m generalizing j with
  | zero => simp [evaluate]
  | succ m ih =>
    have hx' : 1≤x ∧ x≤d.cap ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact hx
    have hy' : 1≤y ∧ y≤d.cap ((j+1)+m) := by
      rw [show (j+1)+m=j+(m+1) by omega]
      exact hy
    have hw : (0:Rat)≤1 ∧ (1:Rat)≤1 := by grind
    let f := evaluate d z (j+1) m x
    let g := evaluate d z (j+1) m y
    let h := evaluate d 1 (j+1) m x
    let k := evaluate d 1 (j+1) m y
    let F := oneStep d j z f
    let G := oneStep d j z g
    let H := oneStep d j 1 h
    let K := oneStep d j 1 k
    have hf : 1≤f ∧ f≤d.cap (j+1) := evaluate_bounds d z _ _ x hz hx'
    have hg : 1≤g ∧ g≤d.cap (j+1) := evaluate_bounds d z _ _ y hz hy'
    have hh : 1≤h ∧ h≤d.cap (j+1) := evaluate_bounds d 1 _ _ x hw hx'
    have hk : 1≤k ∧ k≤d.cap (j+1) := evaluate_bounds d 1 _ _ y hw hy'
    have F_le_H : F≤H := evaluate_mono d z 1 j (m+1) x x hz hw hz.2 hx hx (by grind)
    have G_le_K : G≤K := evaluate_mono d z 1 j (m+1) y y hz hw hz.2 hy hy (by grind)
    have Fb : 1≤F := (step_bounds d j z f hz hf).1
    have Gb : 1≤G := (step_bounds d j z g hz hg).1
    have Hb : 1≤H := (step_bounds d j 1 h hw hh).1
    have Kb : 1≤K := (step_bounds d j 1 k hw hk).1
    have dw : G-F = (d.coeff j*F*G)*z*(g-f) := by
      have ha := step_width (d.coeff j) z f g F G
        (step_identity d j z f hz hf) (step_identity d j z g hz hg)
      grind
    have dv : K-H = (d.coeff j*H*K)*(k-h) := by
      have ha := step_width (d.coeff j) 1 h k H K
        (step_identity d j 1 h hw hh) (step_identity d j 1 k hw hk)
      grind
    have hp : 0≤d.coeff j*F*G := Rat.mul_nonneg (Rat.mul_nonneg (d.nonneg j)
      (show 0≤F by grind)) (show 0≤G by grind)
    have hp' : 0≤d.coeff j*H*K := Rat.mul_nonneg (Rat.mul_nonneg (d.nonneg j)
      (show 0≤H by grind)) (show 0≤K by grind)
    have hf1 := Rat.mul_le_mul_of_nonneg_left F_le_H (d.nonneg j)
    have hf2 := mul_mono_nonnegative _ _ _ _ hf1 G_le_K (show 0≤G by grind)
      (Rat.mul_nonneg (d.nonneg j) (show 0≤H by grind))
    have hd : g-f≤z^m*(k-h) := ih (j+1) hx' hy'
    have hkh : h≤k := evaluate_mono d 1 1 (j+1) m x y hw hw (by grind) hx' hy' hxy
    have hkm := Rat.mul_nonneg (power_nonnegative z hz.1 m) (show 0≤k-h by grind)
    have hf3 := mul_mono_nonnegative _ _ _ _ (Rat.mul_le_mul_of_nonneg_right hf2 hz.1)
      hd (show 0≤g-f by
        have : f≤g := evaluate_mono d z z (j+1) m x y hz hz (by grind) hx' hy' hxy
        grind) (Rat.mul_nonneg hp' hz.1)
    change G-F≤z^(m+1)*(K-H)
    rw [dw,dv,Rat.pow_succ]
    grind


def ao (n : Nat) : Rat := (2*(n:Rat)+1)/(8*((n:Rat)+1))
def ae (n : Nat) : Rat := (2*(n:Rat)+3)/(8*((n:Rat)+1))
def co (n : Nat) : Rat := 4*((n:Rat)+1)/(2*(n:Rat)+1)

theorem params (n : Nat) :
    0≤ao n ∧ 0≤ae n ∧ 1≤co n ∧ ao n+ae n=1/2 ∧ ao n*co n=1/2 := by
  have hn := Rat.natCast_nonneg (a:=n)
  have h₁ : 0<8*((n:Rat)+1) := by grind
  have h₂ : 0<2*(n:Rat)+1 := by grind
  have ha : 8*((n:Rat)+1)*ao n=2*(n:Rat)+1 := by
    unfold ao
    rw [Rat.mul_comm]
    apply Rat.div_mul_cancel
    grind
  have hb : 8*((n:Rat)+1)*ae n=2*(n:Rat)+3 := by
    unfold ae
    rw [Rat.mul_comm]
    apply Rat.div_mul_cancel
    grind
  have hc : (2*(n:Rat)+1)*co n=4*((n:Rat)+1) := by
    unfold co
    rw [Rat.mul_comm]
    apply Rat.div_mul_cancel
    grind
  have diss₁ : 0≤ao n := by
    apply Classical.byContradiction
    intro h
    have h' := Rat.mul_lt_mul_of_pos_left (show ao n<0 by grind) h₁
    grind
  have diss₂ : 0≤ae n := by
    apply Classical.byContradiction
    intro h
    have h' := Rat.mul_lt_mul_of_pos_left (show ae n<0 by grind) h₁
    grind
  have diss₃ : 1≤co n := by
    apply Classical.byContradiction
    intro h
    have h' := Rat.mul_lt_mul_of_pos_left (show co n<1 by grind) h₂
    grind
  have hsum := coefficients_sum (n:Rat) (ao n) (ae n) hn ha hb
  have hw := congrArg (· * co n) ha
  have hh : (8*((n:Rat)+1))*(ao n*co n-1/2)=0 := by grind
  have hr : ao n*co n=1/2 := by
    rcases Rat.mul_eq_zero.mp hh with h | h <;> grind
  exact ⟨diss₁,diss₂,diss₃,hsum,hr⟩

def agmCoeff (j : Nat) : Rat := if j%2=0 then ao (j/2) else ae (j/2)
def agmCap (j : Nat) : Rat := if j%2=0 then 2 else co (j/2)

theorem even_parameters (n : Nat) : agmCoeff (2*n)=ao n ∧ agmCap (2*n)=2 := by
  have hd : (2*n)/2=n := by omega
  simp [agmCoeff,agmCap,hd]

theorem odd_parameters (n : Nat) : agmCoeff (2*n+1)=ae n ∧ agmCap (2*n+1)=co n := by
  have hd : (2*n+1)/2=n := by omega
  simp [agmCoeff,agmCap,hd]

theorem paired_cap (j : Nat) :
    0≤agmCoeff j ∧ 1≤agmCap j ∧ (1-agmCoeff j*agmCap (j+1))*agmCap j=1 := by
  let n := j/2
  have h : j=2*n ∨ j=2*n+1 := by omega
  have ⟨h₁,h₂,h₃,h₄,h₅⟩ := params n
  have he := even_parameters n
  have ho := odd_parameters n
  have he' := even_parameters (n+1)
  have x := endpoint_limits (ao n) (ae n) (co n) h₄ h₅
  rcases h with h | h
  · rw [h,he.1,he.2,ho.2]
    exact ⟨h₁, by grind, x.1⟩
  · rw [h,ho.1,ho.2,show (2*n+1)+1=2*(n+1) by omega,he'.2]
    exact ⟨h₂,h₃,x.2⟩

def agmData : BracketData where
  coeff := agmCoeff
  cap := agmCap
  nonneg := fun j => (paired_cap j).1
  one_le := fun j => (paired_cap j).2.1
  endpoint := fun j => (paired_cap j).2.2

def oddInv (j : Nat) : Rat := 1/(2*(j:Rat)+1)
def lowerPair (z : Rat) (j m : Nat) : Rat := evaluate agmData z (2*j) (2*m) 1
def upperPair (z : Rat) (j m : Nat) : Rat := evaluate agmData z (2*j) (2*m) 2

theorem actual_upper_endpoint (j m : Nat) : upperPair 1 j m=2 := by
  unfold upperPair
  have h₁ : agmData.cap (2*j+2*m)=2 := by
    rw [show 2*j+2*m=2*(j+m) by omega]
    exact (even_parameters (j+m)).2
  calc
    evaluate agmData 1 (2*j) (2*m) 2 =
      evaluate agmData 1 (2*j) (2*m) (agmData.cap (2*j+2*m)) := by rw [h₁]
    _ = agmData.cap (2*j) := fixed_endpoint _ _ _
    _ = 2 := (even_parameters j).2

theorem pair_defect (j : Nat) (x : Rat) (hx : 1≤x ∧ x≤2) :
    let y := oneStep agmData (2*j) 1 (oneStep agmData (2*j+1) 1 x)
    (ao j+ae j*(2-x))*(2-y)=ae j*(2-x) := by
  let m := oneStep agmData (2*j+1) 1 x
  let y := oneStep agmData (2*j) 1 m
  have hb : (0:Rat)≤1 ∧ (1:Rat)≤1 := by grind
  have hc : agmData.cap (2*j+1+1)=2 := by
    rw [show 2*j+1+1=2*(j+1) by omega]
    exact (even_parameters (j+1)).2
  have hx' : 1≤x ∧ x≤agmData.cap (2*j+1+1) := by rw [hc]; exact hx
  have hm := step_bounds agmData (2*j+1) 1 x hb hx'
  have hs := step_identity agmData (2*j+1) 1 x hb hx'
  have hs' := step_identity agmData (2*j) 1 m hb hm
  change (1-agmCoeff (2*j+1)*1*x)*m=1 at hs
  change (1-agmCoeff (2*j)*1*m)*y=1 at hs'
  rw [(odd_parameters j).1, Rat.mul_one] at hs
  rw [(even_parameters j).1, Rat.mul_one] at hs'
  exact endpoint_pair (ao j) (ae j) x y m (params j).2.2.2.1 hs hs'

theorem odd_identity (j : Nat) : (2*(j:Rat)+1)*oddInv j=1 := by
  have hn := Rat.natCast_nonneg (a:=j)
  unfold oddInv
  rw [Rat.mul_comm]
  apply Rat.div_mul_cancel
  grind

theorem endpoint_harmonic (j m : Nat) :
    (2-lowerPair 1 j m)*((2*(j:Rat)+1)*window oddInv j m)=1 := by
  induction m generalizing j with
  | zero =>
    simp only [lowerPair,evaluate,window]
    have h := odd_identity j
    grind
  | succ m ih =>
    have hn := Rat.natCast_nonneg (a:=j)
    have hw₀ := odd_identity j
    let x := lowerPair 1 (j+1) m
    let y := lowerPair 1 j (m+1)
    have hzero : (0:Rat)≤1 ∧ (1:Rat)≤1 := by grind
    have hx0 : 1≤(1:Rat) ∧ 1≤agmData.cap (2*(j+1)+2*m) :=
      ⟨by grind,agmData.one_le _⟩
    have bounded := evaluate_bounds agmData 1 (2*(j+1)) (2*m) 1 hzero hx0
    have hx : 1≤x ∧ x≤2 := by
      have hp : agmData.cap (2*(j+1))=2 := (even_parameters (j+1)).2
      rw [hp] at bounded
      exact bounded
    have hy : y=oneStep agmData (2*j) 1 (oneStep agmData (2*j+1) 1 x) := by
      unfold y lowerPair
      rw [show 2*(m+1)=(2*m+1)+1 by omega,evaluate,evaluate]
      rw [show 2*j+1+1=2*(j+1) by omega]
      rfl
    have hs := pair_defect j x hx
    change (ao j+ae j*(2-x))*(2-oneStep agmData (2*j) 1
      (oneStep agmData (2*j+1) 1 x))=ae j*(2-x) at hs
    rw [← hy] at hs
    have wi := ih (j+1)
    have hj : ((j+1:Nat):Rat)=(j:Rat)+1 := by simp
    rw [hj] at wi
    let w := (2*(j:Rat)+3)*window oddInv (j+1) m
    let v := (2*(j:Rat)+1)*window oddInv j (m+1)
    change (2-y)*v=1
    have hwi : (2-x)*w=1 := by
      have h : 2*((j:Rat)+1)+1=2*(j:Rat)+3 := by grind
      rw [h] at wi
      exact wi
    have ha : 8*((j:Rat)+1)*ao j=2*(j:Rat)+1 := by
      unfold ao
      rw [Rat.mul_comm]
      apply Rat.div_mul_cancel
      grind
    have hb : 8*((j:Rat)+1)*ae j=2*(j:Rat)+3 := by
      unfold ae
      rw [Rat.mul_comm]
      apply Rat.div_mul_cancel
      grind
    have hv : v=1+(2*(j:Rat)+1)*window oddInv (j+1) m := by
      unfold v
      rw [window]
      grind
    have h_bpos : ae j≠0 := by grind
    have hw : (ao j+ae j*(2-x))*w=ae j*v := by
      have h_product : ao j*(2*(j:Rat)+3)=ae j*(2*(j:Rat)+1) := by
        have h_a := congrArg (· * ae j) ha
        have h_b := congrArg (· * ao j) hb
        grind
      have h2 := congrArg (· * window oddInv (j+1) m) h_product
      unfold w
      grind
    have hsw := congrArg (· * w) hs
    have hws := congrArg (· * (2-y)) hw
    have hfinal : ae j*((2-y)*v-1)=0 := by grind
    rcases Rat.mul_eq_zero.mp hfinal with h | h
    · contradiction
    · grind


theorem odd_inv_positive (j : Nat) : 0<oddInv j := by
  have hn := Rat.natCast_nonneg (a:=j)
  unfold oddInv
  rw [Lean.Grind.Field.div_eq_mul_inv,Rat.one_mul]
  apply Rat.inv_pos.mpr
  grind

theorem odd_window_positive (j m : Nat) : 0<window oddInv j m := by
  induction m generalizing j with
  | zero => exact odd_inv_positive j
  | succ m ih =>
    rw [window]
    have h := odd_inv_positive j
    have hh := ih (j+1)
    grind

theorem certified_rational_width (z : Rat) (m : Nat) (hz : 0≤z ∧ z≤1) :
    let l := lowerPair z 0 m
    let u := upperPair z 0 m
    l≤u ∧ (u-l)*window oddInv 0 m≤z^(2*m) := by
  have hcap : agmData.cap (2*0+2*m)=2 := by
    rw [show 2*0+2*m=2*m by omega]
    exact (even_parameters m).2
  have hx : (1:Rat)≤1 ∧ (1:Rat)≤agmData.cap (2*0+2*m) := by rw [hcap]; grind
  have hy : (1:Rat)≤2 ∧ (2:Rat)≤agmData.cap (2*0+2*m) := by rw [hcap]; grind
  have hxy : (1:Rat)≤2 := by grind
  have hmono := evaluate_mono agmData z z (2*0) (2*m) 1 2 hz hz (by grind) hx hy hxy
  have h := certificate_width agmData z (2*0) (2*m) 1 2 hz hx hy hxy
  change upperPair z 0 m-lowerPair z 0 m≤z^(2*m)*(upperPair 1 0 m-lowerPair 1 0 m) at h
  rw [actual_upper_endpoint] at h
  have hp := Rat.mul_le_mul_of_nonneg_right h (show 0≤window oddInv 0 m by
    have h := odd_window_positive 0 m
    grind)
  have he := endpoint_harmonic 0 m
  have he' : (2-lowerPair 1 0 m)*window oddInv 0 m=1 := by
    have hcoef : 2*((0:Nat):Rat)+1=1 := by grind
    rw [hcoef,Rat.one_mul] at he
    exact he
  refine ⟨hmono,?_⟩
  rw [Rat.mul_assoc,he',Rat.mul_one] at hp
  exact hp

theorem chain_value (d : BracketData) (z : Rat) (r : Nat → Rat)
    (hr : ∀ n, r n = oneStep d n z (r (n+1))) (j m : Nat) :
    evaluate d z j m (r (j+m))=r j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [evaluate,show j+(m+1)=(j+1)+m by omega,ih,←hr]

theorem certified_chain_bracket (z : Rat) (r : Nat → Rat) (m : Nat) (hz : 0≤z ∧ z≤1)
    (hrb : ∀ n, 1≤r n ∧ r n≤agmData.cap n)
    (hre : ∀ n, r n = oneStep agmData n z (r (n+1))) :
    lowerPair z 0 m ≤ r 0 ∧ r 0 ≤ upperPair z 0 m := by
  have hcap : agmData.cap (2*0+2*m)=2 := by
    rw [show 2*0+2*m=2*m by omega]
    exact (even_parameters m).2
  have hx : (1:Rat)≤1 ∧ (1:Rat)≤agmData.cap (2*0+2*m) := by rw [hcap]; grind
  have hy : (1:Rat)≤2 ∧ (2:Rat)≤agmData.cap (2*0+2*m) := by rw [hcap]; grind
  have hr' : r (2*0+2*m) ≤ 2 := by rw [←hcap]; exact (hrb _).2
  have hl := evaluate_mono agmData z z (2*0) (2*m) 1 (r (2*0+2*m))
    hz hz (by grind) hx (hrb _) (hrb _).1
  have hh := evaluate_mono agmData z z (2*0) (2*m) (r (2*0+2*m)) 2
    hz hz (by grind) (hrb _) hy hr'
  rw [chain_value agmData z r hre] at hl hh
  exact ⟨hl,hh⟩


theorem certified_endpoint_equality (m : Nat) :
    (upperPair 1 0 m-lowerPair 1 0 m)*window oddInv 0 m=1 := by
  rw [actual_upper_endpoint]
  have he := endpoint_harmonic 0 m
  have hcoef : 2*((0:Nat):Rat)+1=1 := by grind
  rw [hcoef,Rat.one_mul] at he
  exact he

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
#print axioms AGMCF.step_denominator
#print axioms AGMCF.step_identity
#print axioms AGMCF.step_mono
#print axioms AGMCF.step_bounds
#print axioms AGMCF.evaluate_bounds
#print axioms AGMCF.evaluate_mono
#print axioms AGMCF.fixed_endpoint
#print axioms AGMCF.mul_mono_nonnegative
#print axioms AGMCF.certificate_width
#print axioms AGMCF.params
#print axioms AGMCF.even_parameters
#print axioms AGMCF.odd_parameters
#print axioms AGMCF.paired_cap
#print axioms AGMCF.actual_upper_endpoint
#print axioms AGMCF.pair_defect
#print axioms AGMCF.endpoint_harmonic
#print axioms AGMCF.odd_inv_positive
#print axioms AGMCF.odd_window_positive
#print axioms AGMCF.certified_rational_width
#print axioms AGMCF.chain_value
#print axioms AGMCF.certified_chain_bracket

#print axioms AGMCF.certified_endpoint_equality
