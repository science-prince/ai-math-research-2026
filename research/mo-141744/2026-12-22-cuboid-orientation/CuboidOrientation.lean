import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace CuboidOrientation

theorem shell_identity (X d e f D E F : ℤ)
    (hd : d*D=X^2) (he : e*E=X^2) (hf : f*F=X^2)
    (hp : (D-d)^2+(E-e)^2=(F-f)^2) :
    D^2+E^2-F^2 = 2*X^2-(d^2+e^2-f^2) := by
  nlinarith only [hp, hd, he, hf]

theorem shell_bounds (X d e f : ℤ) (hf : 0 < f) (he : f < e)
    (hd : e ≤ d) (hx : d < X) :
    0 < 2*X^2-(d^2+e^2-f^2) ∧ 2*X^2-(d^2+e^2-f^2) < 2*X^2 := by
  have he0 : 0 < e := lt_trans hf he
  have hd0 : 0 < d := he0.trans_le hd
  have hXd := mul_pos (show 0 < X-d by omega) (show 0 < X+d by omega)
  have hXe := mul_pos (show 0 < X-e by omega) (show 0 < X+e by omega)
  have hef := mul_pos (show 0 < e-f by omega) (show 0 < e+f by omega)
  exact ⟨by nlinarith only [hXd,hXe,sq_nonneg f],
    by nlinarith only [hef, sq_nonneg d]⟩

theorem common_complement_square_lt (X d e f K D E F : ℤ)
    (hk : 0 < K) (hf : 0 < f) (he : f < e) (hd : e ≤ d) (hx : d < X)
    (hdD : d*(K*D)=X^2) (heE : e*(K*E)=X^2) (hfF : f*(K*F)=X^2)
    (hp : (K*D-d)^2+(K*E-e)^2=(K*F-f)^2) :
    K^2 < 2*X^2 := by
  have h := shell_identity X d e f (K*D) (K*E) (K*F) hdD heE hfF hp
  have h' : K^2*(D^2+E^2-F^2)=2*X^2-(d^2+e^2-f^2) := by
    convert h using 1 <;> ring
  obtain ⟨ht, ht'⟩ := shell_bounds X d e f hf he hd hx
  have hp' : 0 < D^2+E^2-F^2 := by
    by_contra! hc
    have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg K) hc
    rw [h'] at hz
    omega
  have hb := mul_nonneg (sq_nonneg K)
    (show 0 ≤ D^2+E^2-F^2-1 by omega)
  nlinarith only [h', ht', hb]

theorem prime_free_ratio (P Q : ℤ) (hp : 0 < P)
    (h : (P^2)^2 < 2*(P*Q)^2) : P^2 < 2*Q^2 := by
  by_contra! hc
  have hmul := mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hc)
  nlinarith only [hmul,h]

theorem small_complement_ratio (P Q m K : ℤ) (hm : 0 < m) (hp : 0 < P)
    (heq : m*K = P^2) (h : K^2 < 2*(P*Q)^2) :
    P^2 < 2*m^2*Q^2 := by
  by_contra! hc
  have h0 := mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hc)
  have h1 := mul_pos (show 0 < m^2 by positivity) (sub_pos.mpr h)
  have h2 : (m*K)^2 = (P^2)^2 := by rw [heq]
  nlinarith only [h0,h1,h2]

theorem large_gap_ratio (P Q m K h : ℤ) (hm : 0 < m) (hp : 0 < P) (hq : 0 < Q)
    (hh : 0 < h) (heq : m*K = P^2) (hlarge : K*h < P*Q) :
    P^2 < m^2*Q^2 := by
  have h1 := mul_pos hm (sub_pos.mpr hlarge)
  have h2 := mul_nonneg (sq_nonneg P) (show 0 ≤ h-1 by omega)
  have h3 := congrArg (fun x : ℤ => x*h) heq
  have h4 : P < m*Q := by
    by_contra! hc
    have hz := mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hc)
    nlinarith only [h1,h2,h3,hz]
  have hz := mul_pos (sub_pos.mpr h4) (show 0 < m*Q+P by positivity)
  nlinarith only [hz]

theorem ratio_gap (a x y dx dy hx hy : ℝ)
    (ha : 0 < a) (hx0 : 0 < x) (hxy : x < y)
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : 0 < hx) (hhy : 0 < hy)
    (ehx : hx^2=a^2+x^2) (ehy : hy^2=a^2+y^2)
    (edx : dx*(hx+x)=a^2) (edy : dy*(hy+y)=a^2) :
    dx*x < dy*y := by
  have hY : 0 < y := hx0.trans hxy
  have hpos : 0 < a^2 * (y^2-x^2) := by
    apply mul_pos (by positivity)
    nlinarith only [mul_pos (sub_pos.mpr hxy) (by positivity : 0<x+y)]
  have hs : (x*hy)^2 < (y*hx)^2 := by
    have h1 := congrArg (fun z : ℝ => x^2*z) ehy
    have h2 := congrArg (fun z : ℝ => y^2*z) ehx
    nlinarith only [h1,h2,hpos]
  have hl : x*hy < y*hx := by
    by_contra! hc
    have he := mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ x*hy+y*hx)
    nlinarith only [he,hs]
  have h1 := mul_pos (mul_pos hdx hdy) (sub_pos.mpr hl)
  have h2 := congrArg (fun z : ℝ => dx*x*z) edy
  have h3 := congrArg (fun z : ℝ => dy*y*z) edx
  by_contra! hc
  have h4 := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hc)
  nlinarith only [h1,h2,h3,h4]

theorem ratio_thirteen_eight (r s : ℝ) (hs : 0 < s)
    (hr : s ≤ r) (h : 8*r ≤ 13*s) :
    4*(r+s)^2 < 17*r*s := by
  have h1 := mul_nonneg (show 0 ≤ 13*s-8*r by linarith)
    (show 0 ≤ 8*(r-s)+3*s by linarith)
  have h2 : 0 < s^2 := by positivity
  nlinarith only [h1,h2]

theorem ratio_large_odd (r s : ℝ) (hs : 0 < s)
    (hr : s ≤ r) (h : 4*r < 57*s) :
    (r+s)^2 < 17*r*s := by
  by_cases he : 4*s ≤ 3*r
  · have h1 := mul_pos (show 0 < 57*s-4*r by linarith) hs
    have h2 := mul_nonneg (show 0 ≤ 3*r-4*s by linarith) (le_of_lt hs)
    nlinarith only [h1,h2]
  · have h1 := mul_pos (show 0 < 4*s-3*r by linarith) hs
    have h2 := mul_nonneg (show 0 ≤ r-s by linarith) (le_of_lt hs)
    nlinarith only [h1,h2]

theorem tenth_bound (P Q m r s c : ℝ) (hp : 0 < P) (hq : 0 < Q) (hm : 0 < m)
    (hs : 0 < s) (hr : s ≤ r) (hc : 0 < c)
    (h : P^2 < 2*m^2*Q^2) (hmrs : m^2 ≤ c*(r+s)) :
    P^10 < 4*c^2*(r+s)^2*Q^4 * P^6 := by
  have hr0 : 0 < r := hs.trans_le hr
  have h0 := mul_pos (sub_pos.mpr h) (show 0 < 2*m^2*Q^2+P^2 by positivity)
  have h1 := mul_nonneg (sub_nonneg.mpr hmrs) (show 0 ≤ c*(r+s)+m^2 by positivity)
  have h2 := mul_nonneg (show 0 ≤ 4*Q^4 by positivity) h1
  have h3 : P^4 < 4*c^2*(r+s)^2*Q^4 := by nlinarith only [h0,h2]
  have h4 := mul_pos (sub_pos.mpr h3) (show 0 < P^6 by positivity)
  nlinarith only [h4]

theorem strong_balanced_bound (P Q m r s c : ℝ) (hp : 0 < P) (hq : 0 < Q) (hm : 0 < m)
    (hs : 0 < s) (hr : s ≤ r) (hc : 0 < c) (hrs : r*s ≤ Q^2)
    (h : P^2 < 2*m^2*Q^2) (hmrs : m^2 ≤ c*(r+s)) (hrat : 8*r ≤ 13*s) :
    P^10 < 17*c^2*(P*Q)^6 := by
  have h1 := tenth_bound P Q m r s c hp hq hm hs hr hc h hmrs
  have h2 := mul_pos (sub_pos.mpr (ratio_thirteen_eight r s hs hr hrat))
    (show 0 < c^2*Q^4*P^6 by positivity)
  have h3 := mul_nonneg (sub_nonneg.mpr hrs)
    (show 0 ≤ 17*c^2*Q^4*P^6 by positivity)
  nlinarith only [h1,h2,h3]

theorem broader_odd_bound (P Q m r s : ℝ) (hp : 0 < P) (hq : 0 < Q) (hm : 0 < m)
    (hs : 0 < s) (hr : s ≤ r) (hrs : r*s ≤ Q^2)
    (h : P^2 < 2*m^2*Q^2) (hmrs : m^2 ≤ r+s) (hrat : 4*r < 57*s) :
    P^10 < 68*(P*Q)^6 := by
  have h1 := tenth_bound P Q m r s 1 hp hq hm hs hr (by norm_num) h (by simpa using hmrs)
  have h2 := mul_pos (sub_pos.mpr (ratio_large_odd r s hs hr hrat))
    (show 0 < 4*Q^4*P^6 by positivity)
  have h3 := mul_nonneg (sub_nonneg.mpr hrs)
    (show 0 ≤ 68*Q^4*P^6 by positivity)
  nlinarith only [h1,h2,h3]

theorem odd_leg_prime_collapse (p i r s : ℕ) (hp : p.Prime) (hpodd : p ≠ 2)
    (hi : 0 < i) (hrs : s < r) (hc : r.Coprime s)
    (h : p^(2*i) ∣ (r+s)*(r-s)) : p^(2*i) ≤ r+s := by
  have hnot : ¬p ∣ 2 := by
    intro hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
    · exact hp.ne_one h1
    · exact hpodd h2
  have hex : ¬(p ∣ r+s ∧ p ∣ r-s) := by
    rintro ⟨h1,h2⟩
    have h3 : p ∣ 2*r := by
      convert Nat.dvd_add h1 h2 using 1 <;> omega
    have h4 : p ∣ 2*s := by
      convert Nat.dvd_sub h1 h2 using 1 <;> omega
    have h5 := (hp.dvd_mul.mp h3).resolve_left hnot
    have h6 := (hp.dvd_mul.mp h4).resolve_left hnot
    exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd h5 h6)
  by_cases he : p ∣ r+s
  · have h2 := (hp.coprime_iff_not_dvd.mpr (fun h2 => hex ⟨he,h2⟩)).pow_left (2*i)
    exact Nat.le_of_dvd (by omega) (h2.dvd_of_dvd_mul_right h)
  · have h2 := (hp.coprime_iff_not_dvd.mpr he).pow_left (2*i)
    exact (Nat.le_of_dvd (by omega) (h2.dvd_of_dvd_mul_left h)).trans (by omega)

theorem twice_leg_two_case (i r s : ℕ) (hi : 0 < i) (hrs : s < r)
    (hc : r.Coprime s) (h : 2^(2*i) ∣ (r+s)*(r-s)) :
    2^(2*i) ≤ 2*(r+s) := by
  have hd2 : 2 ∣ (r+s)*(r-s) := by
    have haux : (2:ℕ)^1 ∣ 2^(2*i) := Nat.pow_dvd_pow 2 (by omega)
    exact (by simpa using haux.trans h)
  have hpar : r % 2 = s % 2 := by
    have hsplit := Nat.prime_two.dvd_mul.mp hd2
    simp only [Nat.dvd_iff_mod_eq_zero] at hsplit
    omega
  have hs : s % 2 = 1 := by
    have hd := Nat.dvd_gcd (m := r) (n := s) (k := 2)
    by_contra! hn
    have h1 : 2 ∣ r := by simp only [Nat.dvd_iff_mod_eq_zero]; omega
    have h2 : 2 ∣ s := by simp only [Nat.dvd_iff_mod_eq_zero]; omega
    exact Nat.prime_two.not_dvd_one (by simpa only [hc.gcd_eq_one] using hd h1 h2)
  have hr : r % 2 = 1 := hpar.trans hs
  have hpow : 2^(2*i) = 2 * 2^(2*i-1) := by
    rw [← pow_succ']
    congr 1
    omega
  rcases (show (r+s)%4=2 ∨ (r-s)%4=2 by omega) with he | he
  · have hna : ¬2 ∣ (r+s)/2 := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      omega
    have h2 : 2 * ((r+s)/2) = r+s := by omega
    have h3 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < (2:ℕ))).mp
      (show 2 * 2^(2*i-1) ∣ 2 * (((r+s)/2)*(r-s)) by rwa [← mul_assoc, h2, ← hpow])
    have h4 := (Nat.prime_two.coprime_iff_not_dvd.mpr hna).pow_left (2*i-1)
    have h5 := Nat.le_of_dvd (by omega : 0 < r-s) (h4.dvd_of_dvd_mul_left h3)
    rw [hpow]
    omega
  · have hna : ¬2 ∣ (r-s)/2 := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      omega
    have h2 : 2 * ((r-s)/2) = r-s := by omega
    have h3 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < (2:ℕ))).mp
      (show 2 * 2^(2*i-1) ∣ 2 * ((r+s)*((r-s)/2)) by
        rw [mul_left_comm, h2, ← hpow]; exact h)
    have h4 := (Nat.prime_two.coprime_iff_not_dvd.mpr hna).pow_left (2*i-1)
    have h5 := Nat.le_of_dvd (by omega : 0 < r+s) (h4.dvd_of_dvd_mul_right h3)
    rw [hpow]
    omega

theorem aspect_short (b c z r s : ℝ) (hb : 0 < b) (hbc : b ≤ c)
    (hz : 0 < z) (hs : 0 < s) (hr : s ≤ r) (hp : b^2+c^2=z^2)
    (hgap : r*c < s*z) : 8*r ≤ 13*s := by
  have hc := hb.trans_le hbc
  have h1 := mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ b+c by positivity)
  have h2 : 8*z < 13*c := by
    by_contra! hn
    have hx := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 8*z+13*c by positivity)
    nlinarith only [hx,h1,hp,sq_pos_of_pos hc]
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) hc
  have hg := mul_pos (sub_pos.mpr h2) hs
  linarith only [hh,hg,hgap]

theorem aspect_broad (b c z r s : ℝ) (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) (hs : 0 < s)
    (hbc : c ≤ 14*b) (hp : b^2+c^2=z^2) (hgap : r*b < s*z) : 4*r < 57*s := by
  have h1 := mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ 14*b+c by positivity)
  have h2 : 4*z < 57*b := by
    by_contra! hn
    have hx := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 4*z+57*b by positivity)
    nlinarith only [hx,h1,hp,sq_pos_of_pos hb]
  by_contra! hn
  have hh := mul_nonneg (sub_nonneg.mpr hn) (le_of_lt hb)
  have hg := mul_pos (sub_pos.mpr h2) hs
  linarith only [hh,hg,hgap]

theorem aspect_near (b c z r s : ℝ) (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) (hs : 0 < s)
    (hbc : 4*c ≤ 5*b) (hp : b^2+c^2=z^2) (hgap : r*b < s*z) : 8*r ≤ 13*s := by
  have h1 := mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ 5*b+4*c by positivity)
  have h2 : 8*z < 13*b := by
    by_contra! hn
    have hx := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 8*z+13*b by positivity)
    nlinarith only [hx,h1,hp,sq_pos_of_pos hb]
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) hb
  have hg := mul_pos (sub_pos.mpr h2) hs
  linarith only [hh,hg,hgap]

theorem hypotenuse_prime_only_orientations (a b c z p : ℕ)
    (hp : p.Prime) (ha : p ∣ a) (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (h : b^2+c^2=z^2) :
    ¬(p ∣ b ∧ p ∣ c) ∧ ¬(p ∣ b ∧ p ∣ z) ∧ ¬(p ∣ c ∧ p ∣ z) := by
  have no_pair : ¬(p ∣ b ∧ p ∣ c) := by
    rintro ⟨hb,hc⟩
    have hz := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
    rw [hg] at hz
    exact hp.not_dvd_one hz
  have b_only : ¬(p ∣ b ∧ p ∣ z) := by
    rintro ⟨hb,hz⟩
    have hs := Nat.dvd_sub (dvd_pow hz (by decide : 2 ≠ 0)) (dvd_pow hb (by decide : 2 ≠ 0))
    have he : z^2 - b^2 = c^2 := by omega
    rw [he] at hs
    exact no_pair ⟨hb, hp.dvd_of_dvd_pow hs⟩
  have c_only : ¬(p ∣ c ∧ p ∣ z) := by
    rintro ⟨hc,hz⟩
    have hs := Nat.dvd_sub (dvd_pow hz (by decide : 2 ≠ 0)) (dvd_pow hc (by decide : 2 ≠ 0))
    have he : z^2 - c^2 = b^2 := by omega
    rw [he] at hs
    exact no_pair ⟨hp.dvd_of_dvd_pow hs,hc⟩
  exact ⟨no_pair,b_only,c_only⟩

theorem scaled_leg_congruence (m v x y f g : ℤ) (hv : m ∣ v)
    (hx : m^2 ∣ x+f) (hy : m^2 ∣ y+g) (h : v^2+x^2=y^2) :
    m^2 ∣ f^2-g^2 := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  refine ⟨c*(y-g)-b*(x-f)-a^2, ?_⟩
  have h1 := congrArg (fun z : ℤ => z*(y-g)) hc
  have h2 := congrArg (fun z : ℤ => z*(x-f)) hb
  have h3 := congrArg (fun z : ℤ => z^2) ha
  nlinarith only [h1,h2,h3,h]

theorem scaled_hypotenuse_congruence (m v x y f g : ℤ) (hv : m ∣ v)
    (hx : m^2 ∣ x+f) (hy : m^2 ∣ y+g) (h : x^2+y^2=v^2) :
    m^2 ∣ f^2+g^2 := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hx
  obtain ⟨c,hc⟩ := hy
  refine ⟨a^2-b*(x-f)-c*(y-g), ?_⟩
  have h1 := congrArg (fun z : ℤ => z*(y-g)) hc
  have h2 := congrArg (fun z : ℤ => z*(x-f)) hb
  have h3 := congrArg (fun z : ℤ => z^2) ha
  nlinarith only [h1,h2,h3,h]

theorem gcd_reduced_leg_congruence (p i g r s : ℕ) (hp : p.Prime) (hpg : ¬p ∣ g)
    (hrs : s < r) (h : p^(2*i) ∣ (g*r)^2-(g*s)^2) :
    p^(2*i) ∣ (r+s)*(r-s) := by
  have he : (g*r)^2-(g*s)^2=g^2*((r+s)*(r-s)) := by
    have hh1 : (g*r)^2=g^2*r^2 := by ring
    have hh2 : (g*s)^2=g^2*s^2 := by ring
    rw [hh1,hh2,← Nat.mul_sub_left_distrib]
    congr 1
    rw [mul_comm (r+s), Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
    have hm : s*r ≤ r*r := Nat.mul_le_mul_right r (Nat.le_of_lt hrs)
    have hn : s*s ≤ r*s := Nat.mul_le_mul_right s (Nat.le_of_lt hrs)
    rw [mul_comm s r] at hm ⊢
    simp only [pow_two]
    omega
  rw [he] at h
  have hc := ((hp.coprime_iff_not_dvd.mpr hpg).pow_left (2*i)).pow_right 2
  exact hc.dvd_of_dvd_mul_left h

theorem source_factor_four_compared (P Q : ℝ) (hp : 0 < P) (hq : 9≤Q)
    (h : P^4 < 17*Q^6) : 2*P^2 < Q^4 := by
  have hz : 0 < Q := by linarith
  have hQ : 68 < Q^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ Q-9 by linarith) (show 0 ≤ Q+9 by linarith)]
  have h2 := mul_pos (sub_pos.mpr hQ) (show 0 < Q^6 by positivity)
  have h3 : (2*P^2)^2 < (Q^4)^2 := by nlinarith only [h,h2]
  by_contra! hc
  have hy := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2*P^2+Q^4 by positivity)
  nlinarith only [h3,hy]

theorem source_normalized_pair (a t h α X d D : ℤ)
    (ha : 0 < a) (ht : 0 < t) (hh : 0 < h) (hα : 0 < α)
    (he : h^2=a^2+t^2) (hX : a=α*X)
    (hd : h-t=α*d) (hD : h+t=α*D) :
    0 < d ∧ d < X ∧ d*D=X^2 ∧ α*(D-d)=2*t := by
  have he1 : t < h := by
    by_contra! ht'
    have h1 := mul_nonneg (sub_nonneg.mpr ht') (by positivity : 0 ≤ t+h)
    nlinarith only [h1,he,show 0 < a^2 by positivity]
  have hd0 : 0 < d := by
    by_contra! hh0
    have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) hh0
    linarith only [h1,hd,he1]
  have h2 := congrArg (fun z : ℤ => z*(h+t)) hd
  have h3 := congrArg (fun z : ℤ => α*d*z) hD
  have h4 := congrArg (fun z : ℤ => z^2) hX
  have hdD : d*D=X^2 := by
    apply mul_left_cancel₀ (show α^2 ≠ 0 by positivity)
    nlinarith only [h2,h3,h4,he]
  have hdD' : d < D := by
    by_contra! h5
    have h6 := mul_nonneg (le_of_lt hα) (sub_nonneg.mpr h5)
    linarith only [h6,hd,hD,ht]
  have hXp : 0 < X := by
    by_contra! h5
    have h6 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) h5
    linarith only [h6,hX,ha]
  have hdX : d < X := by
    by_contra! h5
    have h6 := mul_pos hd0 (sub_pos.mpr hdD')
    have h7 := mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ d+X by positivity)
    nlinarith only [h6,h7,hdD]
  exact ⟨hd0,hdX,hdD,by linarith only [hd,hD]⟩

theorem shell_bound_no_p (P Q d e f D E F : ℤ)
    (hP : 0 < P) (hf : 0 < f) (he : f < e) (hd : e ≤ d) (hx : d < P*Q)
    (hdD : d*D=Q^2) (heE : e*E=Q^2) (hfF : f*F=Q^2)
    (hp : (P^2*D-d)^2+(P^2*E-e)^2=(P^2*F-f)^2) :
    P^2 < 2*Q^2 := by
  apply prime_free_ratio P Q hP
  apply common_complement_square_lt (P*Q) d e f (P^2) D E F (by positivity) hf he hd hx
  · calc d*(P^2*D) = P^2*(d*D) := by ring
         _ = (P*Q)^2 := by rw [hdD]; ring
  · calc e*(P^2*E) = P^2*(e*E) := by ring
         _ = (P*Q)^2 := by rw [heE]; ring
  · calc f*(P^2*F) = P^2*(f*F) := by ring
         _ = (P*Q)^2 := by rw [hfF]; ring
  · exact hp

theorem shell_bound_with_m (P Q m K d e f D E F : ℤ)
    (hm : 0 < m) (hP : 0 < P) (hk : 0 < K) (hK : m*K=P^2)
    (hf : 0 < f) (he : f < e) (hd : e ≤ d) (hx : d < P*Q)
    (hdD : d*(K*D)=(P*Q)^2) (heE : e*(K*E)=(P*Q)^2) (hfF : f*(K*F)=(P*Q)^2)
    (hp : (K*D-d)^2+(K*E-e)^2=(K*F-f)^2) :
    P^2 < 2*m^2*Q^2 := by
  apply small_complement_ratio P Q m K hm hP hK
  exact common_complement_square_lt (P*Q) d e f K D E F hk hf he hd hx hdD heE hfF hp

end CuboidOrientation
#print axioms CuboidOrientation.shell_identity
#print axioms CuboidOrientation.shell_bounds
#print axioms CuboidOrientation.common_complement_square_lt
#print axioms CuboidOrientation.prime_free_ratio
#print axioms CuboidOrientation.small_complement_ratio
#print axioms CuboidOrientation.large_gap_ratio
#print axioms CuboidOrientation.ratio_gap
#print axioms CuboidOrientation.ratio_thirteen_eight
#print axioms CuboidOrientation.ratio_large_odd
#print axioms CuboidOrientation.tenth_bound
#print axioms CuboidOrientation.strong_balanced_bound
#print axioms CuboidOrientation.broader_odd_bound
#print axioms CuboidOrientation.odd_leg_prime_collapse
#print axioms CuboidOrientation.twice_leg_two_case
#print axioms CuboidOrientation.aspect_short
#print axioms CuboidOrientation.aspect_broad
#print axioms CuboidOrientation.aspect_near
#print axioms CuboidOrientation.hypotenuse_prime_only_orientations
#print axioms CuboidOrientation.scaled_leg_congruence
#print axioms CuboidOrientation.scaled_hypotenuse_congruence
#print axioms CuboidOrientation.gcd_reduced_leg_congruence
#print axioms CuboidOrientation.source_factor_four_compared
#print axioms CuboidOrientation.source_normalized_pair
#print axioms CuboidOrientation.shell_bound_no_p
#print axioms CuboidOrientation.shell_bound_with_m
