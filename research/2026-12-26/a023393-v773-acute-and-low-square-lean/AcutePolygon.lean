import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
set_option maxErrors 14

namespace A023393AffineEnvelope

theorem interval_endpoint_affine {f : ℝ → ℝ} {a b m k x : ℝ}
    (h : ConcaveOn ℝ (Icc a b) f)
    (hx : x ∈ Icc a b)
    (hl : m*a+k ≤ f a) (hu : m*b+k ≤ f b) :
    m*x+k ≤ f x := by
  have ab : a ≤ b := hx.1.trans hx.2
  rcases ab.eq_or_lt with e | g
  · have p : x = a := le_antisymm (hx.2.trans_eq e.symm) hx.1
    simpa only [p] using hl
  · let u : ℝ := (b-x)/(b-a)
    let v : ℝ := (x-a)/(b-a)
    have d : 0 < b-a := sub_pos.mpr g
    have up : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) d.le
    have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) d.le
    have s : u+v=1 := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have z : u*a + v*b = x := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have H := h.2 (show a ∈ Icc a b from ⟨le_rfl,ab⟩) (show b ∈ Icc a b from ⟨ab,le_rfl⟩) up vp s
    simp only [smul_eq_mul,z] at H
    have numer : u*(m*a+k)+v*(m*b+k) = m*x+k := by
      calc
        _ = m*(u*a+v*b)+k*(u+v) := by ring
        _ = _ := by rw [z,s,mul_one]
    rw [←numer]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl up)
      (mul_le_mul_of_nonneg_left hu vp)).trans H

def clipLo (a d s : ℝ) : ℝ := max a (s-d)
def clipMid (a b c d s : ℝ) : ℝ :=
  max (clipLo a d s) (min b (s-c))
def clipBottom (c s p : ℝ) : ℝ := max c (s-p)

theorem clip_polygon_endpoint_affine {f : ℝ → ℝ → ℝ}
    {a b c d s x y A B C : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (hs : s≤x+y)
    (htop : ConcaveOn ℝ (Icc (clipLo a d s) b) (fun p => f p d))
    (hdiag : ConcaveOn ℝ (Icc (clipLo a d s) (min b (s-c)))
      (fun p => f p (s-p)))
    (hflat : ConcaveOn ℝ (Icc (max (clipLo a d s) (s-c)) b) (fun p => f p c))
    (hvert : ∀ p ∈ Icc (clipLo a d s) b,
      ConcaveOn ℝ (Icc (clipBottom c s p) d) (f p))
    (hTopL : A*(clipLo a d s)+B*d+C≤f (clipLo a d s) d)
    (hTopR : A*b+B*d+C≤f b d)
    (hBotL : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤ f (clipLo a d s) (clipBottom c s (clipLo a d s)))
    (hBotM : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤ f (clipMid a b c d s) (clipBottom c s (clipMid a b c d s)))
    (hBotR : A*b+B*(clipBottom c s b)+C≤f b (clipBottom c s b)) :
    A*x+B*y+C≤f x y := by
  let L := clipLo a d s
  let M := clipMid a b c d s
  have hL : L≤x := max_le hx.1 (by linarith only [hs,hy.2])
  have hY : clipBottom c s x≤y := max_le hy.1 (by linarith only [hs])
  have htopX : A*x+B*d+C≤f x d := by
    have hT := interval_endpoint_affine htop (x:=x) (m:=A) (k:=B*d+C)
      ⟨hL,hx.2⟩ (by linarith only [hTopL]) (by linarith only [hTopR])
    linarith only [hT]
  have hbottomX : A*x+B*(clipBottom c s x)+C≤f x (clipBottom c s x) := by
    by_cases hxc : x≤s-c
    · have hu : x≤min b (s-c) := le_min hx.2 hxc
      have hM : M=min b (s-c) := max_eq_right (hL.trans hu)
      have hb (p : ℝ) (h : p≤s-c) : clipBottom c s p=s-p :=
        max_eq_right (by linarith only [h])
      have H₁ := hBotL
      change A*L+B*clipBottom c s L+C≤f L (clipBottom c s L) at H₁
      rw [hb L (hL.trans hxc)] at H₁
      have H₂ := hBotM
      change A*M+B*clipBottom c s M+C≤f M (clipBottom c s M) at H₂
      rw [hM,hb (min b (s-c)) (min_le_right _ _)] at H₂
      have Z := interval_endpoint_affine hdiag (x:=x) (m:=A-B) (k:=B*s+C)
        ⟨hL,hu⟩ (by change (A-B)*L+(B*s+C)≤f L (s-L); nlinarith only [H₁])
        (by nlinarith only [H₂])
      rw [hb x hxc]
      nlinarith only [Z]
    · have hsx : s-c≤x := (lt_of_not_ge hxc).le
      have hm : s-c≤b := hsx.trans hx.2
      have hM : M=max L (s-c) := by
        dsimp only [M,clipMid,L]
        rw [min_eq_right hm]
      have hb (p : ℝ) (h : s-c≤p) : clipBottom c s p=c :=
        max_eq_left (by linarith only [h])
      have H₁ := hBotM
      change A*M+B*clipBottom c s M+C≤f M (clipBottom c s M) at H₁
      rw [hM,hb (max L (s-c)) (le_max_right _ _)] at H₁
      have H₂ := hBotR
      rw [hb b hm] at H₂
      have hxx : x∈Icc (max L (s-c)) b := ⟨max_le hL hsx,hx.2⟩
      have Z := interval_endpoint_affine hflat (x:=x) (m:=A) (k:=B*c+C)
        hxx (by linarith only [H₁]) (by linarith only [H₂])
      rw [hb x hsx]
      linarith only [Z]
  have H := interval_endpoint_affine (hvert x ⟨hL,hx.2⟩) (x:=y) (m:=B) (k:=A*x+C)
    ⟨hY,hy.2⟩ (by linarith only [hbottomX]) (by linarith only [htopX])
  linarith only [H]

theorem concave_restrict_affine_arg {f : ℝ → ℝ} {I J : Set ℝ} {m k : ℝ}
    (H : ConcaveOn ℝ J f) (CI : Convex ℝ I)
    (map : ∀ p ∈ I, m*p+k∈J) :
    ConcaveOn ℝ I (fun p => f (m*p+k)) := by
  refine ⟨CI, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  have a := H.2 (map x hx) (map y hy) hu hv huv
  simp only [smul_eq_mul] at a
  have m0 : u*(m*x+k)+v*(m*y+k)=m*(u*x+v*y)+k := by
    calc
      _ = m*(u*x+v*y)+k*(u+v) := by ring
      _ = _ := by rw [huv,mul_one]
  rw [m0] at a
  exact a

theorem clip_polygon_sum_envelope {g : ℝ → ℝ}
    {a b c d s x y A B C : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (hg : ConcaveOn ℝ (Icc s (b+d)) g)
    (hTopL : A*(clipLo a d s)+B*d+C≤g (clipLo a d s+d))
    (hTopR : A*b+B*d+C≤g (b+d))
    (hBotL : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤g (clipLo a d s+clipBottom c s (clipLo a d s)))
    (hBotM : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤g (clipMid a b c d s+clipBottom c s (clipMid a b c d s)))
    (hBotR : A*b+B*(clipBottom c s b)+C≤g (b+clipBottom c s b)) :
    A*x+B*y+C ≤ g (x+y) := by
  apply clip_polygon_endpoint_affine (f:=fun p q => g (p+q)) hx hy hs
    ?_ ?_ ?_ ?_ hTopL hTopR hBotL hBotM hBotR
  · have H := concave_restrict_affine_arg (m:=1) (k:=d) hg (convex_Icc (clipLo a d s) b)
      (fun p hp => by
        have h := (le_max_right a (s-d)).trans hp.1
        have hp' := hp.2
        change s≤1*p+d ∧ 1*p+d≤b+d
        constructor <;> linarith only [h,hp'])
    simpa only [one_mul] using H
  · have sd : s∈Icc s (b+d) := ⟨le_rfl,by linarith only [hs,hx.2,hy.2]⟩
    have H := concave_restrict_affine_arg (m:=0) (k:=s) hg
      (convex_Icc (clipLo a d s) (min b (s-c))) (fun p _ => by simpa only [zero_mul,zero_add] using sd)
    have id (p : ℝ) : p+(s-p)=s := by ring
    simpa only [zero_mul,zero_add,id] using H
  · have H := concave_restrict_affine_arg (m:=1) (k:=c) hg
      (convex_Icc (max (clipLo a d s) (s-c)) b)
      (fun p hp => by
        have h := (le_max_right (clipLo a d s) (s-c)).trans hp.1
        have hp' := hp.2
        change s≤1*p+c ∧ 1*p+c≤b+d
        constructor <;> linarith only [h,hp',hy.1,hy.2])
    simpa only [one_mul] using H
  · intro p hp
    have H := concave_restrict_affine_arg (m:=1) (k:=p) hg
      (convex_Icc (clipBottom c s p) d) (fun q hq => by
        have h := (le_max_right c (s-p)).trans hq.1
        have hp' := hp.2
        have hq' := hq.2
        change s≤1*q+p ∧ 1*q+p≤b+d
        constructor <;> linarith only [h,hp',hq'])
    simpa only [one_mul,add_comm] using H

private theorem affine_concave_on {I : Set ℝ} {m k : ℝ} (H : Convex ℝ I) :
    ConcaveOn ℝ I (fun t => m*t+k) := by
  refine ⟨H, ?_⟩
  intro x _ y _ u v _ _ s
  simp only [smul_eq_mul]
  have E : u*(m*x+k)+v*(m*y+k)=m*(u*x+v*y)+k := by
    calc
      _ = m*(u*x+v*y)+k*(u+v) := by ring
      _ = _ := by rw [s,mul_one]
  exact E.le

private theorem concave_clip_diagonal_product (l u s : ℝ) :
    ConcaveOn ℝ (Icc l u) (fun p => p*(s-p)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hs
  simp only [smul_eq_mul]
  have N : 0≤a*b*(x-y)^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have E : ((a*x+b*y)*(s-(a*x+b*y)))-(a*(x*(s-x))+b*(y*(s-y)))
      = a*b*(x-y)^2 := by
    calc
      _ = a*b*(x-y)^2+(1-(a+b))*(a*x^2+b*y^2) := by ring
      _ = _ := by rw [hs,sub_self,zero_mul,add_zero]
  linarith only [E,N]

theorem clip_polygon_min_mul
    {a b c d s x y k : ℝ} (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (hTopL : k≤clipLo a d s*d) (hTopR : k≤b*d)
    (hBotL : k≤clipLo a d s*clipBottom c s (clipLo a d s))
    (hBotM : k≤clipMid a b c d s*clipBottom c s (clipMid a b c d s))
    (hBotR : k≤b*clipBottom c s b) :
    k≤x*y := by
  have T := clip_polygon_endpoint_affine (f:=fun p q => p*q) (A:=0) (B:=0) (C:=k)
    hx hy hs
    (by simpa only [add_zero,mul_comm] using
        (affine_concave_on (m:=d) (k:=0) (convex_Icc (clipLo a d s) b)))
    (concave_clip_diagonal_product _ _ s)
    (by simpa only [add_zero,mul_comm] using
        (affine_concave_on (m:=c) (k:=0) (convex_Icc (max (clipLo a d s) (s-c)) b)))
    (by intro p _; simpa only [add_zero] using
        (affine_concave_on (m:=p) (k:=0) (convex_Icc (clipBottom c s p) d)))
    (by simpa only [zero_mul,zero_add] using hTopL)
    (by simpa only [zero_mul,zero_add] using hTopR)
    (by simpa only [zero_mul,zero_add] using hBotL)
    (by simpa only [zero_mul,zero_add] using hBotM)
    (by simpa only [zero_mul,zero_add] using hBotR)
  simpa only [zero_mul,zero_add] using T

theorem clip_polygon_acute_angle_envelope
    {g : ℝ → ℝ} {a b c d s x y A B C z : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (px : 0<x) (py : 0<y) (z0 : 0<z)
    (hg : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (anti : AntitoneOn g (Icc (0:ℝ) 1))
    (q1 : (b+d-s)/(2*z)≤1)
    (Product : z^2≤x*y)
    (hT₁ : A*(clipLo a d s)+B*d+C ≤ g ((clipLo a d s+d-s)/(2*z)))
    (hT₂ : A*b+B*d+C ≤ g ((b+d-s)/(2*z)))
    (hB₁ : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤ g ((clipLo a d s+clipBottom c s (clipLo a d s)-s)/(2*z)))
    (hB₂ : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤ g ((clipMid a b c d s+clipBottom c s (clipMid a b c d s)-s)/(2*z)))
    (hB₃ : A*b+B*(clipBottom c s b)+C≤g ((b+clipBottom c s b-s)/(2*z))) :
    A*x+B*y+C ≤ g ((x+y-s)/(2*Real.sqrt x*Real.sqrt y)) := by
  have D : 0<2*z := mul_pos zero_lt_two z0
  have qmem (t : ℝ) (ht : t∈Icc s (b+d)) : (t-s)/(2*z)∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) D.le,
      (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) D.le).trans q1⟩
  have affine (t : ℝ) : (1/(2*z))*t+(-s/(2*z))=(t-s)/(2*z) := by
    rw [sub_div]
    ring
  have H := concave_restrict_affine_arg (m:=1/(2*z)) (k:= -s/(2*z)) hg
    (convex_Icc s (b+d)) (fun t ht => by rw [affine]; exact qmem t ht)
  have H' : ConcaveOn ℝ (Icc s (b+d)) (fun t => g ((t-s)/(2*z))) := by
    simpa only [affine] using H
  let u:=Real.sqrt x
  let v:=Real.sqrt y
  have u0 : 0<u := Real.sqrt_pos.2 px
  have v0 : 0<v := Real.sqrt_pos.2 py
  have prod : (u*v)^2=x*y := by
    rw [mul_pow]
    exact congrArg₂ (· * ·) (Real.sq_sqrt px.le) (Real.sq_sqrt py.le)
  have dprod : z≤u*v := by
    have ZZ : z^2≤(u*v)^2 := Product.trans_eq prod.symm
    exact (sq_le_sq₀ z0.le (mul_nonneg u0.le v0.le)).mp ZZ
  have dk : 2*z≤2*u*v := by
    have hh := mul_le_mul_of_nonneg_left dprod (show (0:ℝ)≤2 from zero_le_two)
    nlinarith only [hh]
  have N : 0≤x+y-s := sub_nonneg.mpr hs
  have caple : (x+y-s)/(2*u*v)≤(x+y-s)/(2*z) :=
    div_le_div_of_nonneg_left N D dk
  have S : x+y∈Icc s (b+d) := ⟨hs,add_le_add hx.2 hy.2⟩
  have Ma := qmem _ S
  have Mb : (x+y-s)/(2*u*v)∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg N (mul_nonneg (mul_nonneg zero_le_two u0.le) v0.le),caple.trans Ma.2⟩
  have arc := clip_polygon_sum_envelope hx hy hs H' hT₁ hT₂ hB₁ hB₂ hB₃
  exact arc.trans (anti Mb Ma caple)

end A023393AffineEnvelope
#print axioms A023393AffineEnvelope.clip_polygon_endpoint_affine
#print axioms A023393AffineEnvelope.concave_restrict_affine_arg
#print axioms A023393AffineEnvelope.clip_polygon_sum_envelope
#print axioms A023393AffineEnvelope.clip_polygon_min_mul
#print axioms A023393AffineEnvelope.clip_polygon_acute_angle_envelope
