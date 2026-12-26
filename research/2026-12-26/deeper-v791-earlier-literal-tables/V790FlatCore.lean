import V788GeometryB

namespace A023393EarlierFlat
open Set A023393AffineEnvelope A023393LiteralRealGateBridge A023393SignedClosureFixture
open A023393FourRaySexticFixture
noncomputable section

structure Arc where
  cell : Nat
  src : Nat
  dst : Nat
  a : Int
  b : Int
  c : Int
  d : Int
  u : Int
  v : Int
  w : Int
  den : Int
  lo : Nat
  hi : Nat
  yhi : Nat
  xp : Nat
  yp : Nat
  tick : Nat

def pval (p : Int) : ℝ := (p:ℝ)/1000000
def yval (y : Int) : ℝ := (y:ℝ)/1000
def Acoef (a d : Int) : ℝ := (a:ℝ)*1000000*oneTick/(d:ℝ)
def Bcoef (a d : Int) : ℝ := (a:ℝ)*1000*oneTick/(d:ℝ)
def Kcoef (a d : Int) : ℝ := (a:ℝ)*oneTick/(d:ℝ)

def corner (e : Arc) (p q : Int) : Prop := e.u*p+e.v*q+e.w≤e.den*(e.tick:Int)
instance (e : Arc) (p q : Int) : Decidable (corner e p q) := by
  unfold corner; infer_instance

def flatOK (e : Arc) : Bool :=
  decide (0<e.den ∧ 0<e.lo ∧ e.lo≤e.hi ∧ 2000≤e.yhi ∧
    e.a=(e.lo:Int)^2 ∧ e.b=(e.hi:Int)^2 ∧ e.d=(e.yhi:Int) ∧ e.xp=1 ∧ e.yp=0 ∧
    corner e e.a e.c ∧ corner e e.b e.c ∧ corner e e.a e.d ∧ corner e e.b e.d) &&
  (goodGate (A023393RawArcInstantiation.rawQNum e.lo e.yhi)
    (A023393RawArcInstantiation.rawQDen e.lo e.yhi) e.tick &&
   goodGate (A023393RawArcInstantiation.rawQNum e.hi e.yhi)
    (A023393RawArcInstantiation.rawQDen e.hi e.yhi) e.tick)

private theorem cornerReal {e : Arc} {p q:Int} (D : 0<e.den) (H : corner e p q) :
    Acoef e.u e.den*pval p+Bcoef e.v e.den*yval q+Kcoef e.w e.den≤(e.tick:ℝ)*oneTick := by
  have HQ : (e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ)≤(e.den:ℝ)*(e.tick:ℝ) := by
    unfold corner at H
    exact_mod_cast H
  have K : ((e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ))/(e.den:ℝ)≤(e.tick:ℝ) :=
    (div_le_iff₀ (Int.cast_pos.mpr D)).2 (by simpa only [mul_comm (e.tick:ℝ)] using HQ)
  have L : Acoef e.u e.den*pval p+Bcoef e.v e.den*yval q+Kcoef e.w e.den =
    (((e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ))/(e.den:ℝ))*oneTick := by
    unfold Acoef Bcoef Kcoef pval yval
    ring
  rw [L]
  exact mul_le_mul_of_nonneg_right K oneTick_pos.le

private theorem rawGateBound {p q k : Nat} (P : 0<p) (Q : 0<q)
    (H : goodGate (A023393RawArcInstantiation.rawQNum p q)
      (A023393RawArcInstantiation.rawQDen p q) k=true) :
    (k:ℝ)*oneTick≤Real.arccos (cap (A023393RawArcInstantiation.μ p) (A023393RawArcInstantiation.μ q)) := by
  have F := gate_scaled_cosine H
  rw [←A023393RawArcInstantiation.cap_at_milli P Q] at F
  have B := tick_range (gate_reflects_exact _ _ _ H).2.2.1
  have G := Real.arccos_le_arccos F
  rw [Real.arccos_cos B.1 B.2] at G
  have E : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
  simpa only [scale,E] using G

theorem sound_flat (e : Arc) (aok : flatOK e=true) {p y : ℝ}
    (hp : p∈Icc (pval e.a) (pval e.b)) (hy : y∈Icc (yval e.c) (yval e.d))
    (order : Real.sqrt p≤y) :
    Acoef e.u e.den*p+Bcoef e.v e.den*y+Kcoef e.w e.den≤
      A023393ClippedCorner.angular (Real.sqrt p) y := by
  have T := Bool.and_eq_true_iff.mp aok
  obtain ⟨D,L,U,Y,A,B,C,_,_,c0,c1,c2,c3⟩ :
      0<e.den ∧ 0<e.lo ∧ e.lo≤e.hi ∧ 2000≤e.yhi ∧
      e.a=(e.lo:Int)^2 ∧ e.b=(e.hi:Int)^2 ∧ e.d=(e.yhi:Int) ∧ e.xp=1 ∧ e.yp=0 ∧
      corner e e.a e.c ∧ corner e e.b e.c ∧ corner e e.a e.d ∧ corner e e.b e.d := of_decide_eq_true T.1
  have a := Bool.and_eq_true_iff.mp T.2
  let l := A023393RawArcInstantiation.μ e.lo
  let u := A023393RawArcInstantiation.μ e.hi
  let U0 := A023393RawArcInstantiation.μ e.yhi
  let f := fun (_ _ : ℝ) => (e.tick:ℝ)*oneTick
  have Q := rectangle_endpoint_affine (f:=f)
    (fun _ _ => concaveOn_const ((e.tick:ℝ)*oneTick) (convex_Icc _ _))
    (fun _ _ => concaveOn_const ((e.tick:ℝ)*oneTick) (convex_Icc _ _))
    hp hy (cornerReal D c0) (cornerReal D c1) (cornerReal D c2) (cornerReal D c3)
  have Lpos : 0<l := by
    change 0<(e.lo:ℝ)/1000
    exact div_pos (Nat.cast_pos.mpr L) (by norm_num)
  have Upos : 0≤u := by change 0≤(e.hi:ℝ)/1000; positivity
  have Ypos : 0<e.yhi := by omega
  have Y2 : 2≤U0 := by
    change (2:ℝ)≤(e.yhi:ℝ)/1000
    have YY : (2000:ℝ)≤(e.yhi:ℝ) := by exact_mod_cast Y
    linarith only [YY]
  have Eq0 : pval e.a=l^2 := by
    simp only [pval,A,Int.cast_pow,Int.cast_natCast,l,A023393RawArcInstantiation.μ]
    ring
  have Eq1 : pval e.b=u^2 := by
    simp only [pval,B,Int.cast_pow,Int.cast_natCast,u,A023393RawArcInstantiation.μ]
    ring
  have Eq2 : yval e.d=U0 := by
    simp only [yval,C,Int.cast_natCast,U0,A023393RawArcInstantiation.μ]
  have Lb : l≤Real.sqrt p := by rw [←Real.sqrt_sq Lpos.le,←Eq0]; exact Real.sqrt_le_sqrt hp.1
  have Ub : Real.sqrt p≤u := by rw [←Real.sqrt_sq Upos,←Eq1]; exact Real.sqrt_le_sqrt hp.2
  have yb : y≤U0 := Eq2 ▸ hy.2
  let q := max 0 (max (cap l U0) (cap u U0))
  have R := flat_sorted_angle_bound (g:=Real.arccos) (fun _ _ h=>Real.arccos_le_arccos h)
    Lpos Y2 ⟨Lb,Ub⟩ order yb (le_max_left _ _)
    ((le_max_left (cap l U0) (cap u U0)).trans (le_max_right _ _))
    ((le_max_right (cap l U0) (cap u U0)).trans (le_max_right _ _))
  have G0 : (e.tick:ℝ)*oneTick≤Real.arccos (cap l U0) := rawGateBound L Ypos a.1
  have G1 : (e.tick:ℝ)*oneTick≤Real.arccos (cap u U0) := rawGateBound (L.trans_le U) Ypos a.2
  have Gzero : (e.tick:ℝ)*oneTick≤Real.arccos 0 := by
    rw [Real.arccos_zero]
    have H := (gate_reflects_exact _ _ _ a.1).2.2.1
    have H' : (e.tick:ℝ)≤500000 := by exact_mod_cast H
    have K := mul_le_mul_of_nonneg_right H' oneTick_pos.le
    unfold oneTick at K ⊢
    exact K.trans_eq (by ring)
  have G : (e.tick:ℝ)*oneTick≤Real.arccos q := by
    unfold q
    rcases le_total (0:ℝ) (max (cap l U0) (cap u U0)) with h | h
    · rw [max_eq_right h]
      rcases le_total (cap l U0) (cap u U0) with h' | h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    · rwa [max_eq_left h]
  exact Q.trans (G.trans R)

end
end A023393EarlierFlat
#print axioms A023393EarlierFlat.sound_flat
