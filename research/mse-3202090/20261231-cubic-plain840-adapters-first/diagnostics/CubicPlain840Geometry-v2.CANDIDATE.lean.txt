import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/- Unrun Mathlib concrete-geometry adapter for the plain 840 route. -/
noncomputable section
namespace CubicPlain840Geometry

def x0 : ℝ := 331/50
def c0 : ℝ := 3953/500
def r0 : ℝ := 53/8
def s0 : ℝ := 22911/200000
def rp : ℝ := r0+1/x0
def sp : ℝ := s0+(6:ℝ)/13300

def K (m : ℕ) (x : ℝ) : ℕ := ⌈(m:ℝ)*x/c0⌉₊
def R (x : ℝ) : ℕ := ⌈r0*x⌉₊
def S2 (m : ℕ) : ℕ := ⌈s0*m⌉₊
def S (m : ℕ) : ℕ := S2 m+5

structure Packet (m : ℕ) (x : ℝ) : Prop where
  largeK : 11100<K m x
  largeR : 1<R x
  posS2 : 0<S2 m
  smallS : S m<m
  lowerK : (m:ℝ)*x/c0≤(K m x:ℝ)
  ceilingK : (K m x:ℝ)<(m:ℝ)*x/c0+1
  predR : (R x:ℝ)-1<r0*x
  upperR : (R x:ℝ)<rp*x
  upperS : (S m:ℝ)<sp*(m:ℝ)
  upperN : (K m x:ℝ)*6<(m:ℝ)*x
  enoughRank : (K m x-1)*6<R x*S2 m
  exactShape : (10000:Int)^2*((R x:Int)*(S m:Int))<36*(1689:Int)^2*((K m x:Int)*6)

theorem exact_parameter_geometry (m : ℕ) (x : ℝ) (hm : 13300<m) (hx : x0<x) :
    Packet m x := by
  have hmR : (13300:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ)<(m:ℝ) := by linarith only [hmR]
  have hx0 : 0<x0 := by norm_num [x0]
  have hxpos := hx0.trans hx
  have hc0 : 0<c0 := by norm_num [c0]
  have hr0 : 0<r0 := by norm_num [r0]
  have hs0 : 0<s0 := by norm_num [s0]
  have hrp : 0<rp := by norm_num [rp,r0,x0]
  have hsp : 0<sp := by norm_num [sp,s0]
  have hmX : (13300:ℝ)*x0<(m:ℝ)*x :=
    (mul_lt_mul_of_pos_right hmR hx0).trans (mul_lt_mul_of_pos_left hx hm0)
  have hKlo : (m:ℝ)*x/c0≤(K m x:ℝ) := Nat.le_ceil _
  have hKhi : (K m x:ℝ)<(m:ℝ)*x/c0+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hm0.le hxpos.le) hc0.le)
  have hRlo : r0*x≤(R x:ℝ) := Nat.le_ceil _
  have hRhi : (R x:ℝ)<r0*x+1 := Nat.ceil_lt_add_one (mul_nonneg hr0.le hxpos.le)
  have hSlo : s0*(m:ℝ)≤(S2 m:ℝ) := Nat.le_ceil _
  have hShi : (S2 m:ℝ)<s0*(m:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg hs0.le hm0.le)
  have hK' : 11100<K m x := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ hc0).mpr
    exact (show (11100:ℝ)*c0<(13300:ℝ)*x0 by norm_num [c0,x0]).trans hmX
  have hR' : 1<R x := by
    apply Nat.lt_ceil.mpr
    simpa only [Nat.cast_one] using (show (1:ℝ)<r0*x0 by norm_num [r0,x0]).trans (mul_lt_mul_of_pos_left hx hr0)
  have hS' : 0<S2 m := Nat.ceil_pos.mpr (mul_pos hs0 hm0)
  have smCast : (S m:ℝ)=(S2 m:ℝ)+5 := by simp [S]
  have hRcap : (R x:ℝ)<rp*x := by
    have hd : (1:ℝ)<x/x0 := (lt_div_iff₀ hx0).mpr (by simpa using hx)
    calc
      _ < r0*x+1 := hRhi
      _ < r0*x+x/x0 := by linarith only [hd]
      _ = rp*x := by unfold rp; ring
  have hScap : (S m:ℝ)<sp*(m:ℝ) := by
    have e := mul_lt_mul_of_pos_left hmR (show (0:ℝ)<6/13300 by norm_num)
    have ee : (6:ℝ)<(6:ℝ)/13300*(m:ℝ) := by linarith only [e]
    rw [smCast]
    calc
      _ < s0*(m:ℝ)+6 := by linarith only [hShi]
      _ < s0*(m:ℝ)+((6:ℝ)/13300)*(m:ℝ) := by linarith only [ee]
      _ = sp*(m:ℝ) := by unfold sp; ring
  have hSm : S m<m := by
    have ee := mul_lt_mul_of_pos_right (show sp<(1:ℝ) by norm_num [sp,s0]) hm0
    have hh : (S m:ℝ)<(m:ℝ) := hScap.trans (by simpa using ee)
    exact_mod_cast hh
  have hN : (K m x:ℝ)*6<(m:ℝ)*x := by
    have e : (m:ℝ)*x/c0<(m:ℝ)*x/7 :=
      div_lt_div_of_pos_left (mul_pos hm0 hxpos) (by norm_num) (by norm_num [c0])
    have mx : (42:ℝ)<(m:ℝ)*x :=
      (show (42:ℝ)<(13300:ℝ)*x0 by norm_num [x0]).trans hmX
    linarith only [e,mx,hKhi]
  have enough : (K m x-1)*6<R x*S2 m := by
    have KN : 1≤K m x := by omega
    have hs : ((K m x-1:Nat):ℝ)=(K m x:ℝ)-1 := by rw [Nat.cast_sub KN]; norm_num
    have e : (6:ℝ)/c0<r0*s0 := by norm_num [c0,r0,s0]
    have hf : r0*x*(s0*(m:ℝ))≤(R x:ℝ)*(S2 m:ℝ) :=
      mul_le_mul hRlo hSlo (mul_nonneg hs0.le hm0.le) (Nat.cast_nonneg _)
    have f : ((K m x-1:Nat):ℝ)*6<(R x:ℝ)*(S2 m:ℝ) := calc
      _ < ((m:ℝ)*x/c0)*6 := by rw [hs]; linarith only [hKhi]
      _ = ((6:ℝ)/c0)*((m:ℝ)*x) := by ring
      _ < (r0*s0)*((m:ℝ)*x) := mul_lt_mul_of_pos_right e (mul_pos hm0 hxpos)
      _ = (r0*x)*(s0*(m:ℝ)) := by ring
      _ ≤ _ := hf
    exact_mod_cast f
  have mxK : (m:ℝ)*x≤c0*(K m x:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hc0).mp hKlo
  have hRS : (R x:ℝ)*(S m:ℝ)<(rp*sp*c0)*(K m x:ℝ) := calc
    _ ≤ (rp*x)*(S m:ℝ) := mul_le_mul_of_nonneg_right hRcap.le (Nat.cast_nonneg _)
    _ < (rp*x)*(sp*(m:ℝ)) := mul_lt_mul_of_pos_left hScap (mul_pos hrp hxpos)
    _ = (rp*sp)*((m:ℝ)*x) := by ring
    _ ≤ (rp*sp)*(c0*(K m x:ℝ)) := mul_le_mul_of_nonneg_left mxK (mul_nonneg hrp.le hsp.le)
    _ = _ := by ring
  have rgeom : (10000:ℝ)^2*(rp*sp*c0)<36*(1689:ℝ)^2*6 := by
    norm_num [rp,sp,r0,s0,c0,x0]
  have Kpos : (0:ℝ)<(K m x:ℝ) := by exact_mod_cast (by omega : 0<K m x)
  have realShape : (10000:ℝ)^2*((R x:ℝ)*(S m:ℝ))<36*(1689:ℝ)^2*((K m x:ℝ)*6) := calc
    _ < (10000:ℝ)^2*((rp*sp*c0)*(K m x:ℝ)) :=
      mul_lt_mul_of_pos_left hRS (by norm_num)
    _ = ((10000:ℝ)^2*(rp*sp*c0))*(K m x:ℝ) := by ring
    _ < (36*(1689:ℝ)^2*6)*(K m x:ℝ) := mul_lt_mul_of_pos_right rgeom Kpos
    _ = _ := by ring
  have shapeCast : (((10000:Int)^2*((R x:Int)*(S m:Int)):Int):ℝ) <
        ((36*(1689:Int)^2*((K m x:Int)*6):Int):ℝ) := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] using realShape
  have shape : (10000:Int)^2*((R x:Int)*(S m:Int))<36*(1689:Int)^2*((K m x:Int)*6) :=
    Int.cast_lt.mp shapeCast
  exact ⟨hK',hR',hS',hSm,hKlo,hKhi,by linarith only [hRhi],hRcap,hScap,hN,enough,shape⟩

theorem first_cost (m : ℕ) (x E : ℝ) (G : Packet m x) (hx : x0<x)
    (hm : 13300<m) (E0 : 0≤E) (Ecap : E≤(601/200:ℝ)/840) :
    (1689/10000:ℝ)*6/(K m x:ℝ)*
      ((129/10:ℝ)*E*((R x:ℝ)*(m:ℝ)+(S m:ℝ))+4*(S m:ℝ)*x)<3099/500 := by
  have x0pos : 0<x0 := by norm_num [x0]
  have xpos := x0pos.trans hx
  have c0pos : 0<c0 := by norm_num [c0]
  have mp : (0:ℝ)<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have Kpos : (0:ℝ)<(K m x:ℝ) := by exact_mod_cast (by have e := G.largeK; omega : 0<K m x)
  have mxK : (m:ℝ)*x≤c0*(K m x:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ c0pos).mp G.lowerK
  have rp0 : 0≤rp := by norm_num [rp,r0,x0]
  have sp0 : 0≤sp := by norm_num [sp,s0]
  have a : (R x:ℝ)*(m:ℝ)≤rp*((m:ℝ)*x) := by
    calc
      _ ≤ (rp*x)*(m:ℝ) := mul_le_mul_of_nonneg_right G.upperR.le mp.le
      _ = _ := by ring
  have b : (S m:ℝ)≤(sp/x0)*((m:ℝ)*x) := by
    have h : (1:ℝ)≤x/x0 := (le_div_iff₀ x0pos).mpr (by simpa using hx.le)
    calc
      _ ≤ sp*(m:ℝ) := G.upperS.le
      _ ≤ (sp*(m:ℝ))*(x/x0) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h (mul_nonneg sp0 mp.le)
      _ = _ := by ring
  have bound1 : (R x:ℝ)*(m:ℝ)+(S m:ℝ)≤(rp+sp/x0)*(c0*(K m x:ℝ)) := calc
    _ ≤ rp*((m:ℝ)*x)+(sp/x0)*((m:ℝ)*x) := add_le_add a b
    _ = (rp+sp/x0)*((m:ℝ)*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mxK (add_nonneg rp0 (div_nonneg sp0 x0pos.le))
  have bound2 : (S m:ℝ)*x≤sp*(c0*(K m x:ℝ)) := calc
    _ ≤ (sp*(m:ℝ))*x := mul_le_mul_of_nonneg_right G.upperS.le xpos.le
    _ = sp*((m:ℝ)*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mxK sp0
  have kbound : (129/10:ℝ)*E*((R x:ℝ)*(m:ℝ)+(S m:ℝ))+4*(S m:ℝ)*x
      ≤ ((129/10:ℝ)*((601/200:ℝ)/840)*(rp+sp/x0)+4*sp)*(c0*(K m x:ℝ)) := by
    have e1 : 0≤((R x:ℝ)*(m:ℝ)+(S m:ℝ)) := by positivity
    have e2 := mul_le_mul Ecap bound1 e1 (show (0:ℝ)≤(601/200:ℝ)/840 by norm_num)
    have e3 := mul_le_mul_of_nonneg_left e2 (show 0≤(129/10:ℝ) by norm_num)
    have e4 := mul_le_mul_of_nonneg_left bound2 (show 0≤(4:ℝ) by norm_num)
    calc
      _ = (129/10:ℝ)*(E*((R x:ℝ)*(m:ℝ)+(S m:ℝ)))+4*((S m:ℝ)*x) := by ring
      _ ≤ (129/10:ℝ)*(((601/200:ℝ)/840)*((rp+sp/x0)*(c0*(K m x:ℝ))))+
          4*(sp*(c0*(K m x:ℝ))) := add_le_add e3 e4
      _ = _ := by ring
  have kf : (0:ℝ)≤(1689/10000:ℝ)*6/(K m x:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left kbound kf).trans_lt ?_
  have cancel : (1689/10000:ℝ)*6/(K m x:ℝ) *
      (((129/10:ℝ)*((601/200:ℝ)/840)*(rp+sp/x0)+4*sp)*(c0*(K m x:ℝ))) =
        (1689/10000:ℝ)*6*((129/10:ℝ)*((601/200:ℝ)/840)*(rp+sp/x0)+4*sp)*c0 := by
    field_simp [Kpos.ne'] <;> ring
  rw [cancel]
  norm_num [rp,sp,r0,s0,x0,c0]

#print axioms exact_parameter_geometry
#print axioms first_cost

end CubicPlain840Geometry
