import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/- Unrun Mathlib concrete-geometry adapter for the 645 quantile route route. -/
noncomputable section
namespace Cubic645Geometry

def x0 : ℝ := 6469/1000
def c0 : ℝ := 7909/1000
def r0 : ℝ := 53/8
def s0 : ℝ := 573/5000
def rp : ℝ := r0+1/x0
def sp : ℝ := s0+(6:ℝ)/12045

def K (m : ℕ) (x : ℝ) : ℕ := ⌈(m:ℝ)*x/c0⌉₊
def R (x : ℝ) : ℕ := ⌈r0*x⌉₊
def S2 (m : ℕ) : ℕ := ⌈s0*m⌉₊
def S (m : ℕ) : ℕ := S2 m+5

structure Packet (m : ℕ) (x : ℝ) : Prop where
  largeK : 9851<K m x
  largeR : 42<R x
  posS2 : 0<S2 m
  smallS : S m<m
  lowerK : (m:ℝ)*x/c0≤(K m x:ℝ)
  ceilingK : (K m x:ℝ)<(m:ℝ)*x/c0+1
  predR : (R x:ℝ)-1<r0*x
  upperR : (R x:ℝ)<rp*x
  upperR7 : (R x:ℝ)<7*x
  upperS : (S m:ℝ)<sp*(m:ℝ)
  upperN : (K m x:ℝ)*6<(m:ℝ)*x
  enoughRank : (K m x-1)*6<R x*S2 m
  exactShape : (768:Int)*(R x:Int)*(S m:Int)<4750*(K m x:Int)
  density : (100000000:Int)*(R x:Int)*(S m:Int)<102858837*((K m x:Int)*6)

theorem exact_parameter_geometry (m : ℕ) (x : ℝ) (hm : 12045<m) (hx : x0<x) :
    Packet m x := by
  have hmR : (12045:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ)<(m:ℝ) := by linarith only [hmR]
  have hx0 : 0<x0 := by norm_num [x0]
  have hxpos := hx0.trans hx
  have hc0 : 0<c0 := by norm_num [c0]
  have hr0 : 0<r0 := by norm_num [r0]
  have hs0 : 0<s0 := by norm_num [s0]
  have hrp : 0<rp := by norm_num [rp,r0,x0]
  have hsp : 0<sp := by norm_num [sp,s0]
  have hmX : (12045:ℝ)*x0<(m:ℝ)*x :=
    (mul_lt_mul_of_pos_right hmR hx0).trans (mul_lt_mul_of_pos_left hx hm0)
  have hKlo : (m:ℝ)*x/c0≤(K m x:ℝ) := Nat.le_ceil _
  have hKhi : (K m x:ℝ)<(m:ℝ)*x/c0+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hm0.le hxpos.le) hc0.le)
  have hRlo : r0*x≤(R x:ℝ) := Nat.le_ceil _
  have hRhi : (R x:ℝ)<r0*x+1 := Nat.ceil_lt_add_one (mul_nonneg hr0.le hxpos.le)
  have hSlo : s0*(m:ℝ)≤(S2 m:ℝ) := Nat.le_ceil _
  have hShi : (S2 m:ℝ)<s0*(m:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg hs0.le hm0.le)
  have hK' : 9851<K m x := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ hc0).mpr
    exact (show (9851:ℝ)*c0<(12045:ℝ)*x0 by norm_num [c0,x0]).trans hmX
  have hR' : 42<R x := by
    apply Nat.lt_ceil.mpr
    exact (show (42:ℝ)<r0*x0 by norm_num [r0,x0]).trans (mul_lt_mul_of_pos_left hx hr0)
  have hS' : 0<S2 m := Nat.ceil_pos.mpr (mul_pos hs0 hm0)
  have smCast : (S m:ℝ)=(S2 m:ℝ)+5 := by simp [S]
  have hRcap : (R x:ℝ)<rp*x := by
    have hd : (1:ℝ)<x/x0 := (lt_div_iff₀ hx0).mpr (by simpa using hx)
    calc
      _ < r0*x+1 := hRhi
      _ < r0*x+x/x0 := by linarith only [hd]
      _ = rp*x := by unfold rp; ring
  have R7 : (R x:ℝ)<7*x :=
    hRcap.trans (mul_lt_mul_of_pos_right (show rp<7 by norm_num [rp,x0,r0]) hxpos)
  have hScap : (S m:ℝ)<sp*(m:ℝ) := by
    have e := mul_lt_mul_of_pos_left hmR (show (0:ℝ)<6/12045 by norm_num)
    have ee : (6:ℝ)<(6:ℝ)/12045*(m:ℝ) := by linarith only [e]
    rw [smCast]
    calc
      _ < s0*(m:ℝ)+6 := by linarith only [hShi]
      _ < s0*(m:ℝ)+((6:ℝ)/12045)*(m:ℝ) := by linarith only [ee]
      _ = sp*(m:ℝ) := by unfold sp; ring
  have hSm : S m<m := by
    have ee := mul_lt_mul_of_pos_right (show sp<(1:ℝ) by norm_num [sp,s0]) hm0
    have hh : (S m:ℝ)<(m:ℝ) := hScap.trans (by simpa using ee)
    exact_mod_cast hh
  have hN : (K m x:ℝ)*6<(m:ℝ)*x := by
    have e : (m:ℝ)*x/c0<(m:ℝ)*x/7 :=
      div_lt_div_of_pos_left (mul_pos hm0 hxpos) (by norm_num) (by norm_num [c0])
    have mx : (42:ℝ)<(m:ℝ)*x :=
      (show (42:ℝ)<(12045:ℝ)*x0 by norm_num [x0]).trans hmX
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
  have Kpos : (0:ℝ)<(K m x:ℝ) := by exact_mod_cast (by omega : 0<K m x)
  have rgeom : (768:ℝ)*(rp*sp*c0)<4750 := by
    norm_num [rp,sp,r0,s0,c0,x0]
  have realShape : (768:ℝ)*(R x:ℝ)*(S m:ℝ)<4750*(K m x:ℝ) := calc
    _ = 768*((R x:ℝ)*(S m:ℝ)) := by ring
    _ < 768*((rp*sp*c0)*(K m x:ℝ)) :=
      mul_lt_mul_of_pos_left hRS (by norm_num)
    _ = ((768:ℝ)*(rp*sp*c0))*(K m x:ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right rgeom Kpos
  have shape : (768:Int)*(R x:Int)*(S m:Int)<4750*(K m x:Int) := by
    exact_mod_cast realShape
  have rgeomD : (100000000:ℝ)*(rp*sp*c0)<102858837*6 := by
    norm_num [rp,sp,r0,s0,c0,x0]
  have realDensity : (100000000:ℝ)*(R x:ℝ)*(S m:ℝ)<
      102858837*((K m x:ℝ)*6) := calc
    _ = 100000000*((R x:ℝ)*(S m:ℝ)) := by ring
    _ < 100000000*((rp*sp*c0)*(K m x:ℝ)) :=
      mul_lt_mul_of_pos_left hRS (by norm_num)
    _ = ((100000000:ℝ)*(rp*sp*c0))*(K m x:ℝ) := by ring
    _ < (102858837*6)*(K m x:ℝ) := mul_lt_mul_of_pos_right rgeomD Kpos
    _ = _ := by ring
  have ratio : (100000000:Int)*(R x:Int)*(S m:Int)<102858837*((K m x:Int)*6) := by
    exact_mod_cast realDensity
  exact ⟨hK',hR',hS',hSm,hKlo,hKhi,by linarith only [hRhi],hRcap,R7,hScap,hN,enough,shape,ratio⟩

#print axioms exact_parameter_geometry

end Cubic645Geometry
