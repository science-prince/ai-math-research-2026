
namespace CubicGeometry750
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def x₀ : E := 331*(50:E)⁻¹
def c₀ : E := 3953*(500:E)⁻¹
def r₀ : E := 53*(8:E)⁻¹
def s₀ : E := 22911*(200000:E)⁻¹
def rPlus : E := 67761*(10000:E)⁻¹
def sPlus : E := 115007*(1000000:E)⁻¹
def Q : E := 10269*(10000:E)⁻¹
def T : E := 229*(10000:E)⁻¹
def widthScale : E := c₀*(2:E)⁻¹*(r₀+sPlus*(x₀:E)⁻¹)

structure Numbers : Prop where
  x0_pos : (0:E)<x₀
  c0_pos : (0:E)<c₀
  r0_pos : (0:E)<r₀
  s0_pos : (0:E)<s₀
  rp_pos : (0:E)<rPlus
  sp_pos : (0:E)<sPlus
  q_pos : (1:E)<Q
  t_pos : (0:E)<T
  r_slack : (1:E)<(rPlus-r₀)*(x₀:E)
  s_slack : (6:E)<(sPlus-s₀)*(13300:E)
  rp_small : (rPlus:E)<7
  sp_small : (sPlus:E)<1
  rank : (6:E)<r₀*s₀*(c₀:E)
  K0 : (11100:E)*c₀<13300*x₀
  N0 : (6:E)*c₀+6*(13300*x₀)<13300*x₀*(c₀:E)
  concat : rPlus*sPlus*(c₀:E)<6*Q
  slab : sPlus*(c₀:E)<6*T*x₀
  capacity : (10000:E)^2*Q<36*(1689:E)^2
  band : Q-1+2*(T:E)<8*(100:E)⁻¹
  wide : (2:E)<r₀*x₀

theorem exact_geometric_constants : Numbers (E:=E) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have e8 : (0:E)<8 := by grind only
  have e50 : (0:E)<50 := by grind only
  have e100 : (0:E)<100 := by grind only
  have e500 : (0:E)<500 := by grind only
  have e10000 : (0:E)<10000 := by grind only
  have e200000 : (0:E)<200000 := by grind only
  have e1000000 : (0:E)<1000000 := by grind only
  have i8 := Field.mul_inv_cancel (Preorder.ne_of_gt e8)
  have i50 := Field.mul_inv_cancel (Preorder.ne_of_gt e50)
  have i100 := Field.mul_inv_cancel (Preorder.ne_of_gt e100)
  have i500 := Field.mul_inv_cancel (Preorder.ne_of_gt e500)
  have i10000 := Field.mul_inv_cancel (Preorder.ne_of_gt e10000)
  have i200000 := Field.mul_inv_cancel (Preorder.ne_of_gt e200000)
  have i1000000 := Field.mul_inv_cancel (Preorder.ne_of_gt e1000000)
  have f8 := Field.IsOrdered.inv_pos_iff.mpr e8
  have f50 := Field.IsOrdered.inv_pos_iff.mpr e50
  have f100 := Field.IsOrdered.inv_pos_iff.mpr e100
  have f500 := Field.IsOrdered.inv_pos_iff.mpr e500
  have f10000 := Field.IsOrdered.inv_pos_iff.mpr e10000
  have f200000 := Field.IsOrdered.inv_pos_iff.mpr e200000
  have f1000000 := Field.IsOrdered.inv_pos_iff.mpr e1000000
  constructor <;> simp only [x₀,c₀,r₀,s₀,rPlus,sPlus,Q,T] <;> grind only

/-- Inputs from the three ordinary ceilings, written without ceil in the
    abstract ordered field. The inequalities are tested for n−1 and n. -/
structure CeilingPacket (m K R S2 : Nat) (x : E) : Prop where
  k_prev : ((K:E)-1)*c₀<(m:E)*x
  k_curr : (m:E)*x≤(K:E)*c₀
  r_prev : (R:E)-1<r₀*x
  r_curr : r₀*x≤(R:E)
  s_prev : (S2:E)-1<s₀*(m:E)
  s_curr : s₀*(m:E)≤(S2:E)

structure Bounds (m K R S2 : Nat) (x : E) : Prop where
  wide : 2≤R
  highK : 11100<K
  s2pos : 0<S2
  sm : S2+5<m
  rank : (K-1)*6<R*S2
  capacity : (10000:Int)^2*((R:Int)*((S2+5:Nat):Int))<
    36*(1689:Int)^2*((K:Int)*6)
  slots : ((K*6:Nat):E)<(m:E)*x
  r_up : (R:E)<rPlus*x
  s_up : ((S2+5:Nat):E)<sPlus*(m:E)
  capR : ((R*(S2+5):Nat):E)≤Q*((K*6:Nat):E)
  capS : ((S2+5:Nat):E)≤T*((K*6:Nat):E)
  scale : (((R-1)*m+((S2+5)-1):Nat):E)*(2:E)⁻¹*(K:E)⁻¹<widthScale

theorem cast_nat_sub_one (n : Nat) (hn : 0<n) : ((n-1:Nat):E)=(n:E)-1 := by
  have e : n-1+1=n := by omega
  have c := congrArg (fun n : Nat=>(n:E)) e
  rw [Semiring.natCast_add,Semiring.natCast_one] at c
  grind only

theorem derive_750_geometry (m K R S2 : Nat) (x : E) (mh : 13300≤m) (xh : (x₀:E)<x)
    (c : CeilingPacket m K R S2 x) : Bounds m K R S2 x := by
  let M : E := (m:E)
  let k : E := (K:E)
  let r : E := (R:E)
  let s2 : E := (S2:E)
  let s : E := ((S2+5:Nat):E)
  let N : E := ((K*6:Nat):E)
  let mx : E := M*x
  have cst := exact_geometric_constants (E:=E)
  have cm : (13300:E)≤M := by
    simpa only [M,Semiring.natCast_eq_ofNat] using OrderedRing.natCast_le_natCast_of_le (R:=E) _ _ mh
  have one := OrderedRing.zero_lt_one (R:=E)
  have mC : (0:E)<13300 := by grind only
  have M0 := Preorder.lt_of_lt_of_le mC cm
  have x0 := Preorder.lt_trans cst.x0_pos xh
  have pMx := OrderedRing.mul_pos M0 x0
  have stronger : 13300*(x₀:E)<mx := by
    have a := OrderedRing.mul_lt_mul_of_pos_left xh mC
    have b := OrderedRing.mul_le_mul_of_nonneg_right cm (Preorder.le_of_lt x0)
    exact Preorder.lt_of_lt_of_le a b
  have kprev : (k-1)*c₀<mx := c.k_prev
  have kmx : mx≤k*c₀ := c.k_curr
  have rprev : r-1<r₀*x := c.r_prev
  have rlow : r₀*x≤r := c.r_curr
  have sprev : s2-1<s₀*M := c.s_prev
  have slow : s₀*M≤s2 := c.s_curr
  have kL : (11100:E)<k := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.c0_pos).mp
    (Preorder.lt_of_lt_of_le (Preorder.lt_trans cst.K0 stronger) kmx)
  have kNat : 11100<K := by
    apply OrderedRing.lt_of_natCast_lt_natCast (R:=E)
    simpa only [Semiring.natCast_eq_ofNat 11100] using kL
  have k0 : 0<k := by grind only
  have kSat : 0<K := by omega
  have hN : N=6*k := by simp only [N,k,Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6]; grind only
  have hs : s=s2+5 := by simp only [s,s2,Semiring.natCast_add,Semiring.natCast_eq_ofNat 5]
  have r2 : (2:E)<r := by
    have a := OrderedRing.mul_lt_mul_of_pos_left xh cst.r0_pos
    exact Preorder.lt_of_lt_of_le (Preorder.lt_trans cst.wide a) rlow
  have R2 : 2≤R := by
    have h : 2<R := OrderedRing.lt_of_natCast_lt_natCast (R:=E) 2 R
      (by simpa only [Semiring.natCast_eq_ofNat 2] using r2)
    omega
  have r0p : 0<r := by grind only
  have s20 : 0<s2 := Preorder.lt_of_lt_of_le (OrderedRing.mul_pos cst.s0_pos M0) slow
  have S20 : 0<S2 := OrderedRing.lt_of_natCast_lt_natCast (R:=E) 0 S2
    (by simpa only [Semiring.natCast_zero] using s20)
  have sPositive : 0<s := by grind only
  have rUp : r<rPlus*x := by
    have sl0 : 0<(rPlus:E)-r₀ := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.x0_pos).mp
      rw [Semiring.zero_mul]
      exact Preorder.lt_trans one cst.r_slack
    have sl := OrderedRing.mul_lt_mul_of_pos_left xh sl0
    have u := Preorder.lt_trans cst.r_slack sl
    grind only
  have sUp : s<(sPlus:E)*M := by
    have sl0 : 0<(sPlus:E)-s₀ := by
      have six : (0:E)<6 := by grind only
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right mC).mp
      rw [Semiring.zero_mul]
      exact Preorder.lt_trans six cst.s_slack
    have sl := OrderedRing.mul_le_mul_of_nonneg_left cm (Preorder.le_of_lt sl0)
    have u := Preorder.lt_of_lt_of_le cst.s_slack sl
    grind only
  have smCast : s<M := Preorder.lt_trans sUp
    (by simpa only [Semiring.one_mul] using OrderedRing.mul_lt_mul_of_pos_right cst.sp_small M0)
  have sM : S2+5<m := OrderedRing.lt_of_natCast_lt_natCast (R:=E) _ _ smCast
  have kSub : ((K-1:Nat):E)=k-1 := cast_nat_sub_one K kSat
  have rank : (K-1)*6<R*S2 := by
    have p1 := OrderedRing.mul_lt_mul_of_pos_left kprev (show (0:E)<6 by grind only)
    have p2 := OrderedRing.mul_lt_mul_of_pos_right cst.rank pMx
    have p3 := OrderedRing.mul_le_mul_of_nonneg_right rlow (Preorder.le_of_lt (OrderedRing.mul_pos cst.s0_pos M0))
    have p4 := OrderedRing.mul_le_mul_of_nonneg_left slow (Preorder.le_of_lt r0p)
    have e : 6*(k-1)*c₀<r*s2*(c₀:E) := by
      have a : 6*(k-1)*c₀<6*mx := by grind only
      have b : 6*mx<(r₀*x)*(s₀*M)*(c₀:E) := by grind only
      have d : (r₀*x)*(s₀*M)*(c₀:E)≤r*s2*(c₀:E) := by
        exact OrderedRing.mul_le_mul_of_nonneg_right (IsPreorder.le_trans _ _ _ p3 p4)
          (Preorder.le_of_lt cst.c0_pos)
      exact Preorder.lt_of_lt_of_le (Preorder.lt_trans a b) d
    have e2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.c0_pos).mp e
    apply OrderedRing.lt_of_natCast_lt_natCast (R:=E)
    simp only [Semiring.natCast_mul,Semiring.natCast_eq_ofNat 6,kSub]
    have ar : (k-1)*6=6*(k-1) := by grind only
    rwa [ar]
  have slotProof : N<mx := by
    have cv : (0:E)<c₀-6 := by
      have tr : (0:E)<6*c₀ := OrderedRing.mul_pos (by grind only) cst.c0_pos
      have vv : (0:E)<(13300*x₀)*(c₀-6) := by
        have p := cst.N0
        grind only
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (OrderedRing.mul_pos mC cst.x0_pos)).mp
      rwa [Semiring.mul_zero]
    have aa := OrderedRing.mul_lt_mul_of_pos_right stronger cv
    have bb : 6*c₀<mx*(c₀-6) := by
      have cc := cst.N0
      grind only
    have m6 := OrderedRing.mul_lt_mul_of_pos_left kprev (show (0:E)<6 by grind only)
    have upper : N*c₀<mx*(c₀:E) := by
      rw [hN]
      grind only
    exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.c0_pos).mp upper
  have gridBig : r*s<(Q:E)*N := by
    have a := OrderedRing.mul_lt_mul_of_pos_right rUp sPositive
    have b := OrderedRing.mul_lt_mul_of_pos_left sUp (OrderedRing.mul_pos cst.rp_pos x0)
    have p := OrderedRing.mul_lt_mul_of_pos_right cst.concat pMx
    have Qpos := Preorder.lt_trans one cst.q_pos
    have p' := OrderedRing.mul_le_mul_of_nonneg_left kmx
      (Preorder.le_of_lt (OrderedRing.mul_pos (show (0:E)<6 by grind only) Qpos))
    have h : r*s*c₀<(rPlus*x)*(sPlus*M)*(c₀:E) :=
      OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_trans a b) cst.c0_pos
    have mid : (rPlus*x)*(sPlus*M)*(c₀:E)<(6:E)*Q*mx := by
      have eq1 : (rPlus*x)*(sPlus*M)*(c₀:E)=(rPlus*sPlus*c₀)*mx := by grind only
      rwa [eq1]
    have finish : (6:E)*Q*(k*c₀)=Q*N*(c₀:E) := by rw [hN]; grind only
    rw [finish] at p'
    exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.c0_pos).mp
      (Preorder.lt_of_lt_of_le (Preorder.lt_trans h mid) p')
  have gridSmall : s<(T:E)*N := by
    have p := OrderedRing.mul_lt_mul_of_pos_right cst.slab M0
    have p2 := OrderedRing.mul_lt_mul_of_pos_left xh
      (OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:E)<6 by grind only) cst.t_pos) M0)
    have p3 := OrderedRing.mul_le_mul_of_nonneg_left kmx
      (Preorder.le_of_lt (OrderedRing.mul_pos (show (0:E)<6 by grind only) cst.t_pos))
    have t : s*c₀<(T:E)*N*c₀ := by
      rw [hN]
      have a := OrderedRing.mul_lt_mul_of_pos_right sUp cst.c0_pos
      grind only
    exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right cst.c0_pos).mp t
  have cap : (10000:Int)^2*((R:Int)*((S2+5:Nat):Int)) < 36*(1689:Int)^2*((K:Int)*6) := by
    have z0 : (0:E)<(10000:E)^2 := by
      have p : (0:E)<10000 := by grind only
      exact CubicLogFactorial.pow_pos_explicit _ p 2
    have N0 : 0<N := by rw [hN]; exact OrderedRing.mul_pos (by grind only) k0
    have t := OrderedRing.mul_lt_mul_of_pos_left gridBig z0
    have u := OrderedRing.mul_lt_mul_of_pos_right cst.capacity N0
    have v : (10000:E)^2*(r*s)<36*(1689:E)^2*N := by grind only
    let A : Nat := 10000^2*(R*(S2+5))
    let B : Nat := 36*1689^2*(K*6)
    have e : (A:E)<(B:E) := by
      simp only [A,B,Semiring.natCast_mul,Semiring.natCast_pow,Semiring.natCast_eq_ofNat 10000,
        Semiring.natCast_eq_ofNat 36,Semiring.natCast_eq_ofNat 1689,Semiring.natCast_eq_ofNat 6]
      rw [CommSemiring.mul_comm (K:E) 6,←hN]
      change (10000:E)^2*(r*s)<36*(1689:E)^2*N
      exact v
    have int := Int.ofNat_lt.mpr (OrderedRing.lt_of_natCast_lt_natCast (R:=E) _ _ e)
    have c10000 : ((10000:Nat):Int)=10000 := by decide
    have c36 : ((36:Nat):Int)=36 := by decide
    have c1689 : ((1689:Nat):Int)=1689 := by decide
    have c6 : ((6:Nat):Int)=6 := by decide
    simpa only [A,B,Int.natCast_mul,Int.natCast_pow,c10000,c36,c1689,c6] using int
  have RSub : ((R-1:Nat):E)=r-1 := cast_nat_sub_one R (by omega)
  have SSub : (((S2+5:Nat)-1:Nat):E)=s-1 := cast_nat_sub_one (S2+5) (by omega)
  have w : (((R-1)*m+((S2+5)-1):Nat):E)*(2:E)⁻¹*(K:E)⁻¹<widthScale := by
    simp only [Semiring.natCast_add,Semiring.natCast_mul,RSub,SSub]
    change ((r-1)*M+(s-1))*(2:E)⁻¹*k⁻¹<widthScale
    have two : (0:E)<2 := by grind only
    have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
    have ik := Field.inv_mul_cancel (Preorder.ne_of_gt k0)
    have ix := Field.mul_inv_cancel (Preorder.ne_of_gt cst.x0_pos)
    have H : (r-1)*M+(s-1)<(r₀+sPlus*(x₀:E)⁻¹)*mx := by
      have a := OrderedRing.mul_lt_mul_of_pos_right rprev M0
      have b := OrderedRing.mul_lt_mul_of_pos_right xh (Field.IsOrdered.inv_pos_iff.mpr cst.x0_pos)
      rw [ix] at b
      have mpos := OrderedRing.mul_pos cst.sp_pos M0
      have d := OrderedRing.mul_lt_mul_of_pos_left b mpos
      grind only
    have z : (0:E)<r₀+sPlus*(x₀:E)⁻¹ := by
      have t := cst.r0_pos
      have u := OrderedRing.mul_pos cst.sp_pos (Field.IsOrdered.inv_pos_iff.mpr cst.x0_pos)
      grind only
    have j := OrderedRing.mul_le_mul_of_nonneg_left kmx (Preorder.le_of_lt z)
    have J : (r-1)*M+(s-1)<(r₀+sPlus*(x₀:E)⁻¹)*(k*c₀) := Preorder.lt_of_lt_of_le H j
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos two k0)).mp
    have leftId : ((r-1)*M+(s-1))*(2:E)⁻¹*k⁻¹*(2*k)=((r-1)*M+(s-1)) := by
      calc
        _ = ((r-1)*M+(s-1))*(2*(2:E)⁻¹)*(k⁻¹*k) := by grind only
        _ = _ := by rw [i2,ik,Semiring.mul_one,Semiring.mul_one]
    have rightId : widthScale*(2*k)=(r₀+sPlus*(x₀:E)⁻¹)*(k*c₀) := by
      unfold widthScale
      calc
        _ = (r₀+sPlus*(x₀:E)⁻¹)*(k*c₀)*(2*(2:E)⁻¹) := by grind only
        _ = _ := by rw [i2,Semiring.mul_one]
    rwa [leftId,rightId]
  refine ⟨R2,kNat,S20,sM,rank,cap,slotProof,rUp,sUp,?_,Preorder.le_of_lt gridSmall,w⟩
  have e : ((R*(S2+5):Nat):E)=r*s := by simp only [Semiring.natCast_mul,r,s]
  rw [e]
  exact Preorder.le_of_lt gridBig

#print axioms exact_geometric_constants
#print axioms cast_nat_sub_one
#print axioms derive_750_geometry
end CubicGeometry750
