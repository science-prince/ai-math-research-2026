import Init

namespace Cubic645TangentTable

def rowData (r : Fin 3) : List Int :=
  if r.val=0 then [111705,-225433,-504057,-749287,-970637,-1173182,-1360285,-1534197,-1696576,-1848751,-1991685]
  else if r.val=1 then [1005340,843204,696584,562667,439606,326078,220956,123422,32894,-51320,-129523]
  else [2792609,2727030,2667924,2614688,2566921,2524165,2486188,2452606,2423227,2397839,2376174]

def node (r : Fin 3) (i : Fin 11) : Int := (rowData r).getD i.val 0


end Cubic645TangentTable

namespace Cubic645TangentNumerics

open Cubic645TangentTable

def vData (r : Fin 3) : List Nat :=
  if r.val=0 then [135,218,269,309,344,374,402,428,452,475,496]
  else if r.val=1 then [406,446,480,511,539,564,588,611,632,653,672]
  else [676,702,725,748,769,790,809,828,846,863,880]

def aData (r : Fin 3) : List Nat :=
  if r.val=0 then [2002480500,1523260216,1313043899,1174414002,1067113621,983499481,911303190,848632083,794073099,744440474,701179352]
  else if r.val=1 then [901402119,807436326,733969175,671385688,618039708,572701027,531028331,492658319,458865884,426178149,397496938]
  else [391562202,353821874,321583624,290352301,262664309,235722333,211956361,188742124,167235919,147340587,127833371]

def vNum (r : Fin 3) (j : Fin 11) : Nat := (vData r).getD j.val 0

def aNum (r : Fin 3) (j : Fin 11) : Nat := (aData r).getD j.val 0

def tDen : Nat := 8000000000

theorem node_positive : ∀ (r : Fin 3) (j : Fin 11),
    0<aNum r j ∧ aNum r j<tDen ∧ 0<vNum r j ∧ vNum r j≤1000 := by
  decide +kernel

def tangentShift (r : Fin 3) (j : Fin 11) : Nat :=
  1579*(2*r.val+1)*vNum r j + 200000*j.val

def tangentNumeratorLeft (r : Fin 3) (j : Fin 11) : Int :=
  -(j.val:Int)*((aNum r j:Int)+1000000000)*558*1000000*(vNum r j:Int)^2+
    25*(tangentShift r j:Int)^2*5000000000

def tangentNumeratorRight (r : Fin 3) (j : Fin 11) : Int :=
  node r j * 5000000000*558*(vNum r j:Int)^2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
theorem node_tangent_caps : ∀ (r : Fin 3) (j : Fin 11),
  tangentNumeratorLeft r j<tangentNumeratorRight r j := by
  decide +kernel


end Cubic645TangentNumerics


namespace Cubic645SymbolicTangent

open Lean.Grind Std Cubic645TangentNumerics Cubic645TangentTable
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def tangentHeight (r : Fin 3) (j : Fin 11) : E :=
  (-(j.val:E)*((aNum r j:E)+1000000000))*(5000000000:E)⁻¹+
    (25*(tangentShift r j:E)^2)*((558:E)*1000000*(vNum r j:E)^2)⁻¹

private theorem positive_nat {n : Nat} (h : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n h

private theorem cast_strict (a b : Int) (h : a<b) : (a:E)<(b:E) := by
  have p : 0<(b-a).toNat := by omega
  have e := positive_nat (E:=E) p
  rw [←Ring.intCast_natCast,Int.toNat_of_nonneg (by omega),Ring.intCast_sub] at e
  grind only

private theorem clear_two (x y a b : E) (a0 : a≠0) (b0 : b≠0) :
    (x*a⁻¹+y*b⁻¹)*(a*b)=x*b+y*a := by
  have ai := Field.inv_mul_cancel a0
  have bi := Field.inv_mul_cancel b0
  calc
    _ = x*b*(a⁻¹*a)+y*a*(b⁻¹*b) := by grind only
    _ = _ := by rw [ai,bi,Semiring.mul_one,Semiring.mul_one]

theorem tangent_height_certified (r : Fin 3) (j : Fin 11) :
    tangentHeight (E:=E) r j<(node r j:E)*(1000000:E)⁻¹ := by
  let A : E := 5000000000
  let B : E := 558*((vNum r j:E)^2)
  let H : E := 1000000
  let X : E := -(j.val:E)*((aNum r j:E)+1000000000)
  let Y : E := 25*(tangentShift r j:E)^2
  let Z : E := (node r j:E)
  have a0 : 0<A := by dsimp only [A]; grind only
  have h0 : 0<H := by dsimp only [H]; grind only
  have vp : (0:E)<(vNum r j:E) := positive_nat (node_positive r j).2.2.1
  have B0 : 0<B := by
    have p := OrderedRing.mul_pos vp vp
    have q := OrderedRing.mul_pos (show (0:E)<558 by grind only) p
    dsimp only [B]
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using q
  have HB0 := OrderedRing.mul_pos h0 B0
  have den : 0<A*(H*B) := OrderedRing.mul_pos a0 HB0
  have Hcancel := Field.inv_mul_cancel (Preorder.ne_of_gt h0)
  have hh : tangentHeight (E:=E) r j=X*A⁻¹+Y*(H*B)⁻¹ := by
    unfold tangentHeight
    have q : (558:E)*1000000*(vNum r j:E)^2=H*B := by dsimp only [H,B]; grind only
    rw [q]
  have lhs : tangentHeight (E:=E) r j*(A*(H*B))=(tangentNumeratorLeft r j:E) := by
    rw [hh,clear_two _ _ _ _ (Preorder.ne_of_gt a0) (Preorder.ne_of_gt HB0)]
    unfold tangentNumeratorLeft
    dsimp only [A,H,B,X,Y]
    simp only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_neg,Ring.intCast_ofNat,
      Semiring.natCast_eq_ofNat]
    grind only
  have rhs : (Z*H⁻¹)*(A*(H*B))=(tangentNumeratorRight r j:E) := by
    have q : (Z*H⁻¹)*(A*(H*B))=Z*A*B*(H⁻¹*H) := by grind only
    rw [q,Hcancel,Semiring.mul_one]
    unfold tangentNumeratorRight
    dsimp only [Z,A,B]
    simp only [Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_ofNat,Semiring.natCast_eq_ofNat]
    grind only
  change tangentHeight (E:=E) r j<Z*H⁻¹
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right den).mp
  rw [lhs,rhs]
  exact cast_strict _ _ (node_tangent_caps r j)

#print axioms tangent_height_certified

end Cubic645SymbolicTangent


namespace Cubic645PortablePotential

open Lean.Grind Std
open Cubic645TangentNumerics Cubic645TangentTable
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

structure LogLaws (ln : E→E) : Prop where
  multiply : ∀ a b,0<a→0<b→ln (a*b)=ln a+ln b
  sub_one_upper : ∀ a,0<a→ln a≤a-1

def phase (r : Fin 3) : E := (2*(r.val:E)+1)*(2:E)⁻¹
def dpoint (j : Fin 11) : E := (j.val:E)*(10:E)⁻¹
def vpoint (r : Fin 3) (j : Fin 11) : E := (vNum r j:E)*(1000:E)⁻¹
def Aco : E := (1579:E)*(500:E)⁻¹
def Cco : E := (279:E)*(50:E)⁻¹

def potential (ln : E→E) (d τ v : E) : E := 2*d*ln v+Aco*τ*v-Cco*v^2

private theorem pos_nat {n : Nat} (h : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using
    OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n h

private theorem nonneg_rat (n : Nat) (d : E) (hd : 0<d) :
    0≤(n:E)*d⁻¹ := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hd))

theorem node_anchor_positive (r : Fin 3) (j : Fin 11) : (0:E)<vpoint r j := by
  exact OrderedRing.mul_pos (pos_nat (node_positive r j).2.2.1)
    (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:E)<1000))

theorem log_tangent (ln : E→E) (h : LogLaws ln) (u v : E) (up : 0<u) (vp : 0<v) :
    ln v≤ln u+v*u⁻¹-1 := by
  have zpos := OrderedRing.mul_pos vp (Field.IsOrdered.inv_pos_iff.mpr up)
  have m := h.multiply (v*u⁻¹) u zpos up
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt up),Semiring.mul_one] at m
  have b := h.sub_one_upper _ zpos
  grind only

theorem quadratic_vertex (B C v : E) (cp : 0<C) :
    B*v-C*v^2≤B^2*((4*C)⁻¹) := by
  let t := B-2*C*v
  let den := 4*C
  have denp : 0<den := OrderedRing.mul_pos (by grind only : (0:E)<4) cp
  have ic := Field.inv_mul_cancel (Preorder.ne_of_gt denp)
  have nonneg : 0≤t*t := by
    by_cases h : 0≤t
    · exact OrderedRing.mul_nonneg h h
    · have e : t<0 := by grind only
      exact Preorder.le_of_lt (OrderedRing.mul_pos_of_neg_of_neg e e)
  have h : B^2-(B*v-C*v^2)*den=t*t := by dsimp only [den,t]; grind only
  change B*v-C*v^2≤B^2*den⁻¹
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denp).mp
  rw [Semiring.mul_assoc,ic,Semiring.mul_one]
  grind only

private theorem two_degree (j : Fin 11) : (2:E)*dpoint j=(j.val:E)*(5:E)⁻¹ := by
  have z := Field.mul_inv_cancel (by grind only : (2:E)≠0)
  have h : (10:E)=2*5 := by grind only
  unfold dpoint
  rw [h,Field.inv_mul]
  grind only

private theorem log_anchor_scaled (r : Fin 3) (j : Fin 11) :
    (2:E)*dpoint j*(-(aNum r j:E)*(1000000000:E)⁻¹-1)=
      (-(j.val:E)*((aNum r j:E)+1000000000))*(5000000000:E)⁻¹ := by
  have a := Field.mul_inv_cancel (by grind only : (1000000000:E)≠0)
  have h : -(aNum r j:E)*(1000000000:E)⁻¹-1=
      (-((aNum r j:E)+1000000000))*(1000000000:E)⁻¹ := by grind only
  rw [two_degree, h]
  have e : (5000000000:E)=(5:E)*1000000000 := by grind only
  rw [e,Field.inv_mul]
  grind only

private theorem slope_phase (r : Fin 3) : (Aco:E)*phase r=
    ((1579:E)*(2*(r.val:E)+1))*(1000:E)⁻¹ := by
  unfold Aco phase
  rw [show (1000:E)=(500:E)*2 by grind only,Field.inv_mul]
  grind only

private theorem slope_degree (r : Fin 3) (j : Fin 11) :
    (2:E)*dpoint j*(vpoint r j)⁻¹=(200*(j.val:E))*(vNum r j:E)⁻¹ := by
  rw [two_degree]
  unfold vpoint
  rw [Field.inv_mul,Field.inv_inv]
  have a := Field.inv_mul_cancel (by grind only : (5:E)≠0)
  have e : (1000:E)=(5:E)*200 := by grind only
  have k : (5:E)⁻¹*1000=200 := by
    rw [e,←Semiring.mul_assoc,a,Semiring.one_mul]
  grind only

private theorem slope_combined (r : Fin 3) (j : Fin 11) :
    (Aco:E)*phase r+2*dpoint j*(vpoint r j)⁻¹=
      (tangentShift r j:E)*(1000:E)⁻¹*(vNum r j:E)⁻¹ := by
  let R : E := r.val
  let J : E := j.val
  let V : E := vNum r j
  have vp : 0<V := pos_nat (node_positive r j).2.2.1
  have u := Field.mul_inv_cancel (Preorder.ne_of_gt vp)
  have a := Field.mul_inv_cancel (by grind only : (1000:E)≠0)
  have k : (200000:E)*(1000:E)⁻¹=200 := by grind only
  have S :
      (tangentShift r j:E)=(1579*(2*R+1))*V+200000*J := by
    unfold tangentShift
    simp only [Semiring.natCast_add,Semiring.natCast_mul,R,J,V]
    simp only [Semiring.natCast_eq_ofNat]
  rw [slope_phase,slope_degree,S]
  change ((1579:E)*(2*R+1))*(1000:E)⁻¹+(200*J)*V⁻¹=_
  grind only

private theorem double_quadratic_inverse : ((4:E)*Cco)⁻¹=(25:E)*(558:E)⁻¹ := by
  have a := Field.mul_inv_cancel (by grind only : (2:E)≠0)
  have h : (4:E)*Cco=(558:E)*(25:E)⁻¹ := by
    unfold Cco
    rw [show (50:E)=(2:E)*25 by grind only,Field.inv_mul]
    grind only
  rw [h,Field.inv_mul,Field.inv_inv,CommSemiring.mul_comm]

private theorem slope_square_scaled (r : Fin 3) (j : Fin 11) :
    ((Aco:E)*phase r+2*dpoint j*(vpoint r j)⁻¹)^2*((4:E)*Cco)⁻¹ =
      (25*(tangentShift r j:E)^2)*((558:E)*1000000*(vNum r j:E)^2)⁻¹ := by
  rw [slope_combined,double_quadratic_inverse]
  have h : (1000000:E)=(1000:E)*(1000:E) := by grind only
  rw [h,Field.inv_mul,Field.inv_mul,Field.inv_mul]
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Field.inv_mul]
  grind only

theorem potential_at_node (ln : E→E) (h : LogLaws ln) (r : Fin 3) (j : Fin 11)
    (hl : ln (vpoint r j)≤ -(aNum r j:E)*(1000000000:E)⁻¹) (v : E) (vp : 0<v) :
    potential ln (dpoint j) (phase r) v≤(node r j:E)*(1000000:E)⁻¹ := by
  let d := dpoint (E:=E) j
  let τ := phase (E:=E) r
  let u := vpoint (E:=E) r j
  let w : E := -(aNum r j:E)*(1000000000:E)⁻¹
  let B : E := Aco*τ+2*d*u⁻¹
  have up := node_anchor_positive (E:=E) r j
  have dp : 0≤d := nonneg_rat _ _ (by grind only : (0:E)<10)
  have cpos : (0:E)<Cco := OrderedRing.mul_pos (by grind only)
    (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:E)<50))
  have logb := log_tangent ln h u v up vp
  have lc : ln v≤w+v*u⁻¹-1 := by
    change ln u≤w at hl
    grind only
  have sc := OrderedRing.mul_le_mul_of_nonneg_left lc
    (OrderedRing.mul_nonneg (by grind only : (0:E)≤2) dp)
  have ma : 2*d*(w+v*u⁻¹-1)+(Aco:E)*τ*v-Cco*v^2=
      2*d*(w-1)+(B*v-Cco*v^2) := by dsimp only [B]; grind only
  have lt1 : potential ln d τ v≤2*d*(w-1)+(B*v-Cco*v^2) := by
    rw [←ma]
    unfold potential
    grind only
  refine le_of_lt ?_
  refine Preorder.lt_of_le_of_lt lt1 ?_
  refine Preorder.lt_of_le_of_lt
    (OrderedAdd.add_le_add (IsPreorder.le_refl _) (quadratic_vertex B Cco v cpos)) ?_
  have b :
      2*d*(w-1)+B^2*((4:E)*Cco)⁻¹=Cubic645SymbolicTangent.tangentHeight (E:=E) r j := by
    dsimp only [d,w,B,τ,u]
    rw [log_anchor_scaled,slope_square_scaled]
    rfl
  rw [b]
  exact Cubic645SymbolicTangent.tangent_height_certified r j

#print axioms log_tangent
#print axioms quadratic_vertex
#print axioms potential_at_node

end Cubic645PortablePotential
