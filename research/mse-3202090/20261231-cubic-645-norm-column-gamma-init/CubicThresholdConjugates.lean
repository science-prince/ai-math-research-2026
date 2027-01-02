import CubicVerifiedRoots

namespace CubicThresholdConjugates

open Lean.Grind Std CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude CubicMagnitudeLimit
  CubicSpecificRoots CubicCardano750 CubicActualConjugates750 CubicRootAndPowerBounds

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E F : Type} [Field E] [Field F] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem positive_scales_at (rad : RealRadicals (E:=E)) (T q : E)
    (Tmin : (2:E)≤T) (qlarge : T^3≤q) :
    ∃ t u v : E, T≤t ∧ t<u ∧ 0<v ∧ t^3=q ∧ u*u*u-u=q ∧ v*v=3*u*u-4 := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have T0 : 0<T := by grind only
  have T1 : 1<T := by grind only
  have tc : (1:E)<T^3 := by
    simpa only [Semiring.one_pow] using cube_increasing (1:E) T (Preorder.le_of_lt one) T0 T1
  have q1 : (1:E)≤q := Preorder.le_of_lt (Preorder.lt_of_lt_of_le tc qlarge)
  have q0 := Preorder.lt_of_lt_of_le one q1
  obtain ⟨t,t0,te⟩ := rad.cbrt q (Preorder.le_of_lt q0)
  obtain ⟨u,u0,ue⟩ := cardano_positive rad q q1
  have t3 : t^3=q := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using te
  have th : T≤t := by
    by_cases tf : T≤t
    · exact tf
    · have e : t<T := by grind only
      have s := cube_increasing t T t0 T0 e
      rw [t3] at s
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt qlarge s))
  have tPos : 0<t := Preorder.lt_of_lt_of_le T0 th
  have eu : u^3-u=t^3 := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,t3] using ue
  have ut := (cubic_u_window t u tPos u0 eu).1
  have u2 : (2:E)<u := Preorder.lt_of_le_of_lt Tmin (Preorder.lt_of_le_of_lt th ut)
  have big := OrderedRing.mul_lt_mul_of_pos_right u2 u0
  have V0 : 0<3*u*u-4 := by grind only
  obtain ⟨v,v0,ve⟩ := rad.sqrt (3*u*u-4) (Preorder.le_of_lt V0)
  have vv : 0<v := by
    by_cases r : v=0
    · rw [r,Semiring.zero_mul] at ve
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ve] at V0))
    · grind only
  exact ⟨t,u,v,th,ut,vv,t3,ue,ve⟩

structure ThresholdRoots (T : E) (q : Nat) (φ : E→F) (mag : F→E) where
  t : E
  u : E
  x : F
  y : F
  z : F
  tmin : T≤t
  tl : t<u
  tCube : t^3=(q:E)
  uCubic : u*u*u-u=(q:E)
  anchored : x=φ (-u)
  v1 : x+y+z=0
  v2 : x*y+x*z+y*z= -1
  v3 : x*y*z= -(q:F)
  rx : x*x*x-x+(q:F)=0
  ry : y*y*y-y+(q:F)=0
  rz : z*z*z-z+(q:F)=0
  mag_real_root : mag x=u
  mag_upper2 : mag y*mag y=u*u-1
  mag_lower2 : mag z*mag z=u*u-1
  pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y))

/-- A real radical existence interface and ordinary complex operations
    actually construct the entire conjugate packet, including the
    common norm identity for every cubic order element. -/
theorem construct_threshold_packet (rad : RealRadicals (E:=E)) (T : E) (Tmin : (2:E)≤T)
    (q : Nat) (qlarge : T^3≤(q:E))
    (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (hm : Magnitude mag) (J : F)
    (cx : ComplexOps φ conj mag J) : Nonempty (ThresholdRoots T q φ mag) := by
  obtain ⟨t,u,v,tThresh,tu,v0,tEq,uEq,vEq⟩ := positive_scales_at rad T (q:E) Tmin qlarge
  let x := φ (-u)
  let y := upperRoot (φ u) (φ v) J
  let z := lowerRoot (φ u) (φ v) J
  have hU := congrArg φ uEq
  rw [hf.sub,hf.mul,hf.mul,hf.nat] at hU
  have hV := congrArg φ vEq
  rw [hf.mul,hf.sub,hf.mul,hf.mul,cast_three_embedding φ hf,cast_four_embedding φ hf] at hV
  have r := actual_cubic_split (q:F) (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hU hV
  rw [←map_neg φ hf] at r
  change x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -(q:F) ∧
    x*x*x-x+(q:F)=0 ∧ y*y*y-y+(q:F)=0 ∧ z*z*z-z+(q:F)=0 at r
  obtain ⟨v1,v2,v3,rx,ry,rz⟩ := r
  have u0 : 0<u := by
    have one := OrderedRing.zero_lt_one (R:=E)
    grind only
  have mReal : mag x=u := by
    unfold x
    rw [map_neg φ hf,mag_neg mag hm,cx.real_positive_mag _ (Preorder.le_of_lt u0)]
  have cy : conj y=z := conj_actual_upper φ hf conj mag J cx u v
  have yz : y*z=φ (u*u-1) := by
    rw [hf.sub,hf.mul,hf.one]
    exact (split_pair (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hV).2
  have mY : mag y*mag y=u*u-1 := by
    have p := cx.multiply_conj y
    rw [cy,yz] at p
    exact (hf.inj p).symm
  have mZ : mag z*mag z=u*u-1 := by
    rw [←cy,cx.norm_conj,mY]
  refine ⟨⟨t,u,x,y,z,tThresh,tu,tEq,uEq,rfl,v1,v2,v3,rx,ry,rz,mReal,mY,mZ,?_⟩⟩
  intro A
  have h : conj (evalInt A y)=evalInt A z := by rw [conj_eval_int φ hf conj mag J cx,cy]
  have p := cx.multiply_conj (evalInt A y)
  rwa [h] at p

theorem packet_645 (rad : RealRadicals (E:=E)) (q : Nat) (qlarge : (645:E)^3≤(q:E))
    (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (hm : Magnitude mag)
    (J : F) (cx : ComplexOps φ conj mag J) : Nonempty (ThresholdRoots (645:E) q φ mag) :=
  construct_threshold_packet rad 645 (by grind only) q qlarge φ hf conj mag hm J cx

#print axioms positive_scales_at
#print axioms construct_threshold_packet
#print axioms packet_645

end CubicThresholdConjugates
