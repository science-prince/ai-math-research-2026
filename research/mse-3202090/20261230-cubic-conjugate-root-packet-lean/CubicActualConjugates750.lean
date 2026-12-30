
namespace CubicActualConjugates750
open Lean.Grind Std CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude CubicMagnitudeLimit CubicSpecificRoots
  CubicCardano750
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E F : Type} [Field E] [Field F] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The interface needed from the ordinary complex field, restricted to
    real scalars, complex conjugation, and the standard norm square. -/
structure ComplexOps (φ : E→F) (conj : F→F) (mag : F→E) (J : F) : Prop where
  iSquare : J*J= -1
  iConj : conj J= -J
  realConj : ∀ x,conj (φ x)=φ x
  conj_add : ∀ a b,conj (a+b)=conj a+conj b
  conj_mul : ∀ a b,conj (a*b)=conj a*conj b
  conj_inv : ∀ a,conj a⁻¹=(conj a)⁻¹
  norm_conj : ∀ a,mag (conj a)=mag a
  multiply_conj : ∀ a,a*conj a=φ (mag a*mag a)
  real_positive_mag : ∀ x,0≤x→mag (φ x)=x

theorem cast_two_embedding (φ : E→F) (hf : Embedding φ) : φ (2:E)=(2:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 2

theorem cast_three_embedding (φ : E→F) (hf : Embedding φ) : φ (3:E)=(3:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 3

theorem cast_four_embedding (φ : E→F) (hf : Embedding φ) : φ (4:E)=(4:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 4

theorem complex_two_nonzero (φ : E→F) (hf : Embedding φ) : (2:F)≠0 := by
  intro e
  rw [←cast_two_embedding φ hf,←hf.zero] at e
  have f := hf.inj e
  have one := OrderedRing.zero_lt_one (R:=E)
  grind only

theorem conj_eval_int (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (J : F)
    (cx : ComplexOps φ conj mag J) (A : C) (z : F) :
    conj (evalInt A z)=evalInt A (conj z) := by
  have cast (n : Int) : conj (n:F)=(n:F) := by
    rw [←hf.int n,cx.realConj]
  simp only [evalInt,evalAt,cx.conj_add,cx.conj_mul,cast]

theorem conj_actual_upper (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (J : F)
    (cx : ComplexOps φ conj mag J) (u v : E) :
    conj (upperRoot (φ u) (φ v) J)=lowerRoot (φ u) (φ v) J := by
  have c2 : conj (2:F)=2 := by rw [←cast_two_embedding φ hf,cx.realConj]
  simp only [upperRoot,lowerRoot,cx.conj_mul,cx.conj_add,cx.conj_inv,cx.realConj,cx.iConj,c2]
  grind only

structure CubicRoots (q : Nat) (φ : E→F) (mag : F→E) where
  t : E
  u : E
  x : F
  y : F
  z : F
  tmin : (750:E)≤t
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
theorem construct_cubic_packet (rad : RealRadicals (E:=E)) (q : Nat) (q750 : (750:E)^3≤(q:E))
    (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (hm : Magnitude mag) (J : F)
    (cx : ComplexOps φ conj mag J) : Nonempty (CubicRoots q φ mag) := by
  obtain ⟨t,u,v,t750,tu,v0,tEq,uEq,vEq⟩ := obtain_positive_scales rad (q:E) q750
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
  refine ⟨⟨t,u,x,y,z,t750,tu,tEq,uEq,rfl,v1,v2,v3,rx,ry,rz,mReal,mY,mZ,?_⟩⟩
  intro A
  have h : conj (evalInt A y)=evalInt A z := by rw [conj_eval_int φ hf conj mag J cx,cy]
  have p := cx.multiply_conj (evalInt A y)
  rwa [h] at p

#print axioms cast_two_embedding
#print axioms cast_three_embedding
#print axioms cast_four_embedding
#print axioms complex_two_nonzero
#print axioms conj_eval_int
#print axioms conj_actual_upper
#print axioms construct_cubic_packet

end CubicActualConjugates750
