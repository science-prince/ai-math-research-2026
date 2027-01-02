
namespace CubicClosedNormLink

open Lean.Grind Std CubicSameActualMinor CubicCenterNormCancellation CubicActualRootValues
  CubicExponentialCentering CubicFiniteMagnitude CubicCanonicalArchCapacity
open CubicOrderCore (C norm)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

noncomputable def centeredAt {K L R S : Nat} (hL : 0<L) (exp : F→F) (ell lam ctr : F)
    (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) : F :=
  numericDet (centeredExpArray hL exp ell lam ctr 1 1 m cols) (completeChoices F (K*L))

def rTotal {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S) : Nat :=
  ((List.finRange (K*L)).map (fun j=>(cols j).1.val)).sum

def wTotal {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S) : Nat :=
  ((List.finRange (K*L)).map (fun j=>(cols j).2.val)).sum

theorem nat_total_cast {I : Type} (xs : List I) (v : I→Nat) :
    (((xs.map v).sum:Nat):F)=(xs.map (fun i=>(v i:F))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.natCast_zero]
  | cons j js ih => simp only [List.map_cons,List.sum_cons,Semiring.natCast_add,ih]

theorem same_minor_exact_center_prefactor {K L R S : Nat} (hL : 0<L)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S)
    (x ell lam ctr : F) (exp : F→F) (he : ExpLaws exp)
    (two : (2:F)≠0) (hnat : Function.Injective fun t : Nat=>(t:F))
    (h1 : exp ((m:F)*ell-lam)=alphaOne q U x) (h2 : exp ell=alphaTwo q s x) :
    minorAt hL q s U m cols x =
      exp (columnCenter L m (rTotal cols) (wTotal cols) ell lam)*centeredAt hL exp ell lam ctr m cols := by
  unfold minorAt centeredAt columnCenter rTotal wTotal
  rw [←h1,←h2,centered_exponential_determinant hL exp he ell lam ctr m cols two hnat]
  simp only [nat_total_cast]

/-- The lower bound for the product of all three *centered analytic*
    determinant values, with the same chosen columns and integer
    denominator. The three prefactors are cancelled in magnitude by
    squaring first; no branch claim for the sum of logarithms is used. -/
theorem same_centered_minor_norm_lower {K L R S : Nat}
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠0) (hq : (q:Int)%2=1) (hs : s=1∨s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (hU : norm q U=1) (nz : minorAt hL q s U m cols x≠0)
    (ell1 ell2 ell3 lam1 lam2 lam3 C : F)
    (exp : F→F) (he : ExpLaws exp) (mag : F→E) (hm : Magnitude mag)
    (two : (2:F)≠0) (hnat : Function.Injective fun t : Nat=>(t:F))
    (l1 : exp ((m:F)*ell1-lam1)=alphaOne q U x)
    (l2 : exp ((m:F)*ell2-lam2)=alphaOne q U y)
    (l3 : exp ((m:F)*ell3-lam3)=alphaOne q U z)
    (t1 : exp ell1=alphaTwo q s x)
    (t2 : exp ell2=alphaTwo q s y)
    (t3 : exp ell3=alphaTwo q s z) :
    ∃ D : Nat,b*D<a*(K*L)*L*S ∧
      1≤(q:E)^(2*D)*(mag (centeredAt hL exp ell1 lam1 C m cols)*
        mag (centeredAt hL exp ell2 lam2 C m cols)*
        mag (centeredAt hL exp ell3 lam3 C m cols)) := by
  obtain ⟨D,cap,yne,zne,lower⟩ := same_minor_magnitude_lower hK hL hR hS q s U m cols ci a b
    ha hb shape x y z hci hq0 hq hs hx hy hz hs1 hs2 hs3 nz mag hm
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Ring.intCast_natCast] using hs3
  have v1 := norm_alpha_one_values q U x y z hU hs1 hs2 hs3I
  have hqI : ((q:Int):F)≠0 := by simpa only [Ring.intCast_natCast] using hq0
  have v2 := norm_alpha_two_values q s x y z hs hs1 hs2 hs3I hqI
  have mul1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1 := by
    rwa [l1,l2,l3]
  have mul2 : exp ell1*exp ell2*exp ell3=1 := by rwa [t1,t2,t3]
  have m1 := same_minor_exact_center_prefactor hL q s U m cols x ell1 lam1 C exp he two hnat l1 t1
  have m2 := same_minor_exact_center_prefactor hL q s U m cols y ell2 lam2 C exp he two hnat l2 t2
  have m3 := same_minor_exact_center_prefactor hL q s U m cols z ell3 lam3 C exp he two hnat l3 t3
  have unit := triple_center_factors_mag_one L m (rTotal cols) (wTotal cols) hL two
    ell1 ell2 ell3 lam1 lam2 lam3 exp he mul1 mul2 mag hm
  have result := centered_norm_product _ _ _ _ _ _ _ _ _ mag hm m1 m2 m3 unit
  rw [result] at lower
  exact ⟨D,cap,lower⟩

#print axioms nat_total_cast
#print axioms same_minor_exact_center_prefactor
#print axioms same_centered_minor_norm_lower

end CubicClosedNormLink
