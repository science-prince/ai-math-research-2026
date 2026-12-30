
namespace CubicSameActualMinor

open Lean.Grind Std CubicOrderCore CubicActualRootValues CubicCanonicalArchCapacity
  CubicCanonicalNorm CubicExponentialCentering CubicActualSelectedMinor CubicFiniteMagnitude
open CubicSyntheticRoots (numericDet pascalChoose)
open CubicCompletePermutations (completePerms complete_perms_nonempty)
open CubicNumericActualDet (completeChoices)
open CubicPermutationMajorant (magnitude_int_cast)
open CubicArchArgumentBridge (cast_nat_strict)

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

def canonicalCoef {K L R S : Nat} (m : Nat) (cols : Fin (K*L)→Fin R×Fin S)
    (i j : Fin (K*L)) : Int :=
  (pascalChoose ((cols j).1.val*m+(cols j).2.val) (rowDegree i):Int)

noncomputable def minorAt {K L R S : Nat} (hL : 0<L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (x : F) : F :=
  numericDet (fun i j=>laurentEntry hL pascalChoose (alphaOne q U x) (alphaTwo q s x) m i (cols j))
    (completeChoices F (K*L))

theorem literal_entry_in_raw_expansion {K L R S : Nat}
    (hL : 0<L) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (A B : F) (i j : Fin (K*L)) :
    laurentEntry hL pascalChoose A B m i (cols j) =
      rawLaurentArray (canonicalCoef m cols) rowPhase (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)
        A B i j := by
  simp only [laurentEntry,rawLaurentArray,canonicalCoef,decodeRow,rowDegree,rowPhase,Ring.intCast_natCast,
    CommSemiring.mul_pow]
  rw [←integer_power_mul,←integer_power_mul,Nat.mul_comm (cols j).1.val (i.val%L),
    Nat.mul_comm (cols j).2.val (i.val%L),Semiring.mul_assoc]

theorem equivalent_signed_minor_at {K L R S : Nat} (hL : 0<L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (x : F) :
    minorAt hL q s U m cols x =
      signedArrayValue (canonicalCoef m cols) rowPhase (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)
        (alphaOne q U x) (alphaTwo q s x) (completePerms (K*L)) := by
  unfold minorAt
  simp only [literal_entry_in_raw_expansion hL m cols]
  exact numeric_det_equals_canonical_expansion (canonicalCoef m cols) rowPhase
    (fun j=>(cols j).1.val) (fun j=>(cols j).2.val) (alphaOne q U x) (alphaTwo q s x)
    (completePerms (K*L))

/-- The three values are now identified with the actual determinant,
    for the same selected columns and the complete signed list. -/
theorem exact_same_minor_norm {K L R S : Nat} (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (q s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Int) (ha : 0<a) (hb : 0<b)
    (shape : b^2*((R:Int)*(S:Int))<36*a^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠0) (hq : q%2=1) (hs : s=1∨s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠0) :
    ∃ D : Nat, ∃ N : Int, b*(D:Int)<a*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      minorAt hL q s U m cols y≠0 ∧ minorAt hL q s U m cols z≠0 ∧ 1≤N.natAbs ∧
      ((q^(2*D):Int):F)*(minorAt hL q s U m cols x*minorAt hL q s U m cols y*
        minorAt hL q s U m cols z)=(N:F) := by
  simp only [equivalent_signed_minor_at hL q s U m cols] at nz ⊢
  have h := actual_canonical_minor_norm q s (pow q U 3) K L R S (canonicalCoef m cols) b a
    cols ci (completePerms (K*L)) (complete_perms_nonempty (K*L)) hK hL hR hS ha hb shape
    x y z (alphaTwo q s x) (alphaTwo q s y) (alphaTwo q s z) hci hq hs hx hy hz hs1 hs2 hs3
    (alpha_two_cross q s x hs hx hq0) (alpha_two_cross q s y hs hy hq0)
    (alpha_two_cross q s z hs hz hq0)
  exact h nz

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- Real norm lower bound of the exact same minors, in multiplicative
    form, with no real logarithm, integer-root oracle or class group. -/
theorem same_minor_magnitude_lower {K L R S : Nat} (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠0) (hq : (q:Int)%2=1) (hs : s=1∨s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠0) (mag : F→E) (hm : Magnitude mag) :
    ∃ D : Nat, b*D<a*(K*L)*L*S ∧
      minorAt hL q s U m cols y≠0 ∧ minorAt hL q s U m cols z≠0 ∧
      1≤(q:E)^(2*D)*(mag (minorAt hL q s U m cols x)*mag (minorAt hL q s U m cols y)*
        mag (minorAt hL q s U m cols z)) := by
  have hqI : ((q:Int):F)≠0 := by simpa only [Ring.intCast_natCast] using hq0
  have hxI : x*x*x-x+((q:Int):F)=0 := by simpa only [Ring.intCast_natCast] using hx
  have hyI : y*y*y-y+((q:Int):F)=0 := by simpa only [Ring.intCast_natCast] using hy
  have hzI : z*z*z-z+((q:Int):F)=0 := by simpa only [Ring.intCast_natCast] using hz
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Ring.intCast_natCast] using hs3
  obtain ⟨D,N,cap,yne,zne,nabs,e⟩ := exact_same_minor_norm hK hL hR hS q s U m cols ci a b
    (by omega) (by omega) shape x y z hci hqI hq hs hxI hyI hzI hs1 hs2 hs3I nz
  refine ⟨D,?_,yne,zne,?_⟩
  · apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul] using cap
  · have v := congrArg mag e
    simp only [hm.multiply,Ring.intCast_pow,Ring.intCast_natCast,magnitude_pow mag hm,hm.naturals,
      magnitude_int_cast mag hm] at v
    rw [v,←Semiring.natCast_one]
    rcases Nat.lt_or_eq_of_le nabs with h|h
    · exact Preorder.le_of_lt (cast_nat_strict h)
    · rw [h]
      exact IsPreorder.le_refl _

#print axioms literal_entry_in_raw_expansion
#print axioms equivalent_signed_minor_at
#print axioms exact_same_minor_norm
#print axioms same_minor_magnitude_lower

end CubicSameActualMinor
