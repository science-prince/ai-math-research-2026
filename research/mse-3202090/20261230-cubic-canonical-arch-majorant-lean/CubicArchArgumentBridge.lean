
namespace CubicArchArgumentBridge

open Lean.Grind Std CubicCanonicalArchCapacity CubicExponentialCentering CubicPermutationWindow
  CubicFiniteMagnitude CubicMagnitudeLimit CubicPermutationMajorant CubicDeterminantLimit
open CubicActualMajorant (argNorm)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

theorem tau_as_integer {K L : Nat} (hL : 0<L) (i : Fin (K*L)) (two : (2:F)≠0) :
    tau hL i=((CubicCapacity.cent L (rowPhase i):Int):F)*(2:F)⁻¹ := by
  have z := Ring.intCast_add (α:=F) 1 1
  change ((2:Int):F)=((1:Int):F)+((1:Int):F) at z
  rw [Ring.intCast_one] at z
  have iTwo : ((2:Int):F)=(2:F) := by grind only
  simp only [tau,phaseAvg,CubicCapacity.cent,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,
    Ring.intCast_natCast,Ring.intCast_one,iTwo]
  change (rowPhase i:F)-((L:F)-1)*(2:F)⁻¹ =
    ((2:F)*(rowPhase i:F)-(L:F)+1)*(2:F)⁻¹
  have g := Field.mul_inv_cancel two
  grind only

def phaseDot {K L : Nat} (hL : 0<L) (v : Fin (K*L)→Nat) (p : SignedPermutation (K*L)) : F :=
  ((List.finRange (K*L)).map (fun i=>tau hL i*(v (p.fn i):F))).sum

theorem phase_dot_as_integer {K L : Nat} (hL : 0<L) (v : Fin (K*L)→Nat)
    (p : SignedPermutation (K*L)) (two : (2:F)≠0) :
    (phaseDot hL v p:F)=((doubledCenter L rowPhase v p:Int):F)*(2:F)⁻¹ := by
  unfold phaseDot doubledCenter
  rw [scalar_int_sum,←CubicDeterminantListLaws.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i hi
  rw [tau_as_integer hL i two,Ring.intCast_mul,Ring.intCast_natCast]
  change (((CubicCapacity.cent L (rowPhase i):Int):F)*(2:F)⁻¹)*(v (p.fn i):F)=
    (((CubicCapacity.cent L (rowPhase i):Int):F)*(v (p.fn i):F))*(2:F)⁻¹
  grind only

def columnZ {K L : Nat} (r w : Fin (K*L)→Nat) (m : Nat) (C : F) (j : Fin (K*L)) : F :=
  ((r j*m+w j:Nat):F)-C

theorem main_arg_center {K L : Nat} (hL : 0<L) (r w : Fin (K*L)→Nat) (m : Nat) (C ell : F)
    (p : SignedPermutation (K*L)) (two : (2:F)≠0) :
    argValue (fun i=>tau hL i*ell) (columnZ r w m C) p =
      ((m:F)*phaseDot hL r p+phaseDot hL w p)*ell := by
  have eq : (fun i=>tau hL i*ell*columnZ r w m C (p.fn i)) =
      fun i=>((m:F)*(tau hL i*(r (p.fn i):F))+tau hL i*(w (p.fn i):F)+(-C)*tau hL i)*ell := by
    funext i
    simp only [columnZ,Semiring.natCast_add,Semiring.natCast_mul]
    grind only
  unfold argValue phaseDot
  rw [eq]
  simp only [CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_left,tau_total_zero hL two,Semiring.mul_zero,Semiring.add_zero]

theorem error_arg_center {K L : Nat} (hL : 0<L) (r : Fin (K*L)→Nat) (lam : F)
    (p : SignedPermutation (K*L)) :
    argValue (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p = phaseDot hL r p*(-lam) := by
  have eq : (fun i=> -(tau hL i*lam)*(r (p.fn i):F))=
      fun i=>(tau hL i*(r (p.fn i):F))*(-lam) := by funext i; grind only
  unfold argValue phaseDot
  rw [eq,CubicDeterminantListLaws.sum_map_mul_right]

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem cast_nat_strict {a b : Nat} (h : a<b) : (a:E)<(b:E) := by
  have e : (a+1)+(b-(a+1))=b := Nat.add_sub_of_le h
  have t := congrArg (fun j : Nat=>(j:E)) e
  simp only [Semiring.natCast_add,Semiring.natCast_one] at t
  have u := OrderedRing.natCast_nonneg (R:=E) (a:=b-(a+1))
  have one := OrderedRing.zero_lt_one (R:=E)
  grind only

def geometricG (a b K L T : Nat) : E :=
  ((a:E)*(b:E)⁻¹)*((K*L:Nat):E)*(L:E)*(T:E)*(2:E)⁻¹

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem mag_two (mag : F→E) (hm : Magnitude mag) : mag (2:F)=(2:E) := by
  have h := hm.naturals (1+1)
  simp only [Semiring.natCast_add,Semiring.natCast_one] at h
  have f : (2:F)=1+1 := by grind only
  have e : (2:E)=1+1 := by grind only
  rw [f,e]
  exact h

theorem mag_phase_dot_bound {K L : Nat} (mag : F→E) (hm : Magnitude mag)
    (hL : 0<L) (v : Fin (K*L)→Nat) (p : SignedPermutation (K*L)) (two : (2:F)≠0)
    (a b T : Nat) (hb : 0<b)
    (hCap : b*(doubledCenter L rowPhase v p).natAbs<a*(K*L)*L*T) :
    mag (phaseDot hL v p) < geometricG a b K L T := by
  rw [phase_dot_as_integer hL v p two,hm.multiply,magnitude_int_cast mag hm,hm.inverse,mag_two mag hm]
  unfold geometricG
  have bpos : (0:E)<(b:E) := by
    have h : ((0:Nat):E)<(b:E) := cast_nat_strict hb
    rwa [Semiring.natCast_zero] at h
  have invB := Field.mul_inv_cancel (Preorder.ne_of_gt bpos)
  have h0 : 0<(2:E) := by have h := OrderedRing.zero_lt_one (R:=E); grind only
  have calcB : (b:E)*(((a:E)*(b:E)⁻¹)*((K*L:Nat):E)*(L:E)*(T:E))=
      (a:E)*((K*L:Nat):E)*(L:E)*(T:E) := by grind only
  have hs : (b:E)*((doubledCenter L rowPhase v p).natAbs:E)<
      (a:E)*((K*L:Nat):E)*(L:E)*(T:E) := by
    have h : ((b*(doubledCenter L rowPhase v p).natAbs:Nat):E)<((a*(K*L)*L*T:Nat):E) :=
      cast_nat_strict hCap
    simp only [Semiring.natCast_mul] at h ⊢
    exact h
  rw [←calcB] at hs
  exact OrderedRing.mul_lt_mul_of_pos_right
    ((Field.IsOrdered.mul_lt_mul_iff_of_pos_left bpos).mp hs)
    (Field.IsOrdered.inv_pos_iff.mpr h0)

theorem actual_argument_capacity {K L R S : Nat} (mag : F→E) (hm : Magnitude mag)
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (cols : Fin (K*L)→Fin R×Fin S) (hc : Function.Injective cols) (p : SignedPermutation (K*L))
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (m : Nat) (C ell lam : F) (two : (2:F)≠0) :
    let r := fun j : Fin (K*L)=>(cols j).1.val
    let w := fun j : Fin (K*L)=>(cols j).2.val
    argNorm mag (fun i=>tau hL i*ell) (columnZ r w m C) p≤
      mag ell*((m:E)*geometricG a b K L R+geometricG a b K L S) ∧
    argNorm mag (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p≤mag lam*geometricG a b K L R := by
  dsimp
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  have caps := column_capacity_coordinate cols hc p a b ha hb hK hL hR hS shape
  have Rcap := mag_phase_dot_bound mag hm hL r p two a b R hb caps.1
  have Scap := mag_phase_dot_bound mag hm hL w p two a b S hb caps.2
  change mag (argValue (fun i=>tau hL i*ell) (columnZ r w m C) p)≤_ ∧
    mag (argValue (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p)≤_
  rw [main_arg_center hL r w m C ell p two,error_arg_center hL r lam p,
    hm.multiply,hm.multiply,mag_neg mag hm]
  constructor
  · have h := hm.sum_le ((m:F)*phaseDot hL r p) (phaseDot hL w p)
    rw [hm.multiply,hm.naturals] at h
    have u := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt Rcap)
      (OrderedRing.natCast_nonneg (R:=E) (a:=m))
    have v := IsPreorder.le_trans _ _ _ h (OrderedAdd.add_le_add u (Preorder.le_of_lt Scap))
    rw [CommSemiring.mul_comm (mag ell)]
    exact OrderedRing.mul_le_mul_of_nonneg_right v (hm.nonnegative ell)
  · rw [CommSemiring.mul_comm (mag lam)]
    exact OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt Rcap) (hm.nonnegative lam)

#print axioms tau_as_integer
#print axioms phase_dot_as_integer
#print axioms main_arg_center
#print axioms error_arg_center
#print axioms cast_nat_strict
#print axioms mag_two
#print axioms mag_phase_dot_bound
#print axioms actual_argument_capacity

end CubicArchArgumentBridge
