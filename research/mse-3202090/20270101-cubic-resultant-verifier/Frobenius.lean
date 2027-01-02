import GroupVerified
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace CubicFrobenius
open CubicInitCachedImage CubicForbiddenGroupBit

structure Trip where
  c0 : Nat
  c1 : Nat
  c2 : Nat

def bareOne : Trip := ⟨1,0,0⟩
def bareX : Trip := ⟨0,1,0⟩

/-- Multiply in (ℤ/ellℤ)[X]/(X^3-X-t). Only three small coefficients
    survive. There is no dependence on a candidate root's representation. -/
def mulTrip (ell t : Nat) (a b : Trip) : Trip :=
  let c3 := a.c1*b.c2+a.c2*b.c1
  let c4 := a.c2*b.c2
  ⟨(a.c0*b.c0+t*c3)%ell,
   (a.c0*b.c1+a.c1*b.c0+c3+t*c4)%ell,
   (a.c0*b.c2+a.c1*b.c1+a.c2*b.c0+c4)%ell⟩

def powTrip (ell t n : Nat) : Trip :=
  if h : n=0 then bareOne else
    let a := powTrip ell t (n/2)
    let sq := mulTrip ell t a a
    if n%2=0 then sq else mulTrip ell t sq bareX
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def denote {ell : Nat} (x : ZMod ell) (a : Trip) : ZMod ell :=
  (a.c0:ZMod ell) + (a.c1:ZMod ell)*x + (a.c2:ZMod ell)*x^2

theorem fourth {ell t : Nat} {x : ZMod ell} (hx : x^3=x+(t:ZMod ell)) :
    x^4=x^2+(t:ZMod ell)*x := by
  calc
    x^4 = x^3*x := by ring
    _ = _ := by rw [hx]; ring

theorem denote_mul {ell t : Nat} {x : ZMod ell} (hx : x^3=x+(t:ZMod ell))
    (a b : Trip) :
    denote x (mulTrip ell t a b)=denote x a*denote x b := by
  simp only [mulTrip,denote,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]
  linear_combination -((a.c1:ZMod ell)*b.c2+(a.c2:ZMod ell)*b.c1)*hx -
    ((a.c2:ZMod ell)*b.c2)*fourth hx

theorem denote_pow {ell t : Nat} {x : ZMod ell} (hx : x^3=x+(t:ZMod ell))
    (n : Nat) : denote x (powTrip ell t n)=x^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [powTrip]
    by_cases z : n=0
    · subst n
      simp [denote,bareOne]
    · have hlt : n/2<n := Nat.div_lt_self (Nat.pos_of_ne_zero z) (by decide)
      simp only [dif_neg z]
      by_cases even : n%2=0
      · simp only [if_pos even,denote_mul hx,ih _ hlt]
        rw [←pow_add,show n/2+n/2=n by omega]
      · have DX : denote x bareX=x := by simp [denote,bareX]
        simp only [if_neg even,denote_mul hx,ih _ hlt,DX]
        rw [←pow_add,←pow_succ,show n/2+n/2+1=n by omega]

/-- Determinant of multiplication by a+bX+cX² in the cubic quotient.
    The formula uses the cross product of the last two rows. -/
def obstruction {R : Type} [CommRing R] (t a b c : R) : R :=
  a*((a+c)^2-b*(b+t*c)) +
    t*c*((b+t*c)*c-b*(a+c)) +
    t*b*(b*b-c*(a+c))

theorem obstruction_zero {ell t : Nat} {x : ZMod ell}
    (a b c : ZMod ell) (hx : x^3=x+(t:ZMod ell))
    (h0 : a+b*x+c*x^2=0) :
    obstruction (t:ZMod ell) a b c=0 := by
  let v := (t:ZMod ell)
  have h1 : v*c+(a+c)*x+b*x^2=0 := by
    change x^3=x+v at hx
    linear_combination x*h0-c*hx
  have h2 : v*b+(b+v*c)*x+(a+c)*x^2=0 := by
    have h4 : x^4=x^2+v*x := fourth hx
    change x^3=x+v at hx
    linear_combination x^2*h0-b*hx-c*h4
  change obstruction v a b c=0
  unfold obstruction
  linear_combination ((a+c)^2-b*(b+v*c))*h0 +
    ((b+v*c)*c-b*(a+c))*h1 +
    (b*b-c*(a+c))*h2

def reject (ell t : Nat) : Bool :=
  let c := powTrip ell t ell
  decide (obstruction (t:ℤ) (c.c0:ℤ) ((c.c1:ℤ)-1) (c.c2:ℤ) % (ell:ℤ) ≠ 0)

theorem reject_no_root (ell t : Nat) (hp : ell.Prime) (ok : reject ell t=true)
    (x : ZMod ell) : x^3≠x+(t:ZMod ell) := by
  intro hx
  let _ : Fact ell.Prime := ⟨hp⟩
  let c := powTrip ell t ell
  have f : denote x c=x := (denote_pow hx ell).trans (ZMod.pow_card x)
  unfold denote at f
  have f0 : (c.c0:ZMod ell)+((c.c1:ZMod ell)-1)*x+(c.c2:ZMod ell)*x^2=0 := by
    linear_combination f
  have hd := obstruction_zero (c.c0:ZMod ell) ((c.c1:ZMod ell)-1) (c.c2:ZMod ell) hx f0
  let d := obstruction (t:ℤ) (c.c0:ℤ) ((c.c1:ℤ)-1) (c.c2:ℤ)
  have cast : (d:ZMod ell)=0 := by
    unfold d obstruction at *
    push_cast
    exact hd
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd d ell).mp cast
  have nz : d % (ell:ℤ) ≠ 0 := of_decide_eq_true ok
  exact nz (Int.emod_eq_zero_of_dvd dv)

theorem rejection_at_nat (ell t a : Nat) (hp : ell.Prime) (ok : reject ell t=true) :
    subtractMod (a^3) a ell≠t := by
  intro hit
  have z := subtractMod_add (a^3) a ell hp.pos
  rw [hit] at z
  have c := congrArg (fun n : Nat => (n:ZMod ell)) z
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_pow] at c
  exact reject_no_root ell t hp ok (a:ZMod ell) (c.symm.trans (add_comm _ _))

theorem ready_by_resultant (ell : Nat) (xs : List Nat) (hp : ell.Prime)
    (every : xs.all (reject ell)=true) : readyCompact ell (.listed xs)=true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp.one_lt,List.all_eq_true.mpr ?_⟩
  intro a _
  change (!xs.contains (subtractMod (a^3) a ell))=true
  by_cases h : xs.contains (subtractMod (a^3) a ell)=true
  · have v := List.all_eq_true.mp every _ (List.contains_iff_mem.mp h)
    exact False.elim (rejection_at_nat ell _ a hp v rfl)
  · cases hc : xs.contains (subtractMod (a^3) a ell) with
    | true => exact False.elim (h hc)
    | false => rfl

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
theorem sample_37 : reject 37 26=true := by decide +kernel
theorem sample_37_has_root : reject 37 0=false := by decide +kernel
theorem sample_37_transferred : readyCompact 37 (.listed [26])=true :=
  ready_by_resultant 37 [26] (by decide +kernel) (by decide +kernel)

#print axioms denote_mul
#print axioms denote_pow
#print axioms obstruction_zero
#print axioms reject_no_root
#print axioms rejection_at_nat
#print axioms ready_by_resultant
#print axioms sample_37
#print axioms sample_37_has_root
#print axioms sample_37_transferred
end CubicFrobenius

