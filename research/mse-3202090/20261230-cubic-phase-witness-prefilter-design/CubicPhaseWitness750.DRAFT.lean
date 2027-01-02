
/-
Unrun checker draft appended to the already audited kernel block prototype.
No q interval is certified by this draft. Runner health is currently blocked.
-/
namespace CubicPhaseWitness

open CubicExponentLift CubicBatchLift

def phaseBad (D q ell e h : Nat) : Bool :=
  (decide (1<ell) && decide (0<h) && (powMod q ell (D*h)==1)) &&
    (List.range h).all (fun j=>!(bitPassAt q (e+D*j) ell))

/-- This is the only new mathematical rule in the proposed prefilter.
    The emitted witness need not certify a *minimal* period. -/
theorem phase_bad_excludes (p q m D ell e h : Nat) (hm : m%D=e)
    (bad : phaseBad D q ell e h=true) : p^3+q≠q^m+p := by
  intro H
  obtain ⟨L,R⟩ := Bool.and_eq_true.mp bad
  obtain ⟨K,per⟩ := Bool.and_eq_true.mp L
  obtain ⟨hlB,hhB⟩ := Bool.and_eq_true.mp K
  have hl : 1<ell := of_decide_eq_true hlB
  have hh : 0<h := of_decide_eq_true hhB
  have hp : q^(D*h)%ell=1 := by
    have v : powMod q ell (D*h)=1 := beq_iff_eq.mp per
    rwa [powMod_eq] at v
  have given := passAt_true_of_equation p q m ell (Nat.zero_lt_of_lt hl) H
  rw [passAt_reduce q ell (D*h) m hl hp] at given
  let j := m/D%h
  have member : j∈List.range h := List.mem_range.mpr (Nat.mod_lt _ hh)
  have decomp : e+D*j=m%(D*h) := by
    rw [←hm]
    exact (Nat.mod_mul (x:=m) (a:=D) (b:=h)).symm
  have veto := (List.all_eq_true.mp R) j member
  rw [decomp,(bitPassAt_true_iff q _ ell (Nat.zero_lt_of_lt hl)).mpr given] at veto
  exact Bool.false_ne_true veto

theorem pow_mod_congr_q (q q' ell n : Nat) (hq : q%ell=q'%ell) :
    powMod q ell n=powMod q' ell n := by
  rw [powMod_eq,powMod_eq,Nat.pow_mod q n ell,Nat.pow_mod q' n ell,hq]

theorem phase_bad_congr_q (D q q' ell e h : Nat) (hq : q%ell=q'%ell) :
    phaseBad D q ell e h=phaseBad D q' ell e h := by
  have pw := pow_mod_congr_q q q' ell
  have pe (n : Nat) : bitPassAt q n ell=bitPassAt q' n ell := by
    unfold bitPassAt subtractMod
    rw [pw n,hq]
  unfold phaseBad
  simp only [pw,pe]

structure Veto where
  residue : Nat
  lifts : Nat

def vetoOK (D ell e : Nat) (a : Veto) : Bool :=
  ((decide (a.residue<ell)) && decide (a.lifts≤3)) &&
    phaseBad D a.residue ell e a.lifts

/-- A bit mask can be generated from only the witnessed rejected residues.
    Missing valid witnesses can reduce performance but cannot affect
    correctness. -/
def listedVeto (ell q : Nat) (xs : List Veto) : Bool :=
  xs.any (fun a=>q%ell==a.residue)

theorem listed_veto_sound (D ell e p q m : Nat) (xs : List Veto)
    (ok : xs.all (vetoOK D ell e)=true) (hit : listedVeto ell q xs=true) (mres : m%D=e) :
    p^3+q≠q^m+p := by
  obtain ⟨a,mem,qr⟩ := List.any_eq_true.mp hit
  have v := (List.all_eq_true.mp ok) a mem
  obtain ⟨K,bad⟩ := Bool.and_eq_true.mp v
  have ha : a.residue<ell := of_decide_eq_true (Bool.and_eq_true.mp K).1
  have hq : q%ell=a.residue%ell := by
    have h := beq_iff_eq.mp qr
    rwa [Nat.mod_eq_of_lt ha]
  exact phase_bad_excludes p q m D ell e a.lifts mres
    ((phase_bad_congr_q D q a.residue ell e a.lifts hq).trans bad)

end CubicPhaseWitness
