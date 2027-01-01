import TailAll
import ScopedBridge

namespace CubicGridBitGate
open CubicPhaseTile CubicInitPhaseBlock CubicInitPhaseRows
open CubicForbiddenBatch CubicGlobalTails

structure PhaseTables where
  d120 : List CheckedPeriod
  d360 : List CheckedPeriod
  d2520 : List CheckedPeriod

def phaseReject (D J w e : Nat) (p : List CheckedPeriod) : Nat :=
  CubicPhaseCoset.allMask J w (e%D) (projected D (CubicScopedCosetFinite.tileFuel w) p)

def unmarked (w word : Nat) : Nat := widthMask w ^^^ word

theorem unmarked_get (w word j : Nat) (h : j<w) :
    (unmarked w word).testBit j = !(word.testBit j) := by
  simp [unmarked,widthMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h]

def surviving (J w e : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (T : PhaseTables) : Nat :=
  (((CubicPeriodicComposite.possiblePrimes J w seeds) &&&
    unmarked w (phaseReject 120 J w e T.d120)) &&&
    unmarked w (phaseReject 360 J w e T.d360)) &&&
    unmarked w (phaseReject 2520 J w e T.d2520)

theorem cannot_phase_reject (D p m J w e j : Nat) (pd : D∣2520)
    (he : m%2520=e) (T : List CheckedPeriod)
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    (phaseReject D J w e T).testBit j=false := by
  cases hb : (phaseReject D J w e T).testBit j with
  | false => rfl
  | true =>
    have hm : m%D=e%D := by rw [←he,Nat.mod_mod_of_dvd m pd]
    exact False.elim ((CubicPhaseCoset.table_sound D p m J w (e%D) j
      _ (projected_table_ready D _ _) hm hb) H)

theorem surviving_keeps (p m J w e j : Nat)
    (seeds : List CubicPeriodicComposite.FactorSeed) (T : PhaseTables)
    (hj : j<w) (he : m%2520=e) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    (surviving J w e seeds T).testBit j=true := by
  have p0 := CubicPeriodicComposite.possiblePrimes_keeps J w j seeds hj hp
  have p1 := cannot_phase_reject 120 p m J w e j (by decide) he T.d120 H
  have p2 := cannot_phase_reject 360 p m J w e j (by decide) he T.d360 H
  have p3 := cannot_phase_reject 2520 p m J w e j (by decide) he T.d2520 H
  simp only [surviving,Nat.testBit_and,unmarked_get w _ j hj,p0,p1,p2,p3,Bool.not_false,Bool.and_self]

/-- The key is decoded by the canonical q grid, then checked again. Corrupt
    coordinates or a key for another phase cannot create a valid cover bit. -/
def localTail (J w e : Nat) (ks : List (Nat×Nat)) : Nat :=
  bitsOf id (ks.filterMap fun a =>
    let j := a.2/24-1-J
    if a.1=e ∧ j<w ∧ qAt J j=a.2 then some j else none)

theorem tail_bit_has_key (J w e j : Nat) (ks : List (Nat×Nat))
    (h : (localTail J w e ks).testBit j=true) : (e,qAt J j)∈ks := by
  obtain ⟨idx,hi,he⟩ := (bits_spec id _ j).mp h
  change idx=j at he
  subst idx
  obtain ⟨⟨v,q⟩,hk,hh⟩ := List.mem_filterMap.mp hi
  by_cases H : v=e ∧ q/24-1-J<w ∧ qAt J (q/24-1-J)=q
  · have hidx : q/24-1-J=j := by simpa [H] using hh
    have hq := H.2.2
    rw [hidx] at hq
    simpa only [H.1, ←hq] using hk
  · simp [H] at hh

/-- No expanding or enumerating individual pairs is needed at this gate:
    integer bitwise inclusion is exact, and each data table is proved sound. -/
def phaseCheck (J w e : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (T : PhaseTables) (ks : List (Nat×Nat)) : Bool :=
  (surviving J w e seeds T &&& unmarked w (localTail J w e ks))==0

theorem phaseCheck_sound (p m J w e j : Nat)
    (seeds : List CubicPeriodicComposite.FactorSeed) (T : PhaseTables)
    (ks : List (Nat×Nat)) (cover : Proved 2520 ks)
    (hj : j<w) (he : m%2520=e) (hp : NoFactors (qAt J j))
    (hc : phaseCheck J w e seeds T ks=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have sb := surviving_keeps p m J w e j seeds T hj he hp H
  have z := congrArg (fun a : Nat => a.testBit j) (beq_iff_eq.mp hc)
  rw [Nat.testBit_and,sb,unmarked_get w _ j hj] at z
  have z0 : (0:Nat).testBit j=false := by simp
  rw [z0] at z
  have hb : (localTail J w e ks).testBit j=true := by
    cases hb : (localTail J w e ks).testBit j <;> simp_all
  have ht := tail_bit_has_key J w e j ks hb
  rw [←he] at ht
  exact cover p (qAt J j) m ht H

def legalPhases : List Nat :=
  (List.range 2520).filter (fun e => decide (e%6=2 ∨ e%6=4))

def blockCheck (J w : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (T : PhaseTables) (ks : List (Nat×Nat)) : Bool :=
  legalPhases.all (fun e => phaseCheck J w e seeds T ks)

theorem blockCheck_sound (p m J w j : Nat)
    (seeds : List CubicPeriodicComposite.FactorSeed) (T : PhaseTables)
    (ks : List (Nat×Nat)) (cover : Proved 2520 ks)
    (hj : j<w) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (hc : blockCheck J w seeds T ks=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  have hphase : m%2520∈legalPhases := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    rw [Nat.mod_mod_of_dvd _ (show 6∣2520 by decide)]
    exact decide_eq_true hm
  exact phaseCheck_sound p m J w (m%2520) j seeds T ks cover hj rfl hp
    (List.all_eq_true.mp hc _ hphase)

def emptyPeriods : PhaseTables := ⟨[],[],[]⟩

/-- The first actual known residual must not be dropped, even in a one-lane test. -/
theorem keeps_real_key : phaseCheck 2169 1 1928 [] emptyPeriods [(1928,52081)]=true :=
  by decide +kernel

theorem missing_real_key_rejected : phaseCheck 2169 1 1928 [] emptyPeriods []=false :=
  by decide +kernel

theorem mislabelled_phase_rejected : phaseCheck 2169 1 1928 [] emptyPeriods [(1927,52081)]=false :=
  by decide +kernel

theorem mislabelled_location_rejected : phaseCheck 2169 1 1928 [] emptyPeriods [(1928,52082)]=false :=
  by decide +kernel

theorem first_actual_tail_exists :
    (1928,52081)∈tailKeys := by decide +kernel

theorem first_actual_tail_link (p m : Nat) (hm : m%2520=1928) :
    p^3+52081≠52081^m+p :=
  all_listed_pairs_excluded p 52081 m (by simpa only [hm] using first_actual_tail_exists)

#print axioms first_actual_tail_exists
#print axioms first_actual_tail_link
#print axioms unmarked_get
#print axioms cannot_phase_reject
#print axioms surviving_keeps
#print axioms tail_bit_has_key
#print axioms phaseCheck_sound
#print axioms blockCheck_sound
#print axioms keeps_real_key
#print axioms missing_real_key_rejected
#print axioms mislabelled_phase_rejected
#print axioms mislabelled_location_rejected
end CubicGridBitGate

