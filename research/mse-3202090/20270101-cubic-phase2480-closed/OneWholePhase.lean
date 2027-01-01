import SyntheticPeriods
import GridBitGate

namespace CubicOneWholePhase
open CubicPhaseTile CubicInitSparseLanes CubicInitPhaseBlock CubicInitSharedPhase
open CubicInitCachedImage CubicGridBitGate CubicSyntheticPeriods
open CubicCompactTail CubicGlobalTails

def phaseCandidates (J w k e : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ts : List Nat) : List Nat :=
  offsets k ((CubicPeriodicComposite.possiblePrimes J w ss) &&&
    unmarked w (blockSyntheticMask 2520 J w e ts))

theorem phaseCandidate_mem (p m J w k e j : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ts : List Nat)
    (hW : w≤2^k) (hj : j<w) (hm : m%2520=e) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    j∈phaseCandidates J w k e ss ts := by
  have b : (blockSyntheticMask 2520 J w e ts).testBit j=false := by
    cases hb : (blockSyntheticMask 2520 J w e ts).testBit j with
    | false => rfl
    | true => exact False.elim (synthetic_mask_sound 2520 J w e p m j ts hm hb H)
  have h0 := CubicPeriodicComposite.possiblePrimes_keeps J w j ss hj hp
  apply (mem_offsets _ _ _).mpr
  refine ⟨Nat.lt_of_lt_of_le hj hW,?_⟩
  rw [Nat.testBit_and,h0,unmarked_get w _ j hj,b]
  rfl

inductive Decision
| factor (d : Nat)
| period (idx h : Nat)
| tail

def fastWitness (q e h : Nat) (c : CheckedMark) : Bool :=
  (decide (1<c.ell ∧ 0<h ∧ (1:Nat)∣h) && (fastPow q c.ell (2520*h)==1)) &&
  (List.range (h/1)).all (fun r =>
    c.marks.test (subtractMod (fastPow q c.ell (e+2520*(0+1*r))) q c.ell))

def fastBranch (q e : Nat) (marks : Array CheckedMark) (idx h : Nat) : Bool :=
  match marks[idx]? with
  | none => false
  | some c => fastWitness q e h c

theorem fastBranch_eq (q e : Nat) (marks : Array CheckedMark) (idx h : Nat) :
    fastBranch q e marks idx h=branchOK 2520 q e 1 0 marks (some ⟨idx,h⟩) := by
  unfold fastBranch branchOK
  cases z : marks[idx]? with
  | none => simp [z]
  | some c => simp only [z,fastWitness,witnessCheck,fastPow_eq]

def entry (J e j : Nat) (marks : Array CheckedMark) : Decision→Bool
  | .factor d => factorOK (qAt J j) d
  | .period idx h => fastBranch (qAt J j) e marks idx h
  | .tail => tailKeys.contains (e,qAt J j)

theorem entry_sound (J e j p m : Nat) (marks : Array CheckedMark) (v : Decision)
    (hm : m%2520=e) (hp : NoFactors (qAt J j))
    (h : entry J e j marks v=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  cases v with
  | factor d => exact False.elim (factor_sound _ _ h hp)
  | period idx r =>
    change fastBranch (qAt J j) e marks idx r=true at h
    rw [fastBranch_eq] at h
    exact branch_sound 2520 (qAt J j) e 1 0 p m marks _ hm (by decide) (Nat.mod_one _) h
  | tail =>
    change tailKeys.contains (e,qAt J j)=true at h
    have z := List.contains_iff_mem.mp h
    rw [←hm] at z
    exact all_listed_pairs_excluded p (qAt J j) m z

def checked (J e : Nat) (marks : Array CheckedMark) : List Nat→List Decision→Bool
  | [],[] => true
  | j::js,v::vs => entry J e j marks v && checked J e marks js vs
  | _,_ => false

theorem checked_mem (J e j : Nat) (marks : Array CheckedMark)
    (ks : List Nat) (vs : List Decision) (mem : j∈ks) (ok : checked J e marks ks vs=true) :
    ∃ v, entry J e j marks v=true := by
  induction ks generalizing vs with
  | nil => simp at mem
  | cons a ks ih =>
    cases vs with
    | nil => simp [checked] at ok
    | cons v vs =>
      have zz := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with same|later
      · exact ⟨v,same.symm ▸ zz.1⟩
      · exact ih vs later zz.2

structure CheckedBatch (J e : Nat) where
  keys : List Nat
  closed : ∀ j p m : Nat, j∈keys → m%2520=e → NoFactors (qAt J j) →
    p^3+qAt J j≠(qAt J j)^m+p

def pack (J e : Nat) (marks : Array CheckedMark)
    (ks : List Nat) (vs : List Decision) (ok : checked J e marks ks vs=true) :
    CheckedBatch J e :=
  ⟨ks,fun j p m hj hm hp=>
    let ⟨v,hv⟩ := checked_mem J e j marks ks vs hj ok
    entry_sound J e j p m marks v hm hp hv⟩

theorem whole_phase_closed (J w k e j p m : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ts : List Nat) (bs : List (CheckedBatch J e))
    (hW : w≤2^k) (hj : j<w) (hm : m%2520=e) (hp : NoFactors (qAt J j))
    (cover : phaseCandidates J w k e ss ts=bs.flatMap CheckedBatch.keys) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have jmem := phaseCandidate_mem p m J w k e j ss ts hW hj hm hp H
  rw [cover] at jmem
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp jmem
  exact b.closed j p m hb hm hp H

#print axioms phaseCandidate_mem
#print axioms fastBranch_eq
#print axioms entry_sound
#print axioms checked_mem
#print axioms whole_phase_closed
end CubicOneWholePhase

