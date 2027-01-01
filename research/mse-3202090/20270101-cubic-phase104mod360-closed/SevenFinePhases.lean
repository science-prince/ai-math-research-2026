import OneWholePhase

namespace CubicSevenFinePhases
open CubicPhaseTile CubicInitSparseLanes CubicInitPhaseBlock CubicInitSharedPhase CubicInitCachedImage
open CubicOneWholePhase CubicGridBitGate CubicSyntheticPeriods CubicCompactTail

def coarseCandidates (J w k e : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ts : List Nat) : List Nat :=
  offsets k ((CubicPeriodicComposite.possiblePrimes J w ss) &&&
    unmarked w (blockSyntheticMask 360 J w e ts))

theorem coarseCandidate_mem (p m J w k e j : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ts : List Nat)
    (hW : w≤2^k) (hj : j<w) (hm : m%360=e) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    j∈coarseCandidates J w k e ss ts := by
  have b : (blockSyntheticMask 360 J w e ts).testBit j=false := by
    cases hb : (blockSyntheticMask 360 J w e ts).testBit j with
    | false => rfl
    | true => exact False.elim (synthetic_mask_sound 360 J w e p m j ts hm hb H)
  have h0 := CubicPeriodicComposite.possiblePrimes_keeps J w j ss hj hp
  apply (mem_offsets _ _ _).mpr
  refine ⟨Nat.lt_of_lt_of_le hj hW,?_⟩
  rw [Nat.testBit_and,h0,unmarked_get w _ j hj,b]
  rfl

def fastWitness360 (q e h : Nat) (c : CheckedMark) : Bool :=
  (decide (1<c.ell ∧ 0<h ∧ (1:Nat)∣h) && (fastPow q c.ell (360*h)==1)) &&
  (List.range (h/1)).all (fun r =>
    c.marks.test (subtractMod (fastPow q c.ell (e+360*(0+1*r))) q c.ell))

def fastBranch360 (q e : Nat) (marks : Array CheckedMark) (idx h : Nat) : Bool :=
  match marks[idx]? with
  | none => false
  | some c => fastWitness360 q e h c

theorem fastBranch360_eq (q e : Nat) (marks : Array CheckedMark) (idx h : Nat) :
    fastBranch360 q e marks idx h=branchOK 360 q e 1 0 marks (some ⟨idx,h⟩) := by
  unfold fastBranch360 branchOK
  cases z : marks[idx]? with
  | none => simp [z]
  | some c => simp only [z,fastWitness360,witnessCheck,fastPow_eq]

inductive Decision360
| factor (d : Nat)
| direct (idx h : Nat)
| refine7 (a : Array Decision)

def chosenFine (J e j b : Nat) (marks : Array CheckedMark) (rs : Array Decision) : Bool :=
  match rs[b]? with
  | none => false
  | some a => entry J (e+360*b) j marks a

def coarseEntry (J e j : Nat) (marks : Array CheckedMark) : Decision360→Bool
  | .factor d => factorOK (qAt J j) d
  | .direct idx h => fastBranch360 (qAt J j) e marks idx h
  | .refine7 rs => (List.range 7).all (fun b=>chosenFine J e j b marks rs)

theorem coarseEntry_sound (J e j p m : Nat) (marks : Array CheckedMark) (v : Decision360)
    (hm : m%360=e) (hp : NoFactors (qAt J j)) (h : coarseEntry J e j marks v=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  cases v with
  | factor d => exact False.elim (factor_sound _ _ h hp)
  | direct idx r =>
    change fastBranch360 (qAt J j) e marks idx r=true at h
    rw [fastBranch360_eq] at h
    exact branch_sound 360 (qAt J j) e 1 0 p m marks _ hm (by decide) (Nat.mod_one _) h
  | refine7 a =>
    let b := m/360%7
    have hi : b∈List.range 7 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have f := List.all_eq_true.mp h b hi
    have hr : m%2520=e+360*b := by
      rw [←hm]
      exact Nat.mod_mul (x:=m) (a:=360) (b:=7)
    cases atB : a[b]? with
    | none => simp [chosenFine,atB] at f
    | some v =>
      have z : entry J (e+360*b) j marks v=true := by
        simpa only [chosenFine,atB] using f
      exact entry_sound J (e+360*b) j p m marks v hr hp z

def checked360 (J e : Nat) (marks : Array CheckedMark) : List Nat→List Decision360→Bool
  | [],[] => true
  | j::js,v::vs => coarseEntry J e j marks v && checked360 J e marks js vs
  | _,_ => false

theorem checked360_mem (J e j : Nat) (marks : Array CheckedMark)
    (ks : List Nat) (vs : List Decision360) (mem : j∈ks) (ok : checked360 J e marks ks vs=true) :
    ∃ v, coarseEntry J e j marks v=true := by
  induction ks generalizing vs with
  | nil => simp at mem
  | cons a ks ih =>
    cases vs with
    | nil => simp [checked360] at ok
    | cons v vs =>
      have zz := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with same|later
      · exact ⟨v,same.symm ▸ zz.1⟩
      · exact ih vs later zz.2

structure CheckedCoarse (J e : Nat) where
  keys : List Nat
  closed : ∀ j p m : Nat, j∈keys → m%360=e → NoFactors (qAt J j) →
    p^3+qAt J j≠(qAt J j)^m+p

def pack360 (J e : Nat) (marks : Array CheckedMark)
    (ks : List Nat) (vs : List Decision360) (ok : checked360 J e marks ks vs=true) :
    CheckedCoarse J e :=
  ⟨ks,fun j p m hj hm hp=>
    let ⟨v,hv⟩ := checked360_mem J e j marks ks vs hj ok
    coarseEntry_sound J e j p m marks v hm hp hv⟩

theorem coarse_phase_closed (J w k e j p m : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ts : List Nat) (bs : List (CheckedCoarse J e))
    (hW : w≤2^k) (hj : j<w) (hm : m%360=e) (hp : NoFactors (qAt J j))
    (cover : coarseCandidates J w k e ss ts=bs.flatMap CheckedCoarse.keys) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have jmem := coarseCandidate_mem p m J w k e j ss ts hW hj hm hp H
  rw [cover] at jmem
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp jmem
  exact b.closed j p m hb hm hp H

#print axioms coarseCandidate_mem
#print axioms fastBranch360_eq
#print axioms coarseEntry_sound
#print axioms checked360_mem
#print axioms coarse_phase_closed
end CubicSevenFinePhases

