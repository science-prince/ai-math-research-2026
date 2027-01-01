import CoverWord
namespace CubicFactorBands
open CubicPhaseTile CubicPeriodicComposite CubicInitPhaseBlock CubicGridBitGate
open CubicScopedCosetFinite CubicPackedPower CubicBalancedCover

structure FactorBand where
  modulus : Nat
  factors : List FactorSeed

def ready (g : FactorBand) : Bool := g.factors.all (fun s=>g.modulus%s.d==0)

def atomic (J w : Nat) (s : FactorSeed) : Nat :=
  if seedOK J s then shifted s.d (2^s.residue) (tileFuel w s.d) 0 w else 0

def smallWord (J w : Nat) (ss : List FactorSeed) : Nat :=
  ss.foldr (fun s a=>atomic J w s ||| a) 0

theorem atomic_hit (J w r : Nat) (s : FactorSeed) (hit : (atomic J w s).testBit r=true) :
    1<s.d ∧ s.d<qAt J 0 ∧ s.d∣(25+24*r) := by
  unfold atomic at hit
  split at hit
  next a =>
    obtain ⟨z,k⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨d0,d1⟩ : 1<s.d ∧ s.d<qAt J 0 := of_decide_eq_true z
    refine ⟨d0,d1,?_⟩
    have v : s.d∣(25+24*(0+r)) :=
      one_factor_mask _ _ _ _ _ _ (beq_iff_eq.mp k) hit
    simpa only [Nat.zero_add] using v
  next => simp at hit

theorem small_hit (J w r : Nat) (ss : List FactorSeed)
    (hit : (smallWord J w ss).testBit r=true) :
    ∃ s∈ss, 1<s.d ∧ s.d<qAt J 0 ∧ s.d∣(25+24*r) := by
  induction ss with
  | nil => simp [smallWord] at hit
  | cons s ss ih =>
    change (atomic J w s ||| smallWord J w ss).testBit r=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
    rcases hit with h|h
    · exact ⟨s,List.mem_cons_self,atomic_hit _ _ _ _ h⟩
    · obtain ⟨v,m,z⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ m,z⟩

def band (J w : Nat) (g : FactorBand) : Nat :=
  if ready g then shifted g.modulus (smallWord J g.modulus g.factors)
    (tileFuel w g.modulus) J w else 0

theorem band_sound (J w j : Nat) (g : FactorBand) (hit : (band J w g).testBit j=true) :
    ¬ NoFactors (qAt J j) := by
  unfold band at hit
  split at hit
  next b =>
    rw [shifted_spec] at hit
    have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
    let r := (J+j)%g.modulus
    obtain ⟨s,hS,hl,hu,hd⟩ := small_hit J g.modulus r g.factors a
    have divisor : s.d∣g.modulus := Nat.dvd_of_mod_eq_zero
      (beq_iff_eq.mp (List.all_eq_true.mp b s hS))
    have goal : s.d∣qAt J j := by
      apply Nat.dvd_of_mod_eq_zero
      change (25+24*(J+j))%s.d=0
      rw [grid_mod_period 25 24 J j s.d]
      rw [←Nat.mod_mod_of_dvd (J+j) divisor]
      change (25+24*(r%s.d))%s.d=0
      have a := grid_mod_period 25 24 0 r s.d
      simp only [Nat.zero_add] at a
      exact a.symm.trans (Nat.mod_eq_zero_of_dvd hd)
    have le : qAt J 0≤qAt J j := by unfold qAt; omega
    exact factor_sound _ _ (decide_eq_true ⟨hl,Nat.lt_of_lt_of_le hu le,Nat.mod_eq_zero_of_dvd goal⟩)
  next => simp at hit

def blocks (J w : Nat) (gs : List FactorBand) : Nat :=
  gs.foldr (fun s a=>band J w s ||| a) 0

theorem blocks_sound (J w j : Nat) (gs : List FactorBand) (hit : (blocks J w gs).testBit j=true) :
    ¬NoFactors (qAt J j) := by
  induction gs with
  | nil => simp [blocks] at hit
  | cons g gs ih =>
    change (band J w g ||| blocks J w gs).testBit j=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
    rcases hit with h|h
    · exact band_sound _ _ _ _ h
    · exact ih h

def groupedLive (J w D e : Nat) (gs : List FactorBand) (ts : List CheckedCache) : Nat :=
  unmarked w (blocks J w gs) &&& unmarked w (packedListMask D J w e ts)

theorem grouped_keeps (p m J w D e j : Nat) (gs : List FactorBand) (ts : List CheckedCache)
    (hj : j<w) (hm : m%D=e) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    (groupedLive J w D e gs ts).testBit j=true := by
  have a : (blocks J w gs).testBit j=false := by
    cases r : (blocks J w gs).testBit j with
    | false => rfl
    | true => exact False.elim ((blocks_sound _ _ _ _ r) hp)
  have b : (packedListMask D J w e ts).testBit j=false := by
    cases r : (packedListMask D J w e ts).testBit j with
    | false => rfl
    | true => exact False.elim ((packedListMask_sound D J w e p m j ts hm r) H)
  simp only [groupedLive,Nat.testBit_and,unmarked_get w _ j hj,a,b,Bool.not_false,Bool.and_self]

theorem grouped_closed (p m J w e i : Nat) (gs : List FactorBand)
    (ts : List CheckedCache) (keys : ShiftKeys) (bs : List (CubicSevenFinePhases.CheckedCoarse J e))
    (hi : i<w) (hm : m%360=e) (hp : NoFactors (qAt J i))
    (ka : keys.positions=bs.flatMap CubicSevenFinePhases.CheckedCoarse.keys)
    (cov : covered (groupedLive J w 360 e gs ts) w keys=true) :
    p^3+qAt J i≠(qAt J i)^m+p := by
  intro H
  have z := covered_mem _ _ _ _ hi (grouped_keeps p m J w 360 e i gs ts hi hm hp H) cov
  rw [ka] at z
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp z
  exact b.closed i p m mem hm hp H

theorem validFixture : (band 2944 200 ⟨35,[⟨5,0⟩,⟨7,1⟩]⟩).testBit 1=true :=
  by decide +kernel

theorem invalidPeriodRejected : band 2944 200 ⟨39,[⟨5,0⟩,⟨7,1⟩]⟩=0 :=
  by decide +kernel

#print axioms atomic_hit
#print axioms small_hit
#print axioms band_sound
#print axioms blocks_sound
#print axioms grouped_keeps
#print axioms grouped_closed
#print axioms validFixture
#print axioms invalidPeriodRejected
end CubicFactorBands
