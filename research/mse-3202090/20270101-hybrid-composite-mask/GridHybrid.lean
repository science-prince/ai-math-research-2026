import GridBitGate

namespace CubicHybridComposite
open CubicGridBitGate CubicGlobalTails CubicInitPhaseBlock CubicInitPhaseRows

structure PointFactor where
  lane : Nat
  divisor : Nat

def checked (f : PointFactor) : Bool := factorOK (qAt 0 f.lane) f.divisor

def isolatedCompositeMask (J w : Nat) (points : List PointFactor) : Nat :=
  bitsOf id ((points.filter fun f=> (decide (J≤f.lane ∧ f.lane<J+w)) && checked f)
    |>.map (fun f => f.lane-J))

theorem isolated_sound (J w j : Nat) (points : List PointFactor)
    (h : (isolatedCompositeMask J w points).testBit j=true) : ¬NoFactors (qAt J j) := by
  obtain ⟨r,hr,jr⟩ := (bits_spec _ _ _).mp h
  obtain ⟨f,hf,rf⟩ := List.mem_map.mp hr
  have jf : f.lane-J=j := rf.trans jr
  have h0 := Bool.and_eq_true_iff.mp (List.mem_filter.mp hf).2
  have lo : J≤f.lane := (show J≤f.lane ∧ f.lane<J+w from of_decide_eq_true h0.1).1
  have eq : J+j=f.lane := by omega
  have q : qAt J j=qAt 0 f.lane := by simp only [qAt,Nat.zero_add,eq]
  rw [q]
  exact factor_sound _ _ h0.2

theorem not_isolated_keeps (J w j : Nat) (points : List PointFactor)
    (hj : j<w) (np : NoFactors (qAt J j)) :
    (unmarked w (isolatedCompositeMask J w points)).testBit j=true := by
  rw [unmarked_get w _ j hj]
  cases z : (isolatedCompositeMask J w points).testBit j
  · rfl
  · exact False.elim (isolated_sound J w j points z np)

def hybridCheck (J w e : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (points : List PointFactor) (T : PhaseTables) (ks : List (Nat×Nat)) : Bool :=
  ((surviving J w e seeds T &&& unmarked w (isolatedCompositeMask J w points)) &&&
    unmarked w (localTail J w e ks))==0

theorem hybridCheck_sound (p m J w e j : Nat)
    (seeds : List CubicPeriodicComposite.FactorSeed) (points : List PointFactor) (T : PhaseTables)
    (ks : List (Nat×Nat)) (cover : Proved 2520 ks)
    (hj : j<w) (he : m%2520=e) (hp : NoFactors (qAt J j))
    (hc : hybridCheck J w e seeds points T ks=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have keep := surviving_keeps p m J w e j seeds T hj he hp H
  have correction := not_isolated_keeps J w j points hj hp
  have z := congrArg (fun a : Nat => a.testBit j) (beq_iff_eq.mp hc)
  change ((surviving J w e seeds T &&& unmarked w (isolatedCompositeMask J w points)) &&&
    unmarked w (localTail J w e ks)).testBit j=(0:Nat).testBit j at z
  rw [Nat.testBit_and,Nat.testBit_and,keep,correction,unmarked_get w _ j hj] at z
  rw [show (0:Nat).testBit j=false by simp] at z
  have hb : (localTail J w e ks).testBit j=true := by
    cases h : (localTail J w e ks).testBit j <;> simp_all
  have tail := tail_bit_has_key J w e j ks hb
  rw [←he] at tail
  exact cover p (qAt J j) m tail H

theorem direct_factor_admits_real_correction :
    hybridCheck 7079 1 1576 [] [⟨7079,367⟩] emptyPeriods []=true := by decide +kernel
theorem false_factor_refused :
    hybridCheck 7079 1 1576 [] [⟨7079,368⟩] emptyPeriods []=false := by decide +kernel
theorem different_lane_refused :
    hybridCheck 7079 1 1576 [] [⟨7078,367⟩] emptyPeriods []=false := by decide +kernel

#print axioms isolated_sound
#print axioms not_isolated_keeps
#print axioms hybridCheck_sound
#print axioms direct_factor_admits_real_correction
#print axioms false_factor_refused
#print axioms different_lane_refused
end CubicHybridComposite

