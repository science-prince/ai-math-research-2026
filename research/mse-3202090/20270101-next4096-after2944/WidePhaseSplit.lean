import GridRefineSparse

namespace CubicWidePhaseSplit
open CubicPhaseTile CubicPhaseCoset CubicInitSparseLanes CubicInitPhaseBlock
open CubicForbiddenBatch CubicScopedCosetFinite CubicGridRefineSparse

def coarseFrom (J k : Nat) (es : List Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) : List (Nat×Nat) :=
  let w := 2^k
  let P := CubicPeriodicComposite.possiblePrimes J w ss
  let rs := rowsAt w ps
  es.flatMap (fun e =>
    (offsets k (P &&& (widthMask w ^^^ allMask J w e rs))).map (fun j=>(e,j)))

theorem from_mem (p m J k j : Nat) (es : List Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ps : List CheckedPeriod)
    (hj : j<2^k) (he : m%120∈es) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) : (m%120,j)∈coarseFrom J k es ss ps := by
  have bad : (allMask J (2^k) (m%120) (rowsAt (2^k) ps)).testBit j=false := by
    cases hb : (allMask J (2^k) (m%120) (rowsAt (2^k) ps)).testBit j with
    | false => rfl
    | true =>
      exact False.elim (CubicPhaseCoset.table_sound 120 p m J (2^k) (m%120) j
        _ (rowsAt_ready _ _) rfl hb H)
  have hp0 := CubicPeriodicComposite.possiblePrimes_keeps J (2^k) j ss hj hp
  refine List.mem_flatMap.mpr ⟨m%120,he,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  apply (mem_offsets _ _ _).mpr
  refine ⟨hj,?_⟩
  rw [Nat.testBit_and,Nat.testBit_xor,hp0,bad,widthMask,Nat.testBit_two_pow_sub_one]
  simp [hj]

def finish (J k : Nat) (es : List Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) : List (Nat×Nat) :=
  let mid := refine 120 360 J (projected 360 (fun _=>0) ps) (coarseFrom J k es ss ps)
  refine 360 2520 J (projected 2520 (fun _=>0) ps) mid

theorem of_empty (p m J k j : Nat) (es : List Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ps : List CheckedPeriod)
    (hj : j<2^k) (he : m%120∈es) (hp : NoFactors (qAt J j))
    (empty : finish J k es ss ps=[]) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have a := from_mem p m J k j es ss ps hj he hp H
  have b := refine_keeps 120 360 J p m j (by decide) (by decide) (by decide)
    (projected 360 (fun _=>0) ps) (projected_table_ready 360 (fun _=>0) ps) _ a H
  have c := refine_keeps 360 2520 J p m j (by decide) (by decide) (by decide)
    (projected 2520 (fun _=>0) ps) (projected_table_ready 2520 (fun _=>0) ps) _ b H
  change (m%2520,j)∈finish J k es ss ps at c
  rw [empty] at c
  simp at c

structure Done (J k : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) where
  phases : List Nat
  verified : finish J k phases ss ps=[]

theorem split_closed (p m J k j : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ps : List CheckedPeriod)
    (bs : List (Done J k ss ps))
    (hj : j<2^k) (hp : NoFactors (qAt J j)) (hm : m%120∈bs.flatMap Done.phases) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hm
  exact of_empty p m J k j b.phases ss ps hj h hp b.verified

#print axioms from_mem
#print axioms of_empty
#print axioms split_closed
end CubicWidePhaseSplit

