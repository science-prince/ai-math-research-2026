import PostCandidates
namespace CubicGridPost1920
open CubicGridRefineSparse CubicInitPhaseBlock CubicGridBitGate CubicGlobalTails
theorem closed_block (p m j : Nat) (hj : j<1024)
    (he : m%6=2∨m%6=4) (hp : NoFactors (qAt 1920 j)) :
    p^3+qAt 1920 j≠(qAt 1920 j)^m+p := by
  apply verified_block 1920 10 p m j factorSeeds periods hj he hp
  intro e a h
  rw [actual_candidates] at h
  have eq := List.mem_singleton.mp h
  cases eq
  exact first_actual_tail_exists

theorem absolute_range (p m j : Nat) (lo : 1920≤j) (hi : j<2944)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let a := j-1920
  have ja : 1920+a=j := by omega
  have q : qAt 1920 a=25+24*j := by unfold qAt; rw [ja]
  have hp' : NoFactors (qAt 1920 a) := q.symm ▸ hp
  rw [←q]
  exact closed_block p m a (by omega) he hp'
#print axioms closed_block
#print axioms absolute_range
end CubicGridPost1920
