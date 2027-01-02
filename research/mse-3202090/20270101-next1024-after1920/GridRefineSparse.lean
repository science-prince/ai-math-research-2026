import GridBitGate

namespace CubicGridRefineSparse
open CubicPhaseCoset CubicInitPhaseBlock CubicForbiddenBatch CubicGlobalTails

/-- Test a single lane directly in its small period instead of building all
    840 wide grid words. Use this only after finding the coarse survivors. -/
def pointReject (J e j : Nat) (rows : List Row) : Bool :=
  rows.any (fun r => (project e r).testBit ((J+j)%r.ell))

theorem pointReject_sound (D p m J e j : Nat) (rs : List Row)
    (hm : m%D=e) (ready : good D rs=true) (hit : pointReject J e j rs=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  obtain ⟨r,mr,h⟩ := List.any_eq_true.mp hit
  obtain ⟨c,mc,matched,lane⟩ := (project_bit r e _).mp h
  exact claim_sound D r.ell p m e J j c
    (List.all_eq_true.mp (List.all_eq_true.mp ready r mr) c mc) hm matched lane.symm

def refine (D E J : Nat) (rs : List Row) (cs : List (Nat×Nat)) : List (Nat×Nat) :=
  cs.flatMap fun a =>
    (((List.range (E/D)).filter (fun k => !pointReject J (a.1+D*k) a.2 rs)).map
      (fun k => (a.1+D*k,a.2)))

theorem refine_keeps (D E J p m j : Nat) (hD : 0<D) (hE : 0<E) (div : D∣E)
    (rs : List Row) (ready : good E rs=true) (cs : List (Nat×Nat))
    (mem : (m%D,j)∈cs) (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%E,j)∈refine D E J rs cs := by
  let k := (m%E)/D
  have hk : k<E/D := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    rw [Nat.div_mul_cancel div]
    exact Nat.mod_lt _ hE
  have hkval : m%D+D*k=m%E := by
    rw [←Nat.mod_mod_of_dvd m div]
    exact Nat.mod_add_div _ _
  have keep : pointReject J (m%D+D*k) j rs=false := by
    cases hb : pointReject J (m%D+D*k) j rs with
    | false => rfl
    | true => exact False.elim (pointReject_sound E p m J _ j rs hkval.symm ready hb H)
  apply List.mem_flatMap.mpr
  refine ⟨(m%D,j),mem,List.mem_map.mpr ⟨k,?_,?_⟩⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hk,by simp [keep]⟩
  · exact congrArg (fun e => (e,j)) hkval

def lastCandidates (J k : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) : List (Nat×Nat) :=
  let first := CubicScopedCosetFinite.candidates J k seeds ps
  let mid := refine 120 360 J (projected 360 (fun _=>0) ps) first
  refine 360 2520 J (projected 2520 (fun _=>0) ps) mid

theorem lastCandidates_keeps (J k p m j : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) (hj : j<2^k) (hm : m%6=2∨m%6=4)
    (hp : NoFactors (qAt J j)) (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%2520,j)∈lastCandidates J k seeds ps := by
  have a := CubicScopedCosetFinite.candidate_mem p m J k j seeds ps hj hm hp H
  have b := refine_keeps 120 360 J p m j (by decide) (by decide) (by decide)
    (projected 360 (fun _=>0) ps) (projected_table_ready 360 (fun _=>0) ps) _ a H
  exact refine_keeps 360 2520 J p m j (by decide) (by decide) (by decide)
    (projected 2520 (fun _=>0) ps) (projected_table_ready 2520 (fun _=>0) ps) _ b H

theorem verified_block (J k p m j : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (ps : List CheckedPeriod) (hj : j<2^k) (hm : m%6=2∨m%6=4)
    (hp : NoFactors (qAt J j))
    (all : ∀ e a, (e,a)∈lastCandidates J k seeds ps → (e,qAt J a)∈tailKeys) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  exact all_listed_pairs_excluded p (qAt J j) m
    (all _ _ (lastCandidates_keeps J k p m j seeds ps hj hm hp H)) H

#print axioms pointReject_sound
#print axioms refine_keeps
#print axioms lastCandidates_keeps
#print axioms verified_block
end CubicGridRefineSparse

