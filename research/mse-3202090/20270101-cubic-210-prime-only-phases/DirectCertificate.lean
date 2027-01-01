import SevenFinePhases

namespace CubicDirectCertificate
open CubicInitSharedPhase CubicInitPhaseBlock CubicInitCachedImage CubicSyntheticPeriods
open CubicCompactTail CubicGlobalTails CubicSevenFinePhases

def witnessFast (D q e h : Nat) (c : CheckedMark) : Bool :=
  (decide (1<c.ell ∧ 0<h ∧ (1:Nat)∣h) && (fastPow q c.ell (D*h)==1)) &&
  (List.range (h/1)).all (fun r =>
    c.marks.test (subtractMod (fastPow q c.ell (e+D*(0+1*r))) q c.ell))

theorem witnessFast_eq (D q e h : Nat) (c : CheckedMark) :
    witnessFast D q e h c=witnessCheck D q e 1 0 h c := by
  simp only [witnessFast,witnessCheck,fastPow_eq]

theorem witnessSound (D p q m e h : Nat) (c : CheckedMark)
    (hm : m%D=e) (hw : witnessFast D q e h c=true) : p^3+q≠q^m+p :=
  witness_sound p q m D e 1 0 ⟨c.ell,h⟩ hm (by decide) (Nat.mod_one _)
    (witness_replay D q e 1 0 h c (by simpa only [witnessFast_eq] using hw))

inductive Fine
  | certified (c : CheckedMark) (h : Nat)
  | tail

def fineEntry (J e j : Nat) : Fine→Bool
  | .certified c h => witnessFast 2520 (qAt J j) e h c
  | .tail => tailKeys.contains (e,qAt J j)

theorem fineSound (J e j p m : Nat) (f : Fine)
    (hm : m%2520=e) (ok : fineEntry J e j f=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  cases f with
  | certified c h => exact witnessSound 2520 p (qAt J j) m e h c hm ok
  | tail =>
    have hk : (e,qAt J j)∈tailKeys := List.contains_iff_mem.mp ok
    rw [←hm] at hk
    exact all_listed_pairs_excluded p (qAt J j) m hk

inductive Decision where
  | factor (d : Nat)
  | immediate (c : CheckedMark) (h : Nat)
  | refine7 (more : Array Fine)

def entry (J e j : Nat) : Decision→Bool
  | .factor d => factorOK (qAt J j) d
  | .immediate c h => witnessFast 360 (qAt J j) e h c
  | .refine7 rs => (List.range 7).all (fun b =>
      match rs[b]? with
      | none => false
      | some f => fineEntry J (e+360*b) j f)

theorem entrySound (J e j p m : Nat) (v : Decision)
    (he : m%360=e) (hp : NoFactors (qAt J j)) (ok : entry J e j v=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  cases v with
  | factor d => exact False.elim (factor_sound _ _ ok hp)
  | immediate c h => exact witnessSound 360 p (qAt J j) m e h c he ok
  | refine7 rs =>
    let b := m/360%7
    have hB : b∈List.range 7 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have f := List.all_eq_true.mp ok b hB
    have m' : m%2520=e+360*b := by
      rw [←he]
      exact Nat.mod_mul (x:=m) (a:=360) (b:=7)
    cases atB : rs[b]? with
    | none => rw [atB] at f; contradiction
    | some v => rw [atB] at f; exact fineSound J (e+360*b) j p m v m' f

def batch (J e : Nat) : List Nat→List Decision→Bool
  | [],[] => true
  | j::js,x::xs => entry J e j x && batch J e js xs
  | _,_ => false

theorem checkedEntry (J e j : Nat) (ks : List Nat) (vs : List Decision)
    (hk : j∈ks) (ok : batch J e ks vs=true) : ∃ v, entry J e j v=true := by
  induction ks generalizing vs with
  | nil => simp at hk
  | cons a rem ih =>
    cases vs with
    | nil => simp [batch] at ok
    | cons v vs =>
      have vv := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp hk with z|z
      · exact ⟨v,z.symm ▸ vv.1⟩
      · exact ih _ z vv.2

def pack (J e : Nat) (ks : List Nat) (vs : List Decision) (ok : batch J e ks vs=true) :
    CheckedCoarse J e :=
  ⟨ks, fun j p m hj hm hp =>
     let ⟨v,hv⟩ := checkedEntry J e j ks vs hj ok
     entrySound J e j p m v hm hp hv⟩

#print axioms witnessFast_eq
#print axioms witnessSound
#print axioms fineSound
#print axioms entrySound
#print axioms checkedEntry
end CubicDirectCertificate
