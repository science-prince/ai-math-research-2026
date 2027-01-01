import GroupVerified
namespace CubicInitSparseLanes

def mask (width : Nat) : Nat := 2^width-1

def offsets : Nat→Nat→List Nat
  | 0,x => if x.testBit 0 then [0] else []
  | k+1,x =>
      if x=0 then []
      else
        let half := 2^k
        offsets k (x &&& mask half) ++
          (offsets k (x >>> half)).map (half+·)

theorem mem_offsets (k x j : Nat) :
    j∈offsets k x ↔ j<2^k ∧ x.testBit j=true := by
  induction k generalizing x j with
  | zero =>
      by_cases h : x.testBit 0=true
      · constructor
        · intro hm
          have j0 : j=0 := by simpa [offsets,h] using hm
          subst j
          exact ⟨by decide,h⟩
        · rintro ⟨h0,h1⟩
          have j0 : j=0 := by omega
          subst j
          simp [offsets,h]
      · constructor
        · intro hm
          simp [offsets,h] at hm
        · rintro ⟨h0,h1⟩
          have j0 : j=0 := by omega
          subst j
          exact False.elim (h h1)
  | succ k ih =>
      by_cases h : x=0
      · simp [offsets,h]
      · let half := 2^k
        have two : 2^(k+1)=half+half := by
          change 2^(k+1)=2^k+2^k
          rw [Nat.pow_succ,Nat.mul_two]
        rw [two]
        change (j∈if x=0 then [] else offsets k (x &&& mask half) ++
          (offsets k (x >>> half)).map (half+·)) ↔ _
        rw [if_neg h]
        constructor
        · intro jm
          rcases List.mem_append.mp jm with a|a
          · obtain ⟨lo,bit⟩ := (ih _ _).mp a
            rw [Nat.testBit_and,mask,Nat.testBit_two_pow_sub_one] at bit
            exact ⟨by change j<half+half; change j<half at lo; omega,
              (Bool.and_eq_true_iff.mp bit).1⟩
          · obtain ⟨a,am,eq⟩ := List.mem_map.mp a
            obtain ⟨ha,bit⟩ := (ih _ _).mp am
            change half+a=j at eq
            have bit' : x.testBit (half+a)=true := by
              simpa only [Nat.testBit_shiftRight] using bit
            rw [eq] at bit'
            exact ⟨by change a<half at ha; omega,bit'⟩
        · rintro ⟨hj,bit⟩
          apply List.mem_append.mpr
          by_cases lo : j<half
          · left
            apply (ih _ _).mpr
            refine ⟨lo,?_⟩
            rw [Nat.testBit_and,mask,Nat.testBit_two_pow_sub_one,bit]
            exact decide_eq_true lo
          · right
            have le : half≤j := Nat.le_of_not_lt lo
            have sub := Nat.sub_add_cancel le
            have rep : half+(j-half)=j := (Nat.add_comm _ _).trans sub
            apply List.mem_map.mpr
            refine ⟨j-half,(ih _ _).mpr ⟨?_,?_⟩,rep⟩
            · change j-half<half
              omega
            · rw [Nat.testBit_shiftRight,rep]
              exact bit

theorem sample_sparse :
    offsets 12 (2^17 ||| 2^191 ||| 2^4001)= [17,191,4001] := by decide +kernel
theorem sample_clipped :
    offsets 7 (2^126 ||| 2^128 ||| 2^612)= [126] := by decide +kernel
#print axioms mem_offsets
#print axioms sample_sparse
#print axioms sample_clipped
end CubicInitSparseLanes


namespace CubicInitPhaseBlock
open CubicInitSharedPhase CubicInitPhaseRows

def qAt (J j : Nat) : Nat := 25+24*(J+j)
def NoFactors (q : Nat) : Prop := ∀ a b : Nat, a*b=q → a=1∨b=1
def factorOK (q d : Nat) : Bool := decide (1<d ∧ d<q ∧ q%d=0)

theorem factor_sound (q d : Nat) (ok : factorOK q d=true) : ¬NoFactors q := by
  intro hq
  have ⟨dl,dr,div⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true ok
  obtain ⟨f,df⟩ := Nat.dvd_of_mod_eq_zero div
  rcases hq d f df.symm with one|one
  · exact (Nat.ne_of_gt dl) one
  · rw [one,Nat.mul_one] at df
    exact (Nat.ne_of_lt dr) df.symm

def exponentPhases : List Nat :=
  (List.range 120).filter (fun e=>decide (e%6=2∨e%6=4))

def candidates (J w : Nat) (factors : Array Nat) (rows : List PhaseRow) : List (Nat×Nat) :=
  exponentPhases.flatMap fun e=>
    let bad := badMask J w e rows
    ((List.range w).filter (fun j=>!(factorOK (qAt J j) (factors.getD j 0)) &&
      !(bad.testBit j))).map (fun j=>(e,j))

theorem candidates_mem (p m J w j : Nat) (factors : Array Nat) (rows : List PhaseRow)
    (hj : j<w) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (rowOK : tableGood 120 rows=true) (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%120,j)∈candidates J w factors rows := by
  have me : m%120∈exponentPhases := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    change decide (m%120%6=2∨m%120%6=4)=true
    rw [Nat.mod_mod_of_dvd _ (show 6∣120 by decide)]
    exact decide_eq_true hm
  have fo : factorOK (qAt J j) (factors.getD j 0)=false := by
    cases hh : factorOK (qAt J j) (factors.getD j 0)
    · rfl
    · exact False.elim ((factor_sound _ _ hh) hp)
  have bo : (badMask J w (m%120) rows).testBit j=false := by
    cases hb : (badMask J w (m%120) rows).testBit j
    · rfl
    · exact False.elim ((table_sound p m 120 J w j rows rowOK hb) H)
  apply List.mem_flatMap.mpr
  refine ⟨m%120,me,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hj,?_⟩
  change (!(factorOK (qAt J j) (factors.getD j 0)) &&
     !((badMask J w (m%120) rows).testBit j))=true
  rw [fo,bo]
  rfl

structure CoverCert where
  g : Nat
  ws : Array Witness

def checkCover (J : Nat) : List (Nat×Nat)→List CoverCert→Bool
  | [],[] => true
  | (e,j)::cs,a::as => coverOK 120 (qAt J j) e a.g a.ws && checkCover J cs as
  | _,_ => false

theorem checkCover_mem (J e j : Nat) (cs : List (Nat×Nat)) (ws : List CoverCert)
    (hmem : (e,j)∈cs) (hc : checkCover J cs ws=true) :
    ∃ a : CoverCert, coverOK 120 (qAt J j) e a.g a.ws=true := by
  induction cs generalizing ws with
  | nil => simp at hmem
  | cons v vs ih =>
    rcases v with ⟨a,b⟩
    cases ws with
    | nil => simp [checkCover] at hc
    | cons w ws =>
        have hit := Bool.and_eq_true_iff.mp hc
        rcases List.mem_cons.mp hmem with same|later
        · cases same
          exact ⟨w,hit.1⟩
        · exact ih ws later hit.2

theorem phaseBlock_excludes (p m J w j : Nat)
    (factors : Array Nat) (rows : List PhaseRow) (ws : List CoverCert)
    (hj : j<w) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (rowOK : tableGood 120 rows=true)
    (checked : checkCover J (candidates J w factors rows) ws=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have mem := candidates_mem p m J w j factors rows hj hm hp rowOK H
  obtain ⟨a,ok⟩ := checkCover_mem J (m%120) j _ ws mem checked
  exact (cover_sound p _ m 120 _ a.g a.ws rfl ok) H

#print axioms factor_sound
#print axioms candidates_mem
#print axioms checkCover_mem
#print axioms phaseBlock_excludes

end CubicInitPhaseBlock



namespace CubicPeriodicComposite
open CubicPhaseTile CubicInitPhaseBlock CubicInitPhaseRows CubicInitSparseLanes CubicInitSharedPhase

structure FactorSeed where
  d : Nat
  residue : Nat

def seedOK (J : Nat) (s : FactorSeed) : Bool :=
  decide (1<s.d ∧ s.d<qAt J 0) && ((25+24*s.residue)%s.d==0)

def factorMask (J w : Nat) (s : FactorSeed) : Nat :=
  if seedOK J s then shifted s.d (2^s.residue) ((w/s.d+1).log2+1) J w else 0

def compositeMask (J w : Nat) (seeds : List FactorSeed) : Nat :=
  seeds.foldr (fun s acc => factorMask J w s ||| acc) 0

theorem factorMask_sound (J w j : Nat) (s : FactorSeed)
    (hit : (factorMask J w s).testBit j=true) : ¬NoFactors (qAt J j) := by
  intro nq
  unfold factorMask at hit
  split at hit
  next hs =>
    obtain ⟨props,r⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨h1,h2⟩ : 1<s.d ∧ s.d<qAt J 0 := of_decide_eq_true props
    have hq : qAt J 0≤qAt J j := by unfold qAt; omega
    have hd : s.d∣qAt J j := one_factor_mask _ _ _ _ _ _ (beq_iff_eq.mp r) hit
    have hcheck : factorOK (qAt J j) s.d=true :=
      decide_eq_true ⟨h1,Nat.lt_of_lt_of_le h2 hq,Nat.mod_eq_zero_of_dvd hd⟩
    exact factor_sound _ _ hcheck nq
  next => simp at hit

theorem compositeMask_sound (J w j : Nat) (seeds : List FactorSeed)
    (hit : (compositeMask J w seeds).testBit j=true) : ¬NoFactors (qAt J j) := by
  induction seeds with
  | nil => simp [compositeMask] at hit
  | cons s ss ih =>
    change (factorMask J w s ||| compositeMask J w ss).testBit j=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
    rcases hit with h|h
    · exact factorMask_sound J w j s h
    · exact ih h

def possiblePrimes (J w : Nat) (seeds : List FactorSeed) : Nat :=
  widthMask w ^^^ compositeMask J w seeds

theorem possiblePrimes_keeps (J w j : Nat) (seeds : List FactorSeed)
    (hj : j<w) (nq : NoFactors (qAt J j)) :
    (possiblePrimes J w seeds).testBit j=true := by
  have h : (compositeMask J w seeds).testBit j=false := by
    cases a : (compositeMask J w seeds).testBit j with
    | false => rfl
    | true => exact False.elim (compositeMask_sound J w j seeds a nq)
  unfold possiblePrimes widthMask
  simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h,hj]


#print axioms factorMask_sound
#print axioms compositeMask_sound
#print axioms possiblePrimes_keeps
end CubicPeriodicComposite

namespace CubicScopedCosetFinite
open CubicPhaseTile CubicInitPhaseBlock CubicInitSparseLanes CubicInitSharedPhase CubicForbiddenBatch CubicPhaseCoset

def tileFuel (w ell : Nat) : Nat := (w/ell+1).log2+1

def rowsAt (w : Nat) (ps : List CheckedPeriod) : List Row :=
  projected 120 (tileFuel w) ps

theorem rowsAt_ready (w : Nat) (ps : List CheckedPeriod) : good 120 (rowsAt w ps)=true :=
  projected_table_ready 120 (tileFuel w) ps

def candidates (J k : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (periods : List CheckedPeriod) : List (Nat×Nat) :=
  let w := 2^k
  let primes := CubicPeriodicComposite.possiblePrimes J w seeds
  let rows := rowsAt w periods
  exponentPhases.flatMap fun e =>
    let surv := primes &&& (widthMask w ^^^ allMask J w e rows)
    (offsets k surv).map (fun j=>(e,j))

theorem candidate_mem (p m J k j : Nat)
    (seeds : List CubicPeriodicComposite.FactorSeed) (periods : List CheckedPeriod)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%120,j)∈candidates J k seeds periods := by
  have me : m%120∈exponentPhases := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    change decide (m%120%6=2∨m%120%6=4)=true
    rw [Nat.mod_mod_of_dvd _ (show 6∣120 by decide)]
    exact decide_eq_true hm
  have badBit : (allMask J (2^k) (m%120) (rowsAt (2^k) periods)).testBit j=false := by
    cases h : (allMask J (2^k) (m%120) (rowsAt (2^k) periods)).testBit j
    · rfl
    · exact False.elim ((CubicPhaseCoset.table_sound 120 p m J (2^k) (m%120) j _ (rowsAt_ready _ _) rfl h) H)
  have pf := CubicPeriodicComposite.possiblePrimes_keeps J (2^k) j seeds hj hp
  apply List.mem_flatMap.mpr
  refine ⟨m%120,me,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  apply (mem_offsets k _ j).mpr
  refine ⟨hj,?_⟩
  rw [Nat.testBit_and,Nat.testBit_xor,pf,badBit,widthMask,Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem block_excludes (p m J k j : Nat) (seeds : List CubicPeriodicComposite.FactorSeed)
    (periods : List CheckedPeriod) (ws : List CoverCert)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (checked : checkCover J (candidates J k seeds periods) ws=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have h := candidate_mem p m J k j seeds periods hj hm hp H
  obtain ⟨a,proof⟩ := checkCover_mem J (m%120) j _ ws h checked
  exact (cover_sound p _ m 120 _ a.g a.ws rfl proof) H

#print axioms rowsAt_ready
#print axioms candidate_mem
#print axioms block_excludes
end CubicScopedCosetFinite
