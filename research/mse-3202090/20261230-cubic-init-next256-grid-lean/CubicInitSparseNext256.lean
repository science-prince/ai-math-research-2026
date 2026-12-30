import Init

namespace CubicPhaseTile

def widthMask (w : Nat) : Nat := 2^w-1

def tile (ell pattern : Nat) : Nat → Nat
  | 0 => pattern &&& widthMask ell
  | k+1 =>
     let u := tile ell pattern k
     u ||| (u <<< (ell * 2^k))

theorem tile_spec (ell pattern k j : Nat) :
    (tile ell pattern k).testBit j =
      (decide (j < ell * 2^k) && pattern.testBit (j%ell)) := by
  induction k generalizing j with
  | zero =>
      by_cases hj : j<ell
      · simp [tile,widthMask,hj,Nat.mod_eq_of_lt hj]
      · simp [tile,widthMask,hj]
  | succ k ih =>
      let f := ell*2^k
      change (tile ell pattern k ||| (tile ell pattern k <<< f)).testBit j = _
      have hc : ell*2^(k+1)=f+f := by
        change ell*2^(k+1)=ell*2^k+ell*2^k
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih j,ih (j-f),hc]
      change ((decide (j<f) && pattern.testBit (j%ell)) ||
        (decide (f≤j) && (decide (j-f<f) && pattern.testBit ((j-f)%ell)))) =
        (decide (j<f+f) && pattern.testBit (j%ell))
      by_cases hj : j<f
      · have hf := Nat.not_le_of_lt hj
        have hs := Nat.lt_of_lt_of_le hj (Nat.le_add_right f f)
        simp [hj,hf,hs]
      · have hf := Nat.le_of_not_lt hj
        have hs := Nat.sub_lt_iff_lt_add (b:=f) (c:=f) hf
        have hr : (j-f)%ell=j%ell := by
          calc
           (j-f)%ell = ((j-f)+ell*2^k)%ell :=
             (Nat.add_mul_mod_self_left _ _ _).symm
           _ = j%ell := by
             change ((j-f)+f)%ell=j%ell
             rw [Nat.sub_add_cancel hf]
        simp [hj,hf,hs,hr]

def shifted (ell pattern k J w : Nat) : Nat :=
  ((tile ell pattern k) >>> (J%ell)) &&& widthMask w

theorem shifted_spec (ell pattern k J w j : Nat) :
    (shifted ell pattern k J w).testBit j =
      ((decide (J%ell+j<ell*2^k) && pattern.testBit ((J+j)%ell)) &&
       decide (j<w)) := by
  simp only [shifted,widthMask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,tile_spec,Nat.mod_add_mod]

theorem grid_mod_period (A B J j ell : Nat) :
    (A+B*(J+j))%ell=(A+B*((J+j)%ell))%ell := by
  let M := (J+j)%ell
  let Q := (J+j)/ell
  have decomp : J+j=M+ell*Q := (Nat.mod_add_div (J+j) ell).symm
  calc
    _ = ((A+B*M)+ell*(B*Q))%ell := by
      rw [decomp,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm B ell]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem one_factor_mask (ell r k J w j : Nat)
    (root : (25+24*r)%ell=0)
    (hit : (shifted ell (2^r) k J w).testBit j=true) :
    ell ∣ (25+24*(J+j)) := by
  rw [shifted_spec] at hit
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  have hr : r=(J+j)%ell := by
    rw [Nat.testBit_two_pow] at h
    exact of_decide_eq_true h
  apply Nat.dvd_of_mod_eq_zero
  rw [grid_mod_period,←hr,root]

theorem shifted_first_word :
    shifted 5 5 2 3 16=0x5294 := by decide +kernel

#print axioms tile_spec
#print axioms shifted_spec
#print axioms grid_mod_period
#print axioms one_factor_mask
#print axioms shifted_first_word

end CubicPhaseTile


namespace CubicInitSharedPhase

def dpow (q ell m : Nat) : Nat := ((q%ell)^m)%ell
theorem dpow_eq (q ell m : Nat) : dpow q ell m=q^m%ell :=
  (Nat.pow_mod q m ell).symm

def pass (q ell m : Nat) : Bool :=
  let r := dpow q ell m
  (List.range ell).any (fun a=>decide ((a^3+q%ell)%ell=(r+a)%ell))

theorem passes_equation (p q ell m : Nat) (h0 : 0<ell)
    (H : p^3+q=q^m+p) : pass q ell m=true := by
  unfold pass
  apply List.any_eq_true.mpr
  refine ⟨p%ell,List.mem_range.mpr (Nat.mod_lt _ h0),?_⟩
  apply decide_eq_true
  rw [dpow_eq]
  calc
    (((p%ell)^3+q%ell)%ell) =
      (((p%ell)^3)%ell+q%ell)%ell :=
      (Nat.mod_add_mod ((p%ell)^3) ell (q%ell)).symm
    _ = (p^3+q)%ell := by
      rw [←Nat.pow_mod p 3 ell,←Nat.add_mod]
    _ = (q^m+p)%ell := congrArg (fun x : Nat=>x%ell) H
    _ = _ := Nat.add_mod _ _ _

theorem power_period (q ell d m : Nat) (hl : 1<ell)
    (hp : q^d%ell=1) : q^m%ell=q^(m%d)%ell := by
  calc
    _ = q^(m%d+d*(m/d))%ell :=
      congrArg (fun k : Nat=>q^k%ell) (Nat.mod_add_div m d).symm
    _ = (q^(m%d)*(q^d)^(m/d))%ell := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by
      rw [Nat.mul_mod,Nat.pow_mod (q^d) (m/d) ell,hp,Nat.one_pow,
        Nat.mod_eq_of_lt hl,Nat.mul_one,Nat.mod_mod]

theorem pass_period (q ell d m : Nat) (hl : 1<ell)
    (hp : q^d%ell=1) : pass q ell m=pass q ell (m%d) := by
  have h : dpow q ell m=dpow q ell (m%d) := by
    rw [dpow_eq,dpow_eq,power_period q ell d m hl hp]
  unfold pass
  rw [h]

def goodLift (D q e ell j : Nat) : Bool := pass q ell (e+D*j)

theorem lift_kept (p q m D e ell h : Nat)
    (he : m%D=e) (hl : 1<ell)
    (hp : q^(D*h)%ell=1)
    (H : p^3+q=q^m+p) :
    goodLift D q e ell (m/D%h)=true := by
  have raw := passes_equation p q ell m (Nat.zero_lt_of_lt hl) H
  rw [pass_period q ell (D*h) m hl hp] at raw
  have ex : e+D*(m/D%h)=m%(D*h) := by
    rw [←he]
    exact (Nat.mod_mul (x:=m) (a:=D) (b:=h)).symm
  unfold goodLift
  rwa [ex]

structure Witness where
  ell : Nat
  h : Nat

def witnessOK (D q e g j : Nat) (w : Witness) : Bool :=
  (decide (1<w.ell ∧ 0<w.h ∧ g∣w.h) &&
    (dpow q w.ell (D*w.h)==1)) &&
  (List.range (w.h/g)).all (fun r => !(goodLift D q e w.ell (j+g*r)))

def coverOK (D q e g : Nat) (ws : Array Witness) : Bool :=
  decide (0<g) && (List.range g).all (fun j=>witnessOK D q e g j (ws.getD j ⟨0,0⟩))

theorem witness_sound (p q m D e g j : Nat) (w : Witness)
    (he : m%D=e) (hg : 0<g) (hj : m/D%g=j)
    (ok : witnessOK D q e g j w=true) : p^3+q≠q^m+p := by
  intro H
  obtain ⟨ready,reject⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨props,period⟩ := Bool.and_eq_true_iff.mp ready
  have ⟨hl,hh,hd⟩ : 1<w.ell ∧ 0<w.h ∧ g∣w.h := of_decide_eq_true props
  have hper : q^(D*w.h)%w.ell=1 := by
    have hv : dpow q w.ell (D*w.h)=1 := beq_iff_eq.mp period
    rwa [dpow_eq] at hv
  let k := m/D%w.h
  have hk : k<w.h := Nat.mod_lt _ hh
  have hkg : k%g=j := (Nat.mod_mod_of_dvd _ hd).trans hj
  have hr : k/g<w.h/g := by
    apply (Nat.div_lt_iff_lt_mul hg).mpr
    rwa [Nat.div_mul_cancel hd]
  have form : j+g*(k/g)=k := by rw [←hkg]; exact Nat.mod_add_div k g
  have bk := lift_kept p q m D e w.ell w.h he hl hper H
  have r0 := (List.all_eq_true.mp reject) (k/g) (List.mem_range.mpr hr)
  rw [form,bk] at r0
  exact Bool.false_ne_true r0

theorem cover_sound (p q m D e g : Nat) (ws : Array Witness)
    (he : m%D=e) (ok : coverOK D q e g ws=true) : p^3+q≠q^m+p := by
  obtain ⟨hgB,all⟩ := Bool.and_eq_true_iff.mp ok
  have hg : 0<g := of_decide_eq_true hgB
  let j := m/D%g
  have jm : j∈List.range g := List.mem_range.mpr (Nat.mod_lt _ hg)
  exact witness_sound p q m D e g j _ he hg rfl ((List.all_eq_true.mp all) j jm)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
theorem low_mixed : coverOK 120 4993 82 2 #[⟨97,4⟩,⟨17,2⟩]=true := by decide +kernel
theorem high_mixed : coverOK 120 307546417 32 3 #[⟨109,9⟩,⟨19,3⟩,⟨37,3⟩]=true := by decide +kernel
theorem modulus_equals_base_rejected :
    coverOK 120 73 4 3 #[⟨73,3⟩,⟨73,3⟩,⟨2161,3⟩]=false := by decide +kernel
theorem missing_witness_rejected :
    coverOK 120 307523137 16 3 #[⟨19,3⟩,⟨37,3⟩]=false := by decide +kernel

#print axioms dpow_eq
#print axioms passes_equation
#print axioms power_period
#print axioms pass_period
#print axioms lift_kept
#print axioms witness_sound
#print axioms cover_sound
#print axioms low_mixed
#print axioms high_mixed
#print axioms modulus_equals_base_rejected
#print axioms missing_witness_rejected
end CubicInitSharedPhase


namespace CubicInitPhaseRows
open CubicPhaseTile CubicInitSharedPhase

theorem dpow_q_congr (q q' ell m : Nat) (h : q%ell=q'%ell) :
    dpow q ell m=dpow q' ell m := by
  unfold dpow
  rw [h]

theorem pass_q_congr (q q' ell m : Nat) (h : q%ell=q'%ell) :
    pass q ell m=pass q' ell m := by
  unfold pass
  rw [dpow_q_congr _ _ _ _ h,h]

theorem witness_q_congr (D q q' e g j : Nat) (w : Witness)
    (h : q%w.ell=q'%w.ell) :
    witnessOK D q e g j w=witnessOK D q' e g j w := by
  unfold witnessOK goodLift
  simp only [dpow_q_congr _ _ _ _ h,pass_q_congr _ _ _ _ h]

def bitsOf (f : Nat→Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun a w=>2^(f a) ||| w) 0

theorem bits_spec (f : Nat→Nat) (xs : List Nat) (j : Nat) :
    (bitsOf f xs).testBit j=true ↔ ∃ a, a∈xs ∧ f a=j := by
  induction xs with
  | nil => simp [bitsOf]
  | cons a xs ih =>
    change ((2^(f a)) ||| bitsOf f xs).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_iff,ih]
    constructor
    · rintro (h|⟨b,hb,z⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨b,List.mem_cons_of_mem a hb,z⟩
    · rintro ⟨b,hb,z⟩
      rcases List.mem_cons.mp hb with h|h
      · exact Or.inl (h ▸ z)
      · exact Or.inr ⟨b,h,z⟩

structure PhaseRow where
  e : Nat
  ell : Nat
  fuel : Nat
  lanes : List (Nat×Nat)

def rowSeed (r : PhaseRow) : Nat := bitsOf id (r.lanes.map Prod.fst)
def rowGood (D : Nat) (r : PhaseRow) : Bool :=
  r.lanes.all (fun v=>witnessOK D (25+24*v.1) r.e 1 0 ⟨r.ell,v.2⟩)
def rowMask (J w : Nat) (r : PhaseRow) : Nat :=
  shifted r.ell (rowSeed r) r.fuel J w

theorem row_sound (p m D J w j : Nat) (r : PhaseRow) (hm : m%D=r.e)
    (good : rowGood D r=true) (hit : (rowMask J w r).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  unfold rowMask at hit
  rw [shifted_spec] at hit
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  obtain ⟨a,ha,ae⟩ := (bits_spec id (r.lanes.map Prod.fst) ((J+j)%r.ell)).mp h
  obtain ⟨v,vMem,ev⟩ := List.mem_map.mp ha
  have vLane : v.1=(J+j)%r.ell := ev.trans ae
  have qe : (25+24*(J+j))%r.ell=(25+24*v.1)%r.ell := by
    rw [grid_mod_period,←vLane]
  have goodAt := (List.all_eq_true.mp good) v vMem
  have win := (witness_q_congr D (25+24*(J+j)) (25+24*v.1)
    r.e 1 0 ⟨r.ell,v.2⟩ qe).trans goodAt
  exact witness_sound p (25+24*(J+j)) m D r.e 1 0
    ⟨r.ell,v.2⟩ hm (by decide) (Nat.mod_one _) win

def badMask (J w e : Nat) (rows : List PhaseRow) : Nat :=
  rows.foldr (fun r mask=>if r.e=e then rowMask J w r ||| mask else mask) 0
def tableGood (D : Nat) (rows : List PhaseRow) : Bool := rows.all (rowGood D)

theorem table_sound (p m D J w j : Nat) (rows : List PhaseRow)
    (good : tableGood D rows=true) (hit : (badMask J w (m%D) rows).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  induction rows with
  | nil => simp [badMask] at hit
  | cons r rs ih =>
    have ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp good
    by_cases hr : r.e=m%D
    · change (if r.e=m%D then rowMask J w r ||| badMask J w (m%D) rs
        else badMask J w (m%D) rs).testBit j=true at hit
      rw [if_pos hr,Nat.testBit_or] at hit
      rcases Bool.or_eq_true_iff.mp hit with h|h
      · exact row_sound p m D J w j r hr.symm ok h
      · exact ih rest h
    · apply ih rest
      simpa [badMask,hr] using hit

def sample : PhaseRow := ⟨2,7,4,[(3,1)]⟩
theorem sample_valid : tableGood 120 [sample]=true := by decide +kernel
theorem sample_bit : (badMask 0 64 2 [sample]).testBit 3=true := by decide +kernel
theorem sample_excludes (p m : Nat) (hm : m%120=2) : p^3+97≠97^m+p := by
  apply table_sound p m 120 0 64 3 [sample] sample_valid
  rw [hm]
  exact sample_bit

#print axioms dpow_q_congr
#print axioms pass_q_congr
#print axioms witness_q_congr
#print axioms bits_spec
#print axioms row_sound
#print axioms table_sound
#print axioms sample_valid
#print axioms sample_bit
#print axioms sample_excludes
end CubicInitPhaseRows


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


namespace CubicInitSparsePhaseBlock
open CubicPhaseTile CubicInitSharedPhase CubicInitPhaseRows CubicInitPhaseBlock
open CubicInitSparseLanes

def groupsOK (D : Nat) (rows : Array (List PhaseRow)) : Bool :=
  (List.range D).all (fun e=>tableGood D (rows.getD e []))

def primeBits (J w : Nat) (factors : Array Nat) : Nat :=
  bitsOf id ((List.range w).filter (fun j=>!(factorOK (qAt J j) (factors.getD j 0))))

theorem primeBits_keeps (J w j : Nat) (factors : Array Nat)
    (hj : j<w) (hp : NoFactors (qAt J j)) :
    (primeBits J w factors).testBit j=true := by
  have hfalse : factorOK (qAt J j) (factors.getD j 0)=false := by
    cases hb : factorOK (qAt J j) (factors.getD j 0)
    · rfl
    · exact False.elim ((factor_sound _ _ hb) hp)
  apply (bits_spec id _ _).mpr
  refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,?_⟩,rfl⟩
  rw [hfalse]
  rfl

def sparseCandidates (J k : Nat) (factors : Array Nat) (rows : Array (List PhaseRow)) :
    List (Nat×Nat) :=
  let w := 2^k
  let primes := primeBits J w factors
  exponentPhases.flatMap fun e=>
    let survived := primes &&& (widthMask w ^^^ badMask J w e (rows.getD e []))
    (offsets k survived).map (fun j=>(e,j))

theorem sparse_candidate_mem (p m J k j : Nat) (factors : Array Nat) (rows : Array (List PhaseRow))
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (ok : groupsOK 120 rows=true) (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%120,j)∈sparseCandidates J k factors rows := by
  have me : m%120∈exponentPhases := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    change decide (m%120%6=2∨m%120%6=4)=true
    rw [Nat.mod_mod_of_dvd _ (show 6∣120 by decide)]
    exact decide_eq_true hm
  have tableAt := (List.all_eq_true.mp ok) (m%120) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have badBit : (badMask J (2^k) (m%120) (rows.getD (m%120) [])).testBit j=false := by
    cases h : (badMask J (2^k) (m%120) (rows.getD (m%120) [])).testBit j
    · rfl
    · exact False.elim ((table_sound p m 120 J (2^k) j _ tableAt h) H)
  have pf := primeBits_keeps J (2^k) j factors hj hp
  apply List.mem_flatMap.mpr
  refine ⟨m%120,me,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  apply (mem_offsets k _ j).mpr
  refine ⟨hj,?_⟩
  rw [Nat.testBit_and,Nat.testBit_xor,pf,badBit,widthMask,Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem sparseBlock_excludes (p m J k j : Nat) (factors : Array Nat)
    (rows : Array (List PhaseRow)) (ws : List CoverCert)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (ok : groupsOK 120 rows=true)
    (checked : checkCover J (sparseCandidates J k factors rows) ws=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have hm' := sparse_candidate_mem p m J k j factors rows hj hm hp ok H
  obtain ⟨a,proof⟩ := checkCover_mem J (m%120) j _ ws hm' checked
  exact (cover_sound p _ m 120 _ a.g a.ws rfl proof) H

#print axioms primeBits_keeps
#print axioms sparse_candidate_mem
#print axioms sparseBlock_excludes

def rowsNext256 : Array (List PhaseRow) := #[
  [],[],[⟨2,5,6,[(1,1),(3,1)]⟩,⟨2,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨2,7,6,[(0,1),(3,1),(4,1)]⟩,⟨2,17,4,[(0,1),(4,1)]⟩,⟨2,11,5,[(7,1)]⟩,⟨2,61,3,[(2,1)]⟩,⟨2,19,4,[(1,1),(4,1)]⟩,⟨2,41,3,[(13,1)]⟩,⟨2,31,4,[(27,1)]⟩],[],[⟨4,11,5,[(1,1),(2,1),(3,1),(5,1),(7,1),(8,1)]⟩,⟨4,17,4,[(4,1),(6,1),(8,1),(14,1)]⟩,⟨4,131,2,[(2,1)]⟩,⟨4,7,6,[(3,1)]⟩,⟨4,5,6,[(1,1),(2,1)]⟩,⟨4,41,3,[(21,1),(27,1)]⟩,⟨4,31,4,[(5,1),(9,1),(12,1)]⟩,⟨4,61,3,[(41,1)]⟩,⟨4,29,4,[(19,1)]⟩],[],[],[],[⟨8,31,4,[(10,1),(14,1),(26,1)]⟩,⟨8,7,6,[(0,1),(3,1),(4,1)]⟩,⟨8,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨8,5,6,[(1,1),(2,1)]⟩,⟨8,19,4,[(4,1)]⟩,⟨8,17,4,[(6,1),(8,1)]⟩,⟨8,137,2,[(85,1)]⟩,⟨8,11,5,[(8,1)]⟩,⟨8,61,3,[(42,1)]⟩,⟨8,41,3,[(17,1)]⟩],[],[⟨10,5,6,[(1,1),(3,1)]⟩,⟨10,61,3,[(20,1)]⟩,⟨10,7,6,[(3,1)]⟩,⟨10,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨10,71,3,[(64,1)]⟩,⟨10,31,4,[(3,1),(5,1),(18,1),(21,1)]⟩,⟨10,41,3,[(13,1),(20,1)]⟩,⟨10,13,5,[(2,1),(7,1)]⟩,⟨10,17,4,[(4,1),(6,1),(14,1)]⟩,⟨10,73,3,[(62,3)]⟩,⟨10,37,3,[(3,1),(21,1)]⟩],[],
  [],[],[⟨14,5,6,[(1,1),(3,1)]⟩,⟨14,13,5,[(1,1),(2,1),(4,1)]⟩,⟨14,7,6,[(0,1),(3,1),(4,1)]⟩,⟨14,11,5,[(1,1),(2,1),(3,1),(7,1),(8,1)]⟩,⟨14,17,4,[(1,1),(5,1)]⟩,⟨14,19,4,[(4,1)]⟩,⟨14,61,3,[(2,1)]⟩],[],[⟨16,11,5,[(2,1),(5,1)]⟩,⟨16,17,4,[(1,1),(6,1),(8,1),(14,1)]⟩,⟨16,1201,0,[(264,1)]⟩,⟨16,7,6,[(3,1)]⟩,⟨16,5,6,[(1,1),(2,1)]⟩,⟨16,31,4,[(10,1),(18,1)]⟩,⟨16,41,3,[(6,1),(11,1),(32,1),(36,1)]⟩,⟨16,37,3,[(2,1)]⟩,⟨16,229,1,[(79,1)]⟩,⟨16,211,1,[(122,1)]⟩,⟨16,13,5,[(5,1),(10,1)]⟩,⟨16,73,3,[(19,1)]⟩,⟨16,151,2,[(101,1)]⟩,⟨16,541,0,[(404,1)]⟩,⟨16,191,1,[(47,1)]⟩,⟨16,433,1,[(35,1)]⟩,⟨16,29,4,[(19,1)]⟩,⟨16,241,1,[(27,1)]⟩],[],[],[],[⟨20,41,3,[(12,1)]⟩,⟨20,7,6,[(0,1),(3,1),(4,1)]⟩,⟨20,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨20,5,6,[(1,1),(2,1)]⟩,⟨20,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨20,17,4,[(4,1),(6,1)]⟩,⟨20,31,4,[(18,1)]⟩,⟨20,19,4,[(4,1)]⟩],[],[⟨22,5,6,[(1,1),(3,1)]⟩,⟨22,41,3,[(17,1),(18,1),(19,1),(26,1)]⟩,⟨22,7,6,[(3,1)]⟩,⟨22,17,4,[(1,1),(5,1),(6,1),(7,2),(8,1),(14,1)]⟩,⟨22,11,5,[(7,1)]⟩,⟨22,31,4,[(1,1),(5,1)]⟩,⟨22,661,0,[(289,1)]⟩,⟨22,13,5,[(2,1),(7,1)]⟩,⟨22,71,3,[(38,1)]⟩,⟨22,181,1,[(130,1)]⟩],[],
  [],[],[⟨26,5,6,[(1,1),(3,1)]⟩,⟨26,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨26,7,6,[(0,1),(3,1),(4,1)]⟩,⟨26,17,4,[(0,1),(4,1)]⟩,⟨26,43,3,[(24,1)]⟩,⟨26,31,4,[(18,1),(28,1)]⟩,⟨26,19,4,[(1,1),(4,1)]⟩,⟨26,151,2,[(145,1)]⟩,⟨26,11,5,[(2,1)]⟩,⟨26,41,3,[(0,1),(10,1)]⟩],[],[⟨28,2081,0,[(258,1)]⟩,⟨28,17,4,[(4,1),(6,1),(8,1),(14,1)]⟩,⟨28,41,3,[(2,1),(17,1),(18,1),(34,1),(38,1)]⟩,⟨28,7,6,[(3,1)]⟩,⟨28,5,6,[(1,1),(2,1)]⟩,⟨28,73,3,[(54,1)]⟩,⟨28,37,3,[(2,1)]⟩,⟨28,229,1,[(79,1)]⟩,⟨28,241,1,[(72,2)]⟩,⟨28,211,1,[(122,1)]⟩,⟨28,13,5,[(5,1),(10,1)]⟩,⟨28,137,2,[(85,1)]⟩,⟨28,61,3,[(37,1),(59,1)]⟩,⟨28,271,1,[(113,1)]⟩,⟨28,11,5,[(8,1)]⟩,⟨28,881,0,[(443,2)]⟩,⟨28,29,4,[(19,1)]⟩],[],[],[],[⟨32,41,3,[(12,1),(17,1)]⟩,⟨32,7,6,[(0,1),(3,1),(4,1)]⟩,⟨32,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨32,5,6,[(1,1),(2,1)]⟩,⟨32,19,4,[(4,1)]⟩,⟨32,11,5,[(7,1)]⟩,⟨32,17,4,[(6,1),(8,1)]⟩,⟨32,61,3,[(2,1),(42,1)]⟩],[],[⟨34,5,6,[(1,1),(3,1)]⟩,⟨34,41,3,[(18,1),(19,1)]⟩,⟨34,7,6,[(3,1)]⟩,⟨34,11,5,[(1,1),(2,1),(3,1),(7,1),(8,1)]⟩,⟨34,31,4,[(5,1),(24,1)]⟩,⟨34,409,1,[(307,1)]⟩,⟨34,13,5,[(2,1),(7,1)]⟩,⟨34,421,1,[(362,1)]⟩,⟨34,17,4,[(4,1),(6,1)]⟩],[],
  [],[],[⟨38,5,6,[(1,1),(3,1)]⟩,⟨38,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨38,7,6,[(0,1),(3,1),(4,1)]⟩,⟨38,11,5,[(8,1)]⟩,⟨38,43,3,[(24,1)]⟩,⟨38,17,4,[(1,1),(5,1)]⟩,⟨38,61,3,[(54,1)]⟩,⟨38,19,4,[(4,1)]⟩,⟨38,31,4,[(26,1)]⟩,⟨38,41,3,[(10,1)]⟩],[],[⟨40,41,3,[(12,1)]⟩,⟨40,17,4,[(1,1),(6,1),(8,1),(14,1)]⟩,⟨40,131,2,[(2,1)]⟩,⟨40,7,6,[(3,1)]⟩,⟨40,5,6,[(1,1),(2,1)]⟩,⟨40,31,4,[(3,1),(5,1),(9,1),(12,1),(14,1),(18,1),(26,1)]⟩,⟨40,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨40,101,2,[(5,1)]⟩,⟨40,13,5,[(10,1)]⟩,⟨40,151,2,[(101,1)]⟩,⟨40,73,3,[(26,1)]⟩,⟨40,29,4,[(19,1)]⟩],[],[],[],[⟨44,11,5,[(1,1),(2,1),(3,1),(5,1),(7,1),(8,1)]⟩,⟨44,7,6,[(0,1),(3,1),(4,1)]⟩,⟨44,13,5,[(4,1)]⟩,⟨44,5,6,[(1,1),(2,1)]⟩,⟨44,17,4,[(4,1),(6,1),(8,1)]⟩,⟨44,19,4,[(4,1),(12,3)]⟩],[],[⟨46,5,6,[(1,1),(3,1)]⟩,⟨46,61,3,[(20,1),(37,1)]⟩,⟨46,7,6,[(3,1)]⟩,⟨46,41,3,[(0,1),(26,1),(38,1)]⟩,⟨46,11,5,[(2,1)]⟩,⟨46,43,3,[(24,1)]⟩,⟨46,31,4,[(10,1),(18,1)]⟩,⟨46,17,4,[(1,1),(5,1),(6,1),(7,2),(8,1)]⟩,⟨46,13,5,[(2,1),(7,1)]⟩,⟨46,241,1,[(81,1)]⟩,⟨46,1201,0,[(427,1)]⟩,⟨46,191,1,[(47,1)]⟩,⟨46,37,3,[(21,1)]⟩],[],
  [],[],[⟨50,5,6,[(1,1),(3,1)]⟩,⟨50,13,5,[(1,1),(4,1)]⟩,⟨50,7,6,[(0,1),(3,1),(4,1)]⟩,⟨50,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨50,31,4,[(3,1),(6,1),(18,1)]⟩,⟨50,41,3,[(13,1),(20,1)]⟩,⟨50,19,4,[(1,1),(4,1)]⟩,⟨50,17,4,[(4,1)]⟩,⟨50,151,2,[(145,1)]⟩],[],[⟨52,41,3,[(2,1),(5,1),(12,1),(17,1)]⟩,⟨52,17,4,[(4,1),(6,1),(8,1),(14,1)]⟩,⟨52,1201,0,[(264,1)]⟩,⟨52,7,6,[(3,1)]⟩,⟨52,5,6,[(1,1),(2,1)]⟩,⟨52,73,3,[(54,1)]⟩,⟨52,31,4,[(1,1),(5,1),(7,1)]⟩,⟨52,11,5,[(7,1)]⟩,⟨52,37,3,[(2,1)]⟩,⟨52,229,1,[(79,1)]⟩,⟨52,131,2,[(51,1)]⟩,⟨52,337,1,[(27,1)]⟩,⟨52,271,1,[(113,1)]⟩,⟨52,13,5,[(5,1),(10,1)]⟩,⟨52,191,1,[(61,1)]⟩,⟨52,61,3,[(37,1)]⟩,⟨52,29,4,[(19,1)]⟩],[],[],[],[⟨56,11,5,[(2,1),(5,1)]⟩,⟨56,7,6,[(0,1),(3,1),(4,1)]⟩,⟨56,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨56,5,6,[(1,1),(2,1)]⟩,⟨56,19,4,[(4,1),(12,3)]⟩,⟨56,41,3,[(6,1)]⟩,⟨56,17,4,[(6,1),(8,1)]⟩,⟨56,31,4,[(18,1)]⟩,⟨56,211,1,[(197,1)]⟩,⟨56,61,3,[(2,1)]⟩,⟨56,181,1,[(147,1)]⟩],[],[⟨58,5,6,[(1,1),(3,1)]⟩,⟨58,41,3,[(13,1),(17,1),(18,1),(19,1),(35,1)]⟩,⟨58,7,6,[(3,1)]⟩,⟨58,11,5,[(8,1)]⟩,⟨58,61,3,[(2,1),(33,1),(37,1)]⟩,⟨58,43,3,[(24,1)]⟩,⟨58,73,3,[(65,1),(67,1)]⟩,⟨58,17,4,[(0,1),(4,1),(6,1),(8,1),(14,1)]⟩,⟨58,13,5,[(2,1),(7,1)]⟩,⟨58,181,1,[(0,1)]⟩,⟨58,37,3,[(3,1),(21,1),(31,1)]⟩],[],
  [],[],[⟨62,5,6,[(1,1),(3,1)]⟩,⟨62,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨62,7,6,[(0,1),(3,1),(4,1)]⟩,⟨62,41,3,[(19,1),(26,1)]⟩,⟨62,11,5,[(7,1)]⟩,⟨62,17,4,[(1,1),(5,1)]⟩,⟨62,19,4,[(4,1)]⟩,⟨62,31,4,[(27,1)]⟩],[],[⟨64,11,5,[(1,1),(2,1),(3,1),(5,1),(7,1),(8,1)]⟩,⟨64,17,4,[(1,1),(6,1),(8,1),(14,1)]⟩,⟨64,41,3,[(18,1),(21,1)]⟩,⟨64,7,6,[(3,1)]⟩,⟨64,5,6,[(1,1),(2,1)]⟩,⟨64,31,4,[(5,1),(9,1),(12,1)]⟩,⟨64,661,0,[(429,1)]⟩,⟨64,61,3,[(41,1)]⟩,⟨64,29,4,[(19,1)]⟩],[],[],[],[⟨68,31,4,[(10,1)]⟩,⟨68,7,6,[(0,1),(3,1),(4,1)]⟩,⟨68,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨68,5,6,[(1,1),(2,1)]⟩,⟨68,19,4,[(4,1)]⟩,⟨68,17,4,[(4,1),(6,1),(8,1)]⟩,⟨68,137,2,[(85,1)]⟩,⟨68,11,5,[(8,1)]⟩,⟨68,61,3,[(42,1)]⟩,⟨68,41,3,[(17,1)]⟩],[],[⟨70,5,6,[(1,1),(3,1)]⟩,⟨70,61,3,[(20,1)]⟩,⟨70,7,6,[(3,1)]⟩,⟨70,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨70,17,4,[(1,1),(5,1),(6,1),(14,1)]⟩,⟨70,31,4,[(3,1),(5,1),(18,1),(26,1)]⟩,⟨70,13,5,[(2,1),(7,1)]⟩,⟨70,2129,0,[(427,1)]⟩,⟨70,41,3,[(5,1)]⟩,⟨70,37,3,[(21,1)]⟩],[],
  [],[],[⟨74,5,6,[(1,1),(3,1)]⟩,⟨74,13,5,[(1,1),(2,1),(4,1)]⟩,⟨74,7,6,[(0,1),(3,1),(4,1)]⟩,⟨74,11,5,[(1,1),(2,1),(3,1),(7,1),(8,1)]⟩,⟨74,61,3,[(2,1)]⟩,⟨74,19,4,[(1,1),(4,1)]⟩,⟨74,17,4,[(4,1)]⟩],[],[⟨76,11,5,[(2,1),(5,1)]⟩,⟨76,17,4,[(4,1),(6,1),(8,1),(14,1)]⟩,⟨76,1201,0,[(264,1)]⟩,⟨76,7,6,[(3,1)]⟩,⟨76,5,6,[(1,1),(2,1)]⟩,⟨76,41,3,[(11,1),(27,1)]⟩,⟨76,31,4,[(10,1),(18,1)]⟩,⟨76,37,3,[(2,1)]⟩,⟨76,229,1,[(79,1)]⟩,⟨76,211,1,[(122,1)]⟩,⟨76,13,5,[(5,1),(10,1)]⟩,⟨76,337,1,[(27,1)]⟩,⟨76,241,1,[(143,1)]⟩,⟨76,151,2,[(101,1)]⟩,⟨76,541,0,[(404,1)]⟩,⟨76,61,3,[(16,1)]⟩,⟨76,433,1,[(35,1)]⟩,⟨76,29,4,[(19,1)]⟩,⟨76,601,0,[(509,1)]⟩],[],[],[],[⟨80,41,3,[(6,1),(12,1)]⟩,⟨80,7,6,[(0,1),(3,1),(4,1)]⟩,⟨80,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨80,5,6,[(1,1),(2,1)]⟩,⟨80,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨80,31,4,[(18,1),(26,1)]⟩,⟨80,17,4,[(6,1)]⟩,⟨80,19,4,[(4,1)]⟩],[],[⟨82,5,6,[(1,1),(3,1)]⟩,⟨82,73,3,[(45,1)]⟩,⟨82,7,6,[(3,1)]⟩,⟨82,17,4,[(0,1),(4,1),(6,1),(8,1),(14,1)]⟩,⟨82,41,3,[(13,1),(17,1),(19,1),(31,1),(34,1)]⟩,⟨82,11,5,[(7,1)]⟩,⟨82,31,4,[(1,1),(5,1)]⟩,⟨82,409,1,[(307,1)]⟩,⟨82,13,5,[(2,1),(7,1)]⟩,⟨82,71,3,[(38,1)]⟩,⟨82,37,3,[(31,1)]⟩,⟨82,181,1,[(130,1)]⟩],[],
  [],[],[⟨86,5,6,[(1,1),(3,1)]⟩,⟨86,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨86,7,6,[(0,1),(3,1),(4,1)]⟩,⟨86,41,3,[(0,1),(26,1)]⟩,⟨86,43,3,[(24,1)]⟩,⟨86,17,4,[(1,1),(5,1)]⟩,⟨86,31,4,[(18,1)]⟩,⟨86,19,4,[(4,1)]⟩,⟨86,61,3,[(2,1)]⟩,⟨86,11,5,[(2,1)]⟩],[],[⟨88,313,1,[(258,1)]⟩,⟨88,17,4,[(1,1),(6,1),(8,1),(14,1)]⟩,⟨88,41,3,[(2,1),(17,1),(18,1),(32,1),(34,1),(38,1)]⟩,⟨88,7,6,[(3,1)]⟩,⟨88,5,6,[(1,1),(2,1)]⟩,⟨88,31,4,[(14,1),(26,1)]⟩,⟨88,37,3,[(2,1)]⟩,⟨88,229,1,[(79,1)]⟩,⟨88,1321,0,[(313,1)]⟩,⟨88,211,1,[(122,1)]⟩,⟨88,13,5,[(5,1),(10,1)]⟩,⟨88,137,2,[(85,1)]⟩,⟨88,61,3,[(37,1),(59,1)]⟩,⟨88,73,3,[(19,1)]⟩,⟨88,11,5,[(8,1)]⟩,⟨88,29,4,[(19,1)]⟩],[],[],[],[⟨92,41,3,[(12,1),(17,1)]⟩,⟨92,7,6,[(0,1),(3,1),(4,1)]⟩,⟨92,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨92,5,6,[(1,1),(2,1)]⟩,⟨92,19,4,[(4,1)]⟩,⟨92,11,5,[(7,1)]⟩,⟨92,17,4,[(4,1),(6,1),(8,1)]⟩,⟨92,61,3,[(42,1)]⟩],[],[⟨94,5,6,[(1,1),(3,1)]⟩,⟨94,131,2,[(2,1)]⟩,⟨94,7,6,[(3,1)]⟩,⟨94,11,5,[(1,1),(2,1),(3,1),(7,1),(8,1)]⟩,⟨94,31,4,[(5,1),(24,1)]⟩,⟨94,17,4,[(1,1),(5,1),(6,1),(7,2)]⟩,⟨94,13,5,[(2,1),(7,1)]⟩,⟨94,661,0,[(429,1)]⟩],[],
  [],[],[⟨98,5,6,[(1,1),(3,1)]⟩,⟨98,13,5,[(1,1),(2,1),(3,1),(4,1)]⟩,⟨98,7,6,[(0,1),(3,1),(4,1)]⟩,⟨98,11,5,[(8,1)]⟩,⟨98,43,3,[(24,1)]⟩,⟨98,61,3,[(2,1),(54,1)]⟩,⟨98,19,4,[(1,1),(4,1)]⟩,⟨98,17,4,[(4,1)]⟩,⟨98,41,3,[(13,1),(37,1)]⟩],[],[⟨100,41,3,[(12,1)]⟩,⟨100,17,4,[(4,1),(6,1),(8,1),(14,1)]⟩,⟨100,131,2,[(2,1)]⟩,⟨100,7,6,[(3,1)]⟩,⟨100,5,6,[(1,1),(2,1)]⟩,⟨100,73,3,[(26,1),(54,1)]⟩,⟨100,31,4,[(3,1),(5,1),(9,1),(12,1),(18,1)]⟩,⟨100,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨100,101,2,[(5,1)]⟩,⟨100,13,5,[(10,1)]⟩,⟨100,151,2,[(101,1)]⟩,⟨100,29,4,[(19,1)]⟩],[],[],[],[⟨104,11,5,[(1,1),(2,1),(3,1),(5,1),(7,1),(8,1)]⟩,⟨104,7,6,[(0,1),(3,1),(4,1)]⟩,⟨104,13,5,[(4,1)]⟩,⟨104,5,6,[(1,1),(2,1)]⟩,⟨104,17,4,[(6,1),(8,1)]⟩,⟨104,19,4,[(4,1),(12,3)]⟩,⟨104,61,3,[(2,1)]⟩],[],[⟨106,5,6,[(1,1),(3,1)]⟩,⟨106,41,3,[(0,1),(18,1),(34,1)]⟩,⟨106,7,6,[(3,1)]⟩,⟨106,17,4,[(0,1),(4,1),(6,1),(8,1)]⟩,⟨106,11,5,[(2,1)]⟩,⟨106,43,3,[(24,1)]⟩,⟨106,73,3,[(62,3),(65,1)]⟩,⟨106,31,4,[(18,1),(28,1)]⟩,⟨106,13,5,[(2,1),(7,1)]⟩,⟨106,61,3,[(37,1)]⟩,⟨106,71,3,[(63,1)]⟩,⟨106,37,3,[(3,1),(21,1),(31,1)]⟩],[],
  [],[],[⟨110,5,6,[(1,1),(3,1)]⟩,⟨110,13,5,[(1,1),(4,1)]⟩,⟨110,7,6,[(0,1),(3,1),(4,1)]⟩,⟨110,11,5,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨110,31,4,[(3,1),(6,1),(18,1),(26,1)]⟩,⟨110,17,4,[(1,1),(5,1)]⟩,⟨110,19,4,[(4,1)]⟩],[],[⟨112,41,3,[(2,1),(12,1),(17,1),(18,1),(32,1),(36,1)]⟩,⟨112,17,4,[(1,1),(6,1),(8,1),(14,1)]⟩,⟨112,7,6,[(3,1)]⟩,⟨112,5,6,[(1,1),(2,1)]⟩,⟨112,31,4,[(1,1),(5,1),(7,1)]⟩,⟨112,11,5,[(7,1)]⟩,⟨112,37,3,[(2,1)]⟩,⟨112,229,1,[(79,1)]⟩,⟨112,131,2,[(51,1)]⟩,⟨112,211,1,[(122,1)]⟩,⟨112,73,3,[(19,1)]⟩,⟨112,13,5,[(5,1),(10,1)]⟩,⟨112,61,3,[(37,1)]⟩,⟨112,29,4,[(19,1)]⟩],[],[],[],[⟨116,11,5,[(2,1),(5,1)]⟩,⟨116,7,6,[(0,1),(3,1),(4,1)]⟩,⟨116,13,5,[(1,1),(4,1),(9,1),(10,1)]⟩,⟨116,5,6,[(1,1),(2,1)]⟩,⟨116,19,4,[(4,1),(12,3)]⟩,⟨116,17,4,[(4,1),(6,1),(8,1)]⟩,⟨116,31,4,[(18,1)]⟩,⟨116,211,1,[(197,1)]⟩,⟨116,181,1,[(147,1)]⟩],[],[⟨118,5,6,[(1,1),(3,1)]⟩,⟨118,409,1,[(264,1)]⟩,⟨118,7,6,[(3,1)]⟩,⟨118,11,5,[(8,1)]⟩,⟨118,17,4,[(1,1),(5,1),(6,1),(7,2),(8,1),(14,1)]⟩,⟨118,43,3,[(24,1)]⟩,⟨118,41,3,[(17,1),(35,1),(38,1)]⟩,⟨118,661,0,[(289,1)]⟩,⟨118,13,5,[(2,1),(7,1)]⟩,⟨118,61,3,[(37,1)]⟩,⟨118,73,3,[(67,1)]⟩,⟨118,31,4,[(26,1)]⟩,⟨118,37,3,[(21,1)]⟩],[]]

def factorsNext256 : Array Nat := #[
  31,11,0,79,5,19,59,0,0,5,13,7,
  11,0,5,0,0,0,7,5,61,0,37,11,
  5,7,0,17,0,5,83,31,7,0,5,43,
  13,0,73,5,0,23,0,19,5,11,7,0,
  0,5,0,0,0,7,5,0,11,0,0,5,
  7,17,13,0,5,59,0,7,29,5,47,0,
  53,89,5,13,0,0,11,5,0,7,79,0,
  5,0,0,23,7,5,0,0,0,31,5,7,
  37,29,0,5,11,13,7,0,5,0,0,0,
  0,5,23,11,17,83,5,0,7,47,0,5,
  0,43,11,7,5,53,29,13,0,5,7,67,
  0,11,5,97,0,7,19,5,13,41,61,0,
  5,0,17,0,0,5,0,7,0,13,5,11,
  23,19,7,5,0,79,89,17,5,7,11,0,
  101,5,37,0,7,0,5,0,19,11,53,5,
  17,0,41,59,5,103,7,0,11,5,0,0,
  13,7,5,19,83,17,67,5,7,0,23,61,
  5,13,0,7,0,5,11,47,0,29,5,0,
  0,31,13,5,107,7,0,41,5,23,0,0,
  7,5,0,13,11,19,5,7,0,71,109,5,
  79,0,7,11,5,0,0,0,17,5,43,89,
  19,0,5,0]

def tailNext256 : List CoverCert := [
  ⟨3,#[⟨37,3⟩,⟨3061,3⟩,⟨181,3⟩]⟩,⟨3,#[⟨271,3⟩,⟨19,3⟩,⟨19,3⟩]⟩,⟨2,#[⟨17,2⟩,⟨433,2⟩]⟩,⟨3,#[⟨19,3⟩,⟨271,3⟩,⟨19,3⟩]⟩,⟨3,#[⟨181,3⟩,⟨37,3⟩,⟨3061,3⟩]⟩,⟨3,#[⟨19,3⟩,⟨19,3⟩,⟨271,3⟩]⟩,⟨2,#[⟨17,2⟩,⟨241,2⟩]⟩,⟨3,#[⟨73,3⟩,⟨541,3⟩,⟨1801,3⟩]⟩,⟨7,#[⟨211,7⟩,⟨29,7⟩,⟨43,7⟩,⟨281,7⟩,⟨29,7⟩,⟨211,7⟩,⟨43,7⟩]⟩,⟨3,#[⟨631,3⟩,⟨181,3⟩,⟨73,3⟩]⟩,⟨5,#[⟨1801,5⟩,⟨101,5⟩,⟨1201,5⟩,⟨601,5⟩,⟨151,5⟩]⟩]

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
#time theorem readyNext256 : groupsOK 120 rowsNext256=true := by decide +kernel
#time theorem checkedNext256 :
    checkCover 256 (sparseCandidates 256 8 factorsNext256 rowsNext256) tailNext256=true := by
  decide +kernel
theorem next256 (p m j : Nat) (hj : j<256) (hp : NoFactors (25+24*(256+j)))
    (hm : m%6=2∨m%6=4) : p^3+(25+24*(256+j))≠(25+24*(256+j))^m+p := by
  exact sparseBlock_excludes p m 256 8 j factorsNext256 rowsNext256 tailNext256 hj hm hp
    readyNext256 checkedNext256

#print axioms readyNext256
#print axioms checkedNext256
#print axioms next256
end CubicInitSparsePhaseBlock
