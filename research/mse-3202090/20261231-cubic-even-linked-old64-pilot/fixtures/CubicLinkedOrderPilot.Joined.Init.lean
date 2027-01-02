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

def rowsNext64After512 : Array (List PhaseRow) := #[
  [],[],[⟨2,5,4,[(1,1),(3,1)]⟩,⟨2,19,3,[(4,1)]⟩,⟨2,7,4,[(0,1),(3,1),(4,1)]⟩,⟨2,11,3,[(7,1)]⟩,⟨2,13,3,[(1,1),(3,1)]⟩,⟨2,37,2,[(4,1)]⟩,⟨2,17,2,[(8,1)]⟩],[],[⟨4,5,4,[(1,1),(2,1)]⟩,⟨4,11,3,[(1,1),(3,1),(7,1),(8,1)]⟩,⟨4,61,1,[(35,1)]⟩,⟨4,7,4,[(3,1)]⟩,⟨4,73,0,[(23,1),(48,1)]⟩,⟨4,17,2,[(4,1)]⟩],[],[],[],[⟨8,5,4,[(1,1),(2,1)]⟩,⟨8,7,4,[(0,1),(3,1),(4,1)]⟩,⟨8,61,1,[(35,1)]⟩,⟨8,13,3,[(1,1),(4,1)]⟩,⟨8,181,1,[(5,1)]⟩,⟨8,11,3,[(8,1)]⟩,⟨8,37,2,[(4,1)]⟩],[],[⟨10,5,4,[(1,1),(3,1)]⟩,⟨10,31,2,[(21,1)]⟩,⟨10,13,3,[(2,1)]⟩,⟨10,17,2,[(14,1)]⟩,⟨10,11,3,[(1,1),(6,1),(8,1)]⟩,⟨10,7,4,[(3,1)]⟩,⟨10,41,2,[(26,1)]⟩],[],
  [],[],[⟨14,5,4,[(1,1),(3,1)]⟩,⟨14,19,3,[(4,1)]⟩,⟨14,7,4,[(0,1),(3,1),(4,1)]⟩,⟨14,11,3,[(1,1),(7,1),(8,1)]⟩,⟨14,13,3,[(1,1)]⟩,⟨14,31,2,[(1,1)]⟩],[],[⟨16,5,4,[(1,1),(2,1)]⟩,⟨16,17,2,[(8,1),(14,1)]⟩,⟨16,61,1,[(35,1)]⟩,⟨16,7,4,[(3,1)]⟩,⟨16,31,2,[(2,1)]⟩,⟨16,73,0,[(23,1),(48,1)]⟩,⟨16,353,0,[(195,1)]⟩,⟨16,37,2,[(35,1)]⟩,⟨16,13,3,[(10,1)]⟩],[],[],[],[⟨20,5,4,[(1,1),(2,1)]⟩,⟨20,7,4,[(0,1),(3,1),(4,1)]⟩,⟨20,11,3,[(6,1),(8,1)]⟩,⟨20,13,3,[(4,1)]⟩,⟨20,17,2,[(4,1)]⟩,⟨20,37,2,[(4,1)]⟩],[],[⟨22,5,4,[(1,1),(3,1)]⟩,⟨22,17,2,[(1,1),(6,1),(7,2),(8,1)]⟩,⟨22,13,3,[(2,1)]⟩,⟨22,11,3,[(7,1)]⟩,⟨22,41,2,[(37,1)]⟩,⟨22,31,2,[(1,1),(7,1)]⟩,⟨22,7,4,[(3,1)]⟩],[],
  [],[],[⟨26,5,4,[(1,1),(3,1)]⟩,⟨26,19,3,[(4,1)]⟩,⟨26,7,4,[(0,1),(3,1),(4,1)]⟩,⟨26,13,3,[(1,1),(3,1),(4,1)]⟩,⟨26,31,2,[(1,1)]⟩,⟨26,17,2,[(8,1)]⟩],[],[⟨28,5,4,[(1,1),(2,1)]⟩,⟨28,17,2,[(4,1),(8,1),(14,1)]⟩,⟨28,61,1,[(35,1),(46,1)]⟩,⟨28,7,4,[(3,1)]⟩,⟨28,31,2,[(2,1),(26,1)]⟩,⟨28,11,3,[(8,1)]⟩,⟨28,73,0,[(48,1)]⟩],[],[],[],[⟨32,5,4,[(1,1),(2,1)]⟩,⟨32,7,4,[(0,1),(3,1),(4,1)]⟩,⟨32,31,2,[(27,1)]⟩,⟨32,11,3,[(7,1)]⟩,⟨32,13,3,[(1,1),(10,1)]⟩,⟨32,73,0,[(37,3)]⟩,⟨32,17,2,[(14,1)]⟩,⟨32,37,2,[(4,1)]⟩],[],[⟨34,5,4,[(1,1),(3,1)]⟩,⟨34,41,2,[(1,1),(25,1)]⟩,⟨34,11,3,[(1,1),(5,1),(7,1),(8,1)]⟩,⟨34,7,4,[(3,1)]⟩,⟨34,73,0,[(48,1)]⟩,⟨34,17,2,[(6,1)]⟩],[],
  [],[],[⟨38,5,4,[(1,1),(3,1)]⟩,⟨38,19,3,[(4,1)]⟩,⟨38,7,4,[(0,1),(3,1),(4,1)]⟩,⟨38,13,3,[(1,1),(3,1),(4,1)]⟩,⟨38,17,2,[(15,2)]⟩,⟨38,11,3,[(8,1)]⟩],[],[⟨40,5,4,[(1,1),(2,1)]⟩,⟨40,11,3,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨40,17,2,[(14,1)]⟩,⟨40,7,4,[(3,1)]⟩,⟨40,31,2,[(21,1)]⟩,⟨40,73,0,[(48,1)]⟩],[],[],[],[⟨44,5,4,[(1,1),(2,1)]⟩,⟨44,7,4,[(0,1),(3,1),(4,1)]⟩,⟨44,31,2,[(1,1),(27,1)]⟩,⟨44,11,3,[(7,1),(8,1)]⟩,⟨44,13,3,[(1,1)]⟩,⟨44,17,2,[(4,1)]⟩],[],[⟨46,5,4,[(1,1),(3,1)]⟩,⟨46,17,2,[(1,1),(6,1),(7,2),(8,1),(14,1),(15,2)]⟩,⟨46,11,3,[(5,1)]⟩,⟨46,31,2,[(2,1)]⟩,⟨46,7,4,[(3,1)]⟩],[],
  [],[],[⟨50,5,4,[(1,1),(3,1)]⟩,⟨50,19,3,[(4,1)]⟩,⟨50,7,4,[(0,1),(3,1),(4,1)]⟩,⟨50,13,3,[(4,1)]⟩,⟨50,11,3,[(1,1),(6,1),(8,1)]⟩,⟨50,37,2,[(4,1)]⟩],[],[⟨52,5,4,[(1,1),(2,1)]⟩,⟨52,17,2,[(4,1),(8,1),(14,1)]⟩,⟨52,41,2,[(31,1)]⟩,⟨52,11,3,[(7,1)]⟩,⟨52,7,4,[(3,1)]⟩,⟨52,211,0,[(107,1)]⟩,⟨52,31,2,[(1,1),(7,1)]⟩,⟨52,37,2,[(35,1)]⟩,⟨52,13,3,[(10,1)]⟩],[],[],[],[⟨56,5,4,[(1,1),(2,1)]⟩,⟨56,7,4,[(0,1),(3,1),(4,1)]⟩,⟨56,61,1,[(35,1)]⟩,⟨56,13,3,[(1,1),(4,1),(10,1)]⟩,⟨56,73,0,[(37,3)]⟩,⟨56,17,2,[(14,1)]⟩,⟨56,31,2,[(1,1)]⟩],[],[⟨58,5,4,[(1,1),(3,1)]⟩,⟨58,61,1,[(29,1)]⟩,⟨58,13,3,[(2,1)]⟩,⟨58,17,2,[(6,1),(14,1)]⟩,⟨58,31,2,[(2,1),(4,1)]⟩,⟨58,101,0,[(29,1)]⟩,⟨58,7,4,[(3,1)]⟩,⟨58,73,0,[(48,1)]⟩,⟨58,11,3,[(8,1)]⟩],[],
  [],[],[⟨62,5,4,[(1,1),(3,1)]⟩,⟨62,19,3,[(4,1)]⟩,⟨62,7,4,[(0,1),(3,1),(4,1)]⟩,⟨62,11,3,[(7,1)]⟩,⟨62,13,3,[(1,1),(3,1)]⟩,⟨62,17,2,[(8,1),(15,2)]⟩],[],[⟨64,5,4,[(1,1),(2,1)]⟩,⟨64,11,3,[(1,1),(3,1),(7,1),(8,1)]⟩,⟨64,61,1,[(35,1)]⟩,⟨64,7,4,[(3,1)]⟩,⟨64,73,0,[(23,1)]⟩,⟨64,181,1,[(5,1)]⟩,⟨64,41,2,[(26,1)]⟩],[],[],[],[⟨68,5,4,[(1,1),(2,1)]⟩,⟨68,7,4,[(0,1),(3,1),(4,1)]⟩,⟨68,61,1,[(35,1)]⟩,⟨68,13,3,[(1,1),(4,1)]⟩,⟨68,17,2,[(4,1)]⟩,⟨68,11,3,[(8,1)]⟩,⟨68,37,2,[(4,1)]⟩],[],[⟨70,5,4,[(1,1),(3,1)]⟩,⟨70,31,2,[(21,1)]⟩,⟨70,13,3,[(2,1)]⟩,⟨70,17,2,[(14,1),(15,2)]⟩,⟨70,11,3,[(1,1),(6,1),(8,1)]⟩,⟨70,7,4,[(3,1)]⟩],[],
  [],[],[⟨74,5,4,[(1,1),(3,1)]⟩,⟨74,19,3,[(4,1)]⟩,⟨74,7,4,[(0,1),(3,1),(4,1)]⟩,⟨74,11,3,[(1,1),(7,1),(8,1)]⟩,⟨74,13,3,[(1,1)]⟩,⟨74,31,2,[(1,1)]⟩],[],[⟨76,5,4,[(1,1),(2,1)]⟩,⟨76,17,2,[(4,1),(8,1),(14,1)]⟩,⟨76,61,1,[(35,1)]⟩,⟨76,7,4,[(3,1)]⟩,⟨76,31,2,[(2,1)]⟩,⟨76,73,0,[(23,1)]⟩,⟨76,37,2,[(35,1)]⟩,⟨76,41,2,[(26,1)]⟩,⟨76,13,3,[(10,1)]⟩],[],[],[],[⟨80,5,4,[(1,1),(2,1)]⟩,⟨80,7,4,[(0,1),(3,1),(4,1)]⟩,⟨80,11,3,[(6,1),(8,1)]⟩,⟨80,13,3,[(4,1)]⟩,⟨80,31,2,[(21,1)]⟩,⟨80,37,2,[(4,1)]⟩],[],[⟨82,5,4,[(1,1),(3,1)]⟩,⟨82,61,1,[(29,1)]⟩,⟨82,13,3,[(2,1)]⟩,⟨82,11,3,[(7,1)]⟩,⟨82,41,2,[(37,1)]⟩,⟨82,31,2,[(1,1),(7,1)]⟩,⟨82,7,4,[(3,1)]⟩,⟨82,521,1,[(41,1)]⟩,⟨82,17,2,[(6,1),(8,1)]⟩],[],
  [],[],[⟨86,5,4,[(1,1),(3,1)]⟩,⟨86,19,3,[(4,1)]⟩,⟨86,7,4,[(0,1),(3,1),(4,1)]⟩,⟨86,13,3,[(1,1),(3,1),(4,1)]⟩,⟨86,31,2,[(1,1)]⟩,⟨86,17,2,[(8,1)]⟩],[],[⟨88,5,4,[(1,1),(2,1)]⟩,⟨88,17,2,[(8,1),(14,1)]⟩,⟨88,61,1,[(35,1),(46,1)]⟩,⟨88,7,4,[(3,1)]⟩,⟨88,31,2,[(2,1),(26,1)]⟩,⟨88,353,0,[(195,1)]⟩,⟨88,11,3,[(8,1)]⟩,⟨88,73,0,[(48,1)]⟩],[],[],[],[⟨92,5,4,[(1,1),(2,1)]⟩,⟨92,7,4,[(0,1),(3,1),(4,1)]⟩,⟨92,31,2,[(27,1)]⟩,⟨92,11,3,[(7,1)]⟩,⟨92,13,3,[(1,1),(10,1)]⟩,⟨92,17,2,[(4,1),(14,1)]⟩,⟨92,37,2,[(4,1)]⟩],[],[⟨94,5,4,[(1,1),(3,1)]⟩,⟨94,17,2,[(6,1),(7,2),(15,2)]⟩,⟨94,11,3,[(1,1),(5,1),(7,1),(8,1)]⟩,⟨94,7,4,[(3,1)]⟩],[],
  [],[],[⟨98,5,4,[(1,1),(3,1)]⟩,⟨98,19,3,[(4,1)]⟩,⟨98,7,4,[(0,1),(3,1),(4,1)]⟩,⟨98,13,3,[(1,1),(3,1),(4,1)]⟩,⟨98,37,2,[(4,1)]⟩,⟨98,11,3,[(8,1)]⟩],[],[⟨100,5,4,[(1,1),(2,1)]⟩,⟨100,11,3,[(1,1),(3,1),(6,1),(8,1)]⟩,⟨100,17,2,[(4,1),(14,1)]⟩,⟨100,7,4,[(3,1)]⟩,⟨100,73,0,[(48,1)]⟩],[],[],[],[⟨104,5,4,[(1,1),(2,1)]⟩,⟨104,7,4,[(0,1),(3,1),(4,1)]⟩,⟨104,31,2,[(1,1),(27,1)]⟩,⟨104,11,3,[(7,1),(8,1)]⟩,⟨104,13,3,[(1,1)]⟩,⟨104,181,1,[(5,1)]⟩],[],[⟨106,5,4,[(1,1),(3,1)]⟩,⟨106,61,1,[(29,1)]⟩,⟨106,11,3,[(5,1)]⟩,⟨106,17,2,[(6,1),(8,1),(14,1)]⟩,⟨106,31,2,[(2,1)]⟩,⟨106,7,4,[(3,1)]⟩,⟨106,41,2,[(26,1),(29,1)]⟩],[],
  [],[],[⟨110,5,4,[(1,1),(3,1)]⟩,⟨110,19,3,[(4,1)]⟩,⟨110,7,4,[(0,1),(3,1),(4,1)]⟩,⟨110,13,3,[(4,1)]⟩,⟨110,11,3,[(1,1),(6,1),(8,1)]⟩,⟨110,17,2,[(15,2)]⟩],[],[⟨112,5,4,[(1,1),(2,1)]⟩,⟨112,17,2,[(8,1),(14,1)]⟩,⟨112,41,2,[(31,1)]⟩,⟨112,11,3,[(7,1)]⟩,⟨112,7,4,[(3,1)]⟩,⟨112,211,0,[(107,1)]⟩,⟨112,31,2,[(1,1),(7,1)]⟩,⟨112,353,0,[(195,1)]⟩,⟨112,37,2,[(35,1)]⟩,⟨112,13,3,[(10,1)]⟩],[],[],[],[⟨116,5,4,[(1,1),(2,1)]⟩,⟨116,7,4,[(0,1),(3,1),(4,1)]⟩,⟨116,61,1,[(35,1)]⟩,⟨116,13,3,[(1,1),(4,1),(10,1)]⟩,⟨116,17,2,[(4,1),(14,1)]⟩,⟨116,31,2,[(1,1)]⟩],[],[⟨118,5,4,[(1,1),(3,1)]⟩,⟨118,17,2,[(1,1),(6,1),(7,2),(14,1),(15,2)]⟩,⟨118,13,3,[(2,1)]⟩,⟨118,31,2,[(2,1)]⟩,⟨118,7,4,[(3,1)]⟩,⟨118,11,3,[(8,1)]⟩],[]]

def factorsNext64After512 : Array Nat := #[
  7,13,47,5,0,0,0,7,5,11,0,0,
  0,5,7,19,0,0,5,113,11,7,0,5,
  0,37,17,13,5,0,0,11,103,5,19,7,
  0,43,5,0,13,0,7,5,29,59,0,0,
  5,7,0,0,71,5,31,0,7,0,5,0,
  17,23,37,5]

def tailNext64After512 : List CoverCert := [
  ⟨3,#[⟨37,3⟩,⟨1873,6⟩,⟨19,3⟩]⟩]

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
#time theorem readyNext64After512 : groupsOK 120 rowsNext64After512=true := by decide +kernel
#time theorem checkedNext64After512 :
    checkCover 512 (sparseCandidates 512 6 factorsNext64After512 rowsNext64After512) tailNext64After512=true := by
  decide +kernel
theorem next64_after512 (p m j : Nat) (hj : j<64) (hp : NoFactors (25+24*(512+j)))
    (hm : m%6=2∨m%6=4) : p^3+(25+24*(512+j))≠(25+24*(512+j))^m+p := by
  exact sparseBlock_excludes p m 512 6 j factorsNext64After512 rowsNext64After512 tailNext64After512 hj hm hp
    readyNext64After512 checkedNext64After512

#print axioms readyNext64After512
#print axioms checkedNext64After512
#print axioms next64_after512
end CubicInitSparsePhaseBlock

namespace CubicPhaseCoset
open CubicPhaseTile CubicInitPhaseRows CubicInitSharedPhase

/-- One checked progression can reject several of the original 40 e's.
    The checker does not have to trust an externally computed order. -/
structure Claim where
  lane : Nat
  d : Nat
  e0 : Nat
  lifts : Nat

def valid (D ell : Nat) (c : Claim) : Bool :=
  decide (0<c.d ∧ c.d∣D ∧ c.e0<c.d) &&
    witnessOK c.d (25+24*c.lane) c.e0 1 0 ⟨ell,c.lifts⟩

def phaseMatch (e : Nat) (c : Claim) : Bool := e%c.d==c.e0

theorem matches_m (D ell m e : Nat) (c : Claim)
    (ok : valid D ell c=true) (he : m%D=e) (hs : phaseMatch e c=true) :
    m%c.d=c.e0 := by
  have hd := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 :
    0<c.d ∧ c.d∣D ∧ c.e0<c.d).2.1
  rw [←Nat.mod_mod_of_dvd m hd,he]
  exact beq_iff_eq.mp hs

theorem claim_sound (D ell p m e J j : Nat) (c : Claim)
    (ok : valid D ell c=true) (he : m%D=e) (hs : phaseMatch e c=true)
    (hv : (J+j)%ell=c.lane) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  have hm := matches_m D ell m e c ok he hs
  have qeq : (25+24*(J+j))%ell=(25+24*c.lane)%ell := by
    rw [grid_mod_period,hv]
  have ho := (witness_q_congr c.d (25+24*(J+j)) (25+24*c.lane)
    c.e0 1 0 ⟨ell,c.lifts⟩ qeq).trans ((Bool.and_eq_true_iff.mp ok).2)
  exact witness_sound p (25+24*(J+j)) m c.d c.e0 1 0 ⟨ell,c.lifts⟩
    hm (by decide) (Nat.mod_one _) ho

structure Row where
  ell : Nat
  fuel : Nat
  claims : List Claim

def rowGood (D : Nat) (r : Row) := r.claims.all (valid D r.ell)

def project (e : Nat) (r : Row) : Nat :=
  bitsOf id ((r.claims.filter (phaseMatch e)).map Claim.lane)

def rowMask (J w e : Nat) (r : Row) :=
  shifted r.ell (project e r) r.fuel J w

theorem project_bit (r : Row) (e j : Nat) :
    (project e r).testBit j=true ↔
      ∃ c∈r.claims, phaseMatch e c=true ∧ c.lane=j := by
  unfold project
  rw [bits_spec]
  constructor
  · rintro ⟨k,hk,kk⟩
    obtain ⟨c,hc,cc⟩ := List.mem_map.mp hk
    exact ⟨c,(List.mem_filter.mp hc).1,(List.mem_filter.mp hc).2,cc.trans kk⟩
  · rintro ⟨c,hc,hm,he⟩
    refine ⟨c.lane,?_,he⟩
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,hm⟩,rfl⟩

theorem row_sound (D p m J w e j : Nat) (r : Row)
    (ok : rowGood D r=true) (he : m%D=e) (hh : (rowMask J w e r).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  have ht := hh
  unfold rowMask at ht
  rw [shifted_spec] at ht
  have se := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
  obtain ⟨c,mc,hc,ce⟩ := (project_bit r e ((J+j)%r.ell)).mp se
  exact claim_sound D r.ell p m e J j c ((List.all_eq_true.mp ok) c mc) he hc ce.symm

def allMask (J w e : Nat) (rs : List Row) : Nat :=
  rs.foldr (fun r M=>rowMask J w e r ||| M) 0
def good (D : Nat) (rs : List Row) := rs.all (rowGood D)

theorem table_sound (D p m J w e j : Nat) (rs : List Row)
    (ok : good D rs=true) (he : m%D=e) (hh : (allMask J w e rs).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  induction rs with
  | nil => simp [allMask] at hh
  | cons r rs ih =>
    change (rowMask J w e r ||| allMask J w e rs).testBit j=true at hh
    obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp ok
    rw [Nat.testBit_or, Bool.or_eq_true_iff] at hh
    rcases hh with a|b
    · exact row_sound D p m J w e j r hA he a
    · exact ih hB b

def sample : Row := ⟨19,4,[⟨12,3,2,3⟩]⟩
theorem sample_good : rowGood 120 sample=true := by decide +kernel
theorem two_phase_projections :
    (project 2 sample).testBit 12=true ∧ (project 62 sample).testBit 12=true ∧
    (project 4 sample).testBit 12=false := by decide +kernel
theorem sample_all_twenties (m p : Nat) (he : m%3=2) :
    p^3+313≠313^m+p :=
  claim_sound 3 19 p m 2 0 12 ⟨12,3,2,3⟩ (by decide +kernel)
    he (by decide) (by decide)
theorem wrong_divisor_rejected :
    valid 120 19 ⟨12,7,2,3⟩=false := by decide +kernel
theorem wrong_order_rejected :
    valid 120 19 ⟨12,3,2,2⟩=false := by decide +kernel

#print axioms matches_m
#print axioms claim_sound
#print axioms project_bit
#print axioms row_sound
#print axioms table_sound
#print axioms sample_good
#print axioms two_phase_projections
#print axioms sample_all_twenties
#print axioms wrong_divisor_rejected
#print axioms wrong_order_rejected
end CubicPhaseCoset

namespace CubicPhaseRefined
open CubicPhaseTile

/-- The actual fine phases must project to the chosen coarse phase. -/
def refinements (D g e : Nat) : List Nat :=
  (List.range (D*g)).filter (fun r => decide (r%D=e))

def andFold (w : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun a b => a &&& b) (widthMask w)

theorem andFold_contains (w j : Nat) (xs : List Nat) (a : Nat)
    (ha : a∈xs) (h : (andFold w xs).testBit j=true) : a.testBit j=true := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    change (b &&& andFold w xs).testBit j=true at h
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact h.1
    · exact ih ha' h.2

def refinedBad (J w D g e : Nat) (rs : List CubicPhaseCoset.Row) : Nat :=
  andFold w ((refinements D g e).map (fun r => CubicPhaseCoset.allMask J w r rs))

theorem refined_bad_sound (D g p m J w e j : Nat) (rs : List CubicPhaseCoset.Row)
    (hD : 0<D) (hg : 0<g) (he : m%D=e)
    (ok : CubicPhaseCoset.good (D*g) rs=true)
    (hit : (refinedBad J w D g e rs).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  have hd : D∣D*g := ⟨g,rfl⟩
  have proj : (m%(D*g))%D=e := (Nat.mod_mod_of_dvd m hd).trans he
  have mem : m%(D*g)∈refinements D g e := by
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hD hg)),decide_eq_true proj⟩
  have h := andFold_contains w j
    ((refinements D g e).map (fun r => CubicPhaseCoset.allMask J w r rs))
    (CubicPhaseCoset.allMask J w (m%(D*g)) rs)
    (List.mem_map.mpr ⟨m%(D*g),mem,rfl⟩) hit
  exact CubicPhaseCoset.table_sound (D*g) p m J w (m%(D*g)) j rs ok rfl h

open CubicInitPhaseRows CubicInitPhaseBlock CubicInitSparsePhaseBlock

def checkSparseRefined (J k g : Nat) (factors : Array Nat)
    (rows : Array (List PhaseRow)) (rs : List CubicPhaseCoset.Row) : Bool :=
  (sparseCandidates J k factors rows).all (fun x =>
    (refinedBad J (2^k) 120 g x.1 rs).testBit x.2)

theorem sparse_refined_excludes (p m J k j g : Nat) (factors : Array Nat)
    (rows : Array (List PhaseRow)) (rs : List CubicPhaseCoset.Row)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (hg : 0<g) (baseOK : groupsOK 120 rows=true)
    (fineOK : CubicPhaseCoset.good (120*g) rs=true)
    (finished : checkSparseRefined J k g factors rows rs=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have live := sparse_candidate_mem p m J k j factors rows hj hm hp baseOK H
  have hit := (List.all_eq_true.mp finished) (m%120,j) live
  exact (refined_bad_sound 120 g p m J (2^k) (m%120) j rs
    (by decide) hg rfl fineOK hit) H

def residualPhase0 : CubicPhaseCoset.Row := ⟨37,2,[⟨16,360,106,1⟩]⟩
def residualPhase1 : CubicPhaseCoset.Row := ⟨1873,0,[⟨534,360,226,2⟩]⟩
def residualPhase2 : CubicPhaseCoset.Row := ⟨19,3,[⟨2,360,346,1⟩]⟩

def residualRows : List CubicPhaseCoset.Row :=
  [residualPhase0,residualPhase1,residualPhase2]

theorem residual_rows_valid : CubicPhaseCoset.good 360 residualRows=true := by decide +kernel

theorem exact_refined_residues : refinements 120 3 106=[106,226,346] := by decide +kernel

theorem three_refined_lifts :
    (CubicPhaseCoset.allMask 512 64 106 residualRows).testBit 22=true ∧
    (CubicPhaseCoset.allMask 512 64 226 residualRows).testBit 22=true ∧
    (CubicPhaseCoset.allMask 512 64 346 residualRows).testBit 22=true := by
  decide +kernel

theorem middle_branch_needed :
    (refinedBad 512 64 120 3 106 [residualPhase0,residualPhase2]).testBit 22=false := by
  decide +kernel

theorem width64_refined_check :
    checkSparseRefined 512 6 3 factorsNext64After512 rowsNext64After512 residualRows=true := by
  decide +kernel

theorem next64_refined (p m j : Nat) (hj : j<64) (hp : NoFactors (25+24*(512+j)))
    (hm : m%6=2∨m%6=4) :
    p^3+(25+24*(512+j))≠(25+24*(512+j))^m+p := by
  exact sparse_refined_excludes p m 512 6 j 3 factorsNext64After512 rowsNext64After512 residualRows
    hj hm hp (by decide) readyNext64After512 residual_rows_valid width64_refined_check

#print axioms andFold_contains
#print axioms refined_bad_sound
#print axioms sparse_refined_excludes
#print axioms residual_rows_valid
#print axioms exact_refined_residues
#print axioms three_refined_lifts
#print axioms middle_branch_needed
#print axioms width64_refined_check
#print axioms next64_refined
end CubicPhaseRefined

namespace CubicEvenPrimitiveOrder
private theorem least_nat_witness (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ d, P d ∧ ∀ e, P e → d ≤ e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases B : ∃ e, e < n ∧ P e
    · obtain ⟨e, he, Pe⟩ := B
      exact ih e he Pe
    · refine ⟨n, hn, ?_⟩
      intro e Pe
      exact Nat.le_of_not_gt (fun he => B ⟨e, he, Pe⟩)
theorem odd_proper_divisor_three_mul_le {d n : Nat} (_hd : 0 < d)
    (hn : n % 2 = 1) (hdiv : d ∣ n) (hlt : d < n) : 3 * d ≤ n := by
  obtain ⟨j, rfl⟩ := hdiv
  have hj : 3 ≤ j := by
    by_cases H : 3 ≤ j
    · exact H
    · have ej : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases ej with rfl | rfl | rfl
      · simp at hlt
      · simp at hlt
      · rw [Nat.mul_mod] at hn
        simp at hn
  have H := Nat.mul_le_mul_left d hj
  simpa [Nat.mul_comm] using H
theorem power_lt_of_exponent_third {p q m d : Nat} (hq : 1 < q) (hpq : q < p)
    (hm : 1 ≤ m) (heq : p^3 - p = q^m - q)
    (hd : 3*d ≤ m) : q^d < p := by
  have hp : 0 < p := by omega
  have hpp : p ≤ p^3 := by
    simpa using Nat.pow_le_pow_right hp (show 1≤3 by decide)
  have hqq : q ≤ q^m := by
    simpa using Nat.pow_le_pow_right (show 0 < q by omega) hm
  have pcub : q^m < p^3 := by omega
  have cb : (q^d)^3 ≤ q^m := by
    rw [← Nat.pow_mul, Nat.mul_comm d]
    exact Nat.pow_le_pow_right (show 0<q by omega) hd
  by_cases hr : q^d < p
  · exact hr
  · have hr' : p≤q^d := Nat.le_of_not_gt hr
    have X := Nat.pow_le_pow_left hr' 3
    omega
private theorem mod_dvd_pred {p a : Nat} (hp : 1<p) (ha : 0<a)
    (h : p ∣ a-1) : a % p = 1 := by
  obtain ⟨k,hk⟩ := h
  have ha' : a = p*k+1 := by omega
  rw [ha', Nat.add_mod]
  simp [Nat.mod_eq_of_lt hp]
theorem power_residue_reduces {p q n t : Nat} (hp : 1 < p)
    (h : q^n % p = 1) : q^t % p = q^(t%n) % p := by
  calc
    q^t % p = ((q^n)^(t/n)*q^(t%n)) % p := by
      have hd : n*(t/n)+t%n=t := Nat.div_add_mod t n
      rw [← Nat.pow_mul, ← Nat.pow_add, hd]
    _ = q^(t%n) % p := by
      rw [Nat.mul_mod, Nat.pow_mod (q^n)]
      simp only [h,Nat.one_pow,Nat.mod_eq_of_lt hp,Nat.one_mul,Nat.mod_mod]
private theorem p_dvd_quotient_pow_pred {p q m : Nat} (hm : 1≤m)
    (hcop : p.gcd q = 1) (heq : p^3-p=q^m-q) : p∣q^(m-1)-1 := by
  have D : p∣p^3-p := Nat.dvd_sub (Nat.dvd_mul_left p (p^2)) (Nat.dvd_refl p)
  have E : (q^(m-1)-1)*q=q^m-q := by
    rw [Nat.sub_mul,Nat.one_mul,← Nat.pow_succ]
    have H : (m-1).succ = m := by omega
    rw [H]
  rw [heq,← E] at D
  have H := Nat.dvd_gcd (Nat.dvd_mul_left p (q^(m-1)-1)) D
  simpa only [Nat.gcd_mul_left,hcop,Nat.mul_one] using H
/-- For even m, m-1 is the least positive exponent giving residue 1 modulo p.
    Primality is not used: coprimality suffices for this statement. -/
theorem exact_positive_period {p q m : Nat} (hq : 1 < q) (hpq : q < p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q = 1)
    (heq : p^3-p=q^m-q) :
    q^(m-1)%p=1 ∧ ∀ t : Nat, q^t%p=1 → (m-1)∣t := by
  let n := m-1
  have hnpos : 0<n := by dsimp [n]; omega
  have hnodd : n%2=1 := by dsimp [n]; omega
  have hp : 1<p := by omega
  have hn : q^n%p=1 :=
    mod_dvd_pred hp (Nat.pow_pos (show 0<q by omega)) (p_dvd_quotient_pow_pred (by omega) hcop heq)
  change q^n%p=1 ∧ _
  refine ⟨hn,?_⟩
  obtain ⟨d, ⟨hd,hD⟩,hmin⟩ :=
    least_nat_witness (fun e => 0<e ∧ q^e%p=1) n ⟨hnpos,hn⟩
  have dvd_any (t : Nat) (ht : q^t%p=1) : d ∣ t := by
    have HH := power_residue_reduces (n:=d) (t:=t) hp hD
    rw [ht] at HH
    apply Nat.dvd_of_mod_eq_zero
    by_cases hzero : t%d=0
    · exact hzero
    · have hmin' := hmin (t%d) ⟨by omega, HH.symm⟩
      have hlt := Nat.mod_lt t hd
      omega
  have hdn : d ∣ n := dvd_any n hn
  have d_le : d ≤ n := Nat.le_of_dvd hnpos hdn
  have deq : d=n := by
    by_cases H : d=n
    · exact H
    · have hsmall := odd_proper_divisor_three_mul_le hd hnodd hdn (by omega)
      have hlt := power_lt_of_exponent_third hq hpq (by omega) heq (show 3*d≤m by dsimp [n] at hsmall; omega)
      rw [Nat.mod_eq_of_lt hlt] at hD
      have H : 1 < q^d := by
        have hh := Nat.pow_le_pow_right (show 0<q by omega) (show 1≤d by omega)
        simp only [Nat.pow_one] at hh
        omega
      omega
  simpa only [deq] using dvd_any
/-- Fermat's residue condition, when available, yields the extra modulus of p-1. -/
theorem period_dvd_p_pred {p q m : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1) :
    (m-1)∣p-1 :=
  (exact_positive_period hq hpq hm he hcop heq).2 (p-1) hfermat

private theorem pred_dvd_cubic (p : Nat) : p-1 ∣ p^3-p := by
  have H : (p-1)*(p+1)=p^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    omega
  refine ⟨(p+1)*p,?_⟩
  rw [← Nat.mul_assoc,H,Nat.sub_mul,Nat.one_mul]
  rw [Nat.pow_succ]
/-- At any auxiliary modulus dividing m-1 and coprime to q, the cubic RHS
    must vanish: it is not sufficient for it merely to be in the cubic image. -/
theorem aux_residue_when_dvd_period {p q m r : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hr : 1<r) (hd : r∣m-1) (hc : r.gcd q=1) : q^(m-1)%r=1 := by
  have hP := period_dvd_p_pred hq hpq hm he hcop heq hfermat
  have fp : r ∣ p^3-p := Nat.dvd_trans (Nat.dvd_trans hd hP) (pred_dvd_cubic p)
  have E : (q^(m-1)-1)*q = q^m-q := by
    rw [Nat.sub_mul,Nat.one_mul,←Nat.pow_succ]
    have H:(m-1).succ=m := by omega
    rw [H]
  rw [heq,←E] at fp
  have g := Nat.dvd_gcd (Nat.dvd_mul_left r (q^(m-1)-1)) fp
  apply mod_dvd_pred hr (Nat.pow_pos (show 0<q by omega))
  simpa only [Nat.gcd_mul_left,hc,Nat.mul_one] using g
/-- Modulo 5, a nonzero residue whose odd power is 1 must itself be 1. -/
theorem odd_power_one_mod_five {q n : Nat} (hn : n%2=1)
    (h : q^n%5=1) : q%5=1 := by
  have hn4 : n%4=1 ∨ n%4=3 := by omega
  have p5 : 1<5 := by decide
  have hq5 : q%5<5 := Nat.mod_lt _ (by decide)
  have cases : q%5=0 ∨ q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4 := by omega
  have np : 0<n := by omega
  rcases cases with c | c | c | c | c
  · rw [Nat.pow_mod,c,Nat.zero_pow np] at h
    simp at h
  · exact c
  all_goals
    have H : q^4%5=1 := by rw [Nat.pow_mod,c]
    rw [power_residue_reduces (n:=4) (t:=n) p5 H,Nat.pow_mod,c] at h
    rcases hn4 with d|d <;> rw [d] at h <;> contradiction
/-- Concrete 5-mask, without enumerating p, q, or m. -/
theorem five_dvd_period_forces_base_one {p q m : Nat} (hq : 1<q) (hpq : q<p)
    (hm : 2≤m) (he : m%2=0) (hcop : p.gcd q=1)
    (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hd : 5∣m-1) (hc : (5:Nat).gcd q=1) : q%5=1 :=
  odd_power_one_mod_five (by omega)
    (aux_residue_when_dvd_period hq hpq hm he hcop heq hfermat (by decide) hd hc)

/-- The known odd m=7 solution does not have period m-1: the parity cannot be dropped. -/
theorem odd_solution_negative_fixture :
    (1:Nat)<3 ∧ 3<13 ∧ Nat.gcd 13 3 = 1 ∧
    (13:Nat)^3-13=3^7-3 ∧ (3:Nat)^3%13=1 ∧ ¬ (7-1:Nat) ∣ 3 := by decide
/-- The order-linked mask is strictly stronger than the bare cubic image at 5:
    q=73 and m=26 pass the latter, but violate the base-residue requirement. -/
theorem five_mask_strict_fixture :
    (73:Nat)%24=1 ∧ (26:Nat)%2=0 ∧ 5 ∣ (26-1:Nat) ∧ Nat.gcd 5 73=1 ∧
    ((2:Nat)^3-2)%5 = ((73:Nat)^26-73)%5 ∧ (73:Nat)%5≠1 := by decide
end CubicEvenPrimitiveOrder
#print axioms CubicEvenPrimitiveOrder.odd_proper_divisor_three_mul_le
#print axioms CubicEvenPrimitiveOrder.power_lt_of_exponent_third
#print axioms CubicEvenPrimitiveOrder.power_residue_reduces
#print axioms CubicEvenPrimitiveOrder.exact_positive_period
#print axioms CubicEvenPrimitiveOrder.period_dvd_p_pred
#print axioms CubicEvenPrimitiveOrder.aux_residue_when_dvd_period
#print axioms CubicEvenPrimitiveOrder.odd_power_one_mod_five
#print axioms CubicEvenPrimitiveOrder.five_dvd_period_forces_base_one
#print axioms CubicEvenPrimitiveOrder.odd_solution_negative_fixture
#print axioms CubicEvenPrimitiveOrder.five_mask_strict_fixture

namespace CubicEvenOrderMasks
open CubicEvenPrimitiveOrder

theorem power_one_at_gcd_of_periods {p q u v : Nat} (hp : 1<p)
    (hu : q^u%p=1) (hv : q^v%p=1) : q^(u.gcd v)%p=1 := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    by_cases hz : u=0
    · subst u
      simpa only [Nat.gcd_zero_left] using hv
    · rw [Nat.gcd_rec]
      have hr := power_residue_reduces (n:=u) (t:=v) hp hu
      have h' : q^(v%u)%p=1 := hr.symm.trans hv
      exact ih (v%u) (Nat.mod_lt v (Nat.pos_of_ne_zero hz)) h' hu

theorem gcd_only_needs_base_residue (r q : Nat) : r.gcd (q%r) = r.gcd q := by
  calc
    r.gcd (q%r) = (q%r).gcd r := Nat.gcd_comm _ _
    _ = r.gcd q := (Nat.gcd_rec r q).symm

/-- The opaque lookup can be a reusable table.  At run time this helper uses
    no modular power: it computes q mod r, activated divisibility, and the
    gcd index into the prevalidated row. -/
def orderAuxMask (r q m f : Nat) (lookup : Nat → Nat → Bool) : Bool :=
  let a := q%r
  let n := m-1
  if n%r=0 ∧ r.gcd a=1 then lookup a (n.gcd f) else true

theorem orderAux_lookup_pos_index {r q f : Nat} (hr : 1<r) (hf : 0<f) (n : Nat) :
    q%r<r ∧ n.gcd f≤f :=
  ⟨Nat.mod_lt _ (by omega), Nat.gcd_le_right n hf⟩

/-- With an odd exponent phase, only odd divisors of the common period can
    ever index the table. No even-exponent cells need to be certified. -/
theorem gcd_index_is_odd_divisor (n f : Nat) (hn : n%2=1) :
    n.gcd f ∣ f ∧ (n.gcd f)%2=1 := by
  refine ⟨Nat.gcd_dvd_right n f,?_⟩
  by_cases h : (n.gcd f)%2=1
  · exact h
  · have he : 2∣n.gcd f := Nat.dvd_of_mod_eq_zero (by omega)
    have hx := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans he (Nat.gcd_dvd_left n f))
    omega

/-- Two independent readiness facts are the base-row's known period and the
    correctness of its stored truth values.  No assumption that a test
    passes is made; a false read is an obstruction. -/
theorem orderAuxMask_sound {p q m r f : Nat} (lookup : Nat → Nat → Bool)
    (hq : 1<q) (hpq : q<p) (hm : 2≤m) (he : m%2=0)
    (hcop : p.gcd q=1) (heq : p^3-p=q^m-q) (hfermat : q^(p-1)%p=1)
    (hr : 1<r) (hf : 0<f)
    (periodReady : (q%r)^f%r=1)
    (rowReady : ∀ k, k∣f → k%2=1 → lookup (q%r) k = (((q%r)^k%r)==1)) :
    orderAuxMask r q m f lookup=true := by
  unfold orderAuxMask
  dsimp only
  by_cases H : (m-1)%r=0 ∧ r.gcd (q%r)=1
  · rw [if_pos H]
    have hd : r∣m-1 := Nat.dvd_of_mod_eq_zero H.1
    have hc : r.gcd q=1 := by simpa only [gcd_only_needs_base_residue] using H.2
    have HP := aux_residue_when_dvd_period hq hpq hm he hcop heq hfermat hr hd hc
    rw [Nat.pow_mod] at HP
    have J := power_one_at_gcd_of_periods hr HP periodReady
    have oddn : (m-1)%2=1 := by omega
    have I := gcd_index_is_odd_divisor (m-1) f oddn
    rw [rowReady _ I.1 I.2, beq_iff_eq]
    exact J
  · rw [if_neg H]

/-- Chosen one-row diagnostic, not a search: raw cubic image at 17 accepts the
    base/exponent (73,52) via residue 13, but the linked mask rejects it. -/
theorem seventeen_strict_fixture :
    ((73:Nat)%17)^16%17=1 ∧ (17:Nat)∣52-1 ∧
    ((13:Nat)^3-13)%17=((73:Nat)^52-73)%17 ∧
    orderAuxMask 17 73 52 16 (fun a k => (a^k%17)==1)=false := by decide

theorem lookup_requires_enabled_phase_fixture :
    orderAuxMask 17 73 50 16 (fun _ _ => false)=true ∧
    orderAuxMask 17 170 52 16 (fun _ _ => false)=true := by decide

end CubicEvenOrderMasks
#print axioms CubicEvenOrderMasks.power_one_at_gcd_of_periods
#print axioms CubicEvenOrderMasks.gcd_only_needs_base_residue
#print axioms CubicEvenOrderMasks.orderAux_lookup_pos_index
#print axioms CubicEvenOrderMasks.gcd_index_is_odd_divisor
#print axioms CubicEvenOrderMasks.orderAuxMask_sound
#print axioms CubicEvenOrderMasks.seventeen_strict_fixture
#print axioms CubicEvenOrderMasks.lookup_requires_enabled_phase_fixture


namespace CubicLinkedOrderPilot
open CubicInitSparsePhaseBlock CubicInitPhaseBlock CubicInitPhaseRows
open CubicEvenOrderMasks

/-- Replacing m by the positive representative of (m-1) mod L plus 1
    preserves the order mask when both auxiliary moduli divide L. -/
theorem orderMask_phase_transport {r q m f L : Nat} (row : Nat → Nat → Bool)
    (hr : r∣L) (hf : f∣L) :
    orderAuxMask r q m f row=orderAuxMask r q ((m-1)%L+1) f row := by
  have R : ((m-1)%L)%r=(m-1)%r := Nat.mod_mod_of_dvd _ hr
  have F : ((m-1)%L)%f=(m-1)%f := Nat.mod_mod_of_dvd _ hf
  have G : ((m-1)%L).gcd f=(m-1).gcd f := by
    calc
      ((m-1)%L).gcd f = f.gcd ((m-1)%L) := Nat.gcd_comm _ _
      _ = f.gcd (((m-1)%L)%f) := (gcd_only_needs_base_residue _ _).symm
      _ = f.gcd ((m-1)%f) := by rw [F]
      _ = f.gcd (m-1) := gcd_only_needs_base_residue _ _
      _ = (m-1).gcd f := Nat.gcd_comm _ _
  simp only [orderAuxMask,Nat.add_sub_cancel,R,G]

theorem old_and_order_mask_keeps {p m J k j r f L : Nat}
    (factors : Array Nat) (rows : Array (List PhaseRow)) (lookup : Nat → Nat → Bool)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (ok : groupsOK 120 rows=true) (eqn : p^3+qAt J j=(qAt J j)^m+p)
    (hq : 1<qAt J j) (hqp : qAt J j<p) (hcop : p.gcd (qAt J j)=1)
    (hfermat : (qAt J j)^(p-1)%p=1)
    (hr : 1<r) (hf : 0<f) (hrL : r∣L) (hfL : f∣L)
    (ready : ((qAt J j)%r)^f%r=1)
    (rowReady : ∀ a, a∣f → a%2=1 → lookup ((qAt J j)%r) a=((((qAt J j)%r)^a%r)==1)) :
    (m%120,j)∈sparseCandidates J k factors rows ∧
    orderAuxMask r (qAt J j) ((m-1)%L+1) f lookup=true := by
  have hm2 : 2≤m := by rcases hm with H|H <;> omega
  have he : m%2=0 := by rcases hm with H|H <;> omega
  have Hpp : p≤p^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤3 by decide)
  have Hqq : qAt J j≤(qAt J j)^m := by
    simpa using Nat.pow_le_pow_right (by omega : 0<qAt J j) (show 1≤m by omega)
  have subEq : p^3-p=(qAt J j)^m-qAt J j := by omega
  refine ⟨sparse_candidate_mem p m J k j factors rows hj hm hp ok eqn,?_⟩
  rw [← orderMask_phase_transport lookup hrL hfL]
  exact orderAuxMask_sound lookup hq hqp hm2 he hcop subEq hfermat hr hf ready rowReady

def old64 := sparseCandidates 512 6 factorsNext64After512 rowsNext64After512
def raw64 := exponentPhases.flatMap fun e => ((List.range 64).filter fun j =>
  (primeBits 512 64 factorsNext64After512).testBit j).map (fun j => (e,j))
def keep (r f : Nat) (x : Nat×Nat) : Bool :=
  orderAuxMask r (qAt 512 x.2) x.1 f (fun a n => (a^n%r)==1)
def lifted64 := old64.flatMap fun (e,j) => (List.range 91).map fun i => (e+120*i,j)

#time theorem oldCoarseExact : old64=[(106,22)] := by decide +kernel
theorem sample_periods_ready :
    ((12841:Nat)%7)^6%7=1 ∧ ((12841:Nat)%13)^12%13=1 := by decide

#time theorem exact_pre_tail_counts :
    (raw64.length, (raw64.filter (fun x => !keep 5 4 x)).length,
       old64.length, (old64.filter (fun x => !keep 5 4 x)).length)=(880,136,1,0) := by
  rw [oldCoarseExact]
  decide +kernel

#time theorem unchanged_old_coarse_lifts_new_counts :
    (lifted64.length,
     (lifted64.filter (fun x => !keep 7 6 x)).length,
     (lifted64.filter (fun x => !keep 13 12 x)).length,
     (lifted64.filter (fun x => !keep 7 6 x && !keep 13 12 x)).length,
     (lifted64.filter (fun x => keep 7 6 x && keep 13 12 x)).length)=(91,13,7,1,72) := by
  unfold lifted64
  rw [oldCoarseExact]
  decide +kernel
end CubicLinkedOrderPilot

#print axioms CubicLinkedOrderPilot.orderMask_phase_transport
#print axioms CubicLinkedOrderPilot.old_and_order_mask_keeps
#print axioms CubicLinkedOrderPilot.oldCoarseExact
#print axioms CubicLinkedOrderPilot.sample_periods_ready
#print axioms CubicLinkedOrderPilot.exact_pre_tail_counts
#print axioms CubicLinkedOrderPilot.unchanged_old_coarse_lifts_new_counts
