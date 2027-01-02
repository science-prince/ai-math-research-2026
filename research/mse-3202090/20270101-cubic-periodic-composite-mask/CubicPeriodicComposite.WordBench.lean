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


end CubicInitSparsePhaseBlock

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

def candidates (J k : Nat) (seeds : List FactorSeed) (rows : Array (List PhaseRow)) :
    List (Nat×Nat) :=
  let w := 2^k
  let primes := possiblePrimes J w seeds
  exponentPhases.flatMap fun e =>
    let surv := primes &&& (widthMask w ^^^ badMask J w e (rows.getD e []))
    (offsets k surv).map (fun j=>(e,j))

theorem candidate_mem (p m J k j : Nat) (seeds : List FactorSeed) (rows : Array (List PhaseRow))
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (ok : CubicInitSparsePhaseBlock.groupsOK 120 rows=true)
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    (m%120,j)∈candidates J k seeds rows := by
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
  have pf := possiblePrimes_keeps J (2^k) j seeds hj hp
  apply List.mem_flatMap.mpr
  refine ⟨m%120,me,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  apply (mem_offsets k _ j).mpr
  refine ⟨hj,?_⟩
  rw [Nat.testBit_and,Nat.testBit_xor,pf,badBit,widthMask,Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem block_excludes (p m J k j : Nat) (seeds : List FactorSeed)
    (rows : Array (List PhaseRow)) (ws : List CoverCert)
    (hj : j<2^k) (hm : m%6=2∨m%6=4) (hp : NoFactors (qAt J j))
    (ok : CubicInitSparsePhaseBlock.groupsOK 120 rows=true)
    (checked : checkCover J (candidates J k seeds rows) ws=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  intro H
  have h := candidate_mem p m J k j seeds rows hj hm hp ok H
  obtain ⟨a,proof⟩ := checkCover_mem J (m%120) j _ ws h checked
  exact (cover_sound p _ m 120 _ a.g a.ws rfl proof) H

theorem equals_base_guard : factorMask 0 64 ⟨25,0⟩=0 := by decide +kernel
theorem bad_seed_guard : factorMask 0 64 ⟨5,1⟩=0 := by decide +kernel

#print axioms factorMask_sound
#print axioms compositeMask_sound
#print axioms possiblePrimes_keeps
#print axioms candidate_mem
#print axioms block_excludes
#print axioms equals_base_guard
#print axioms bad_seed_guard
end CubicPeriodicComposite

namespace CubicPeriodicComposite
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000
def seedSmallChunk0 : List FactorSeed := [⟨5,0⟩,⟨7,1⟩,⟨11,4⟩,⟨13,6⟩,⟨17,11⟩,⟨19,14⟩,⟨23,21⟩,⟨29,5⟩,⟨31,8⟩,⟨37,19⟩,⟨41,28⟩,⟨43,33⟩,⟨47,44⟩,⟨53,10⟩,⟨59,26⟩,⟨61,32⟩,⟨67,52⟩,⟨71,67⟩,⟨73,2⟩,⟨79,22⟩,⟨83,37⟩,⟨89,62⟩,⟨97,3⟩,⟨101,20⟩,⟨103,29⟩,⟨107,48⟩,⟨109,58⟩,⟨113,79⟩,⟨127,36⟩,⟨131,59⟩,⟨137,96⟩,⟨139,109⟩,⟨149,30⟩,⟨151,43⟩,⟨157,84⟩,⟨163,128⟩,⟨167,159⟩,⟨173,35⟩,⟨179,81⟩,⟨181,97⟩,⟨191,182⟩,⟨193,7⟩,⟨197,40⟩,⟨199,57⟩,⟨211,166⟩]
def seedsSmall : List FactorSeed := seedSmallChunk0
def wordSmall : Nat := 0xffcf3dacbf7efbf3d7e7e97e3cfdef3fcebade37cef7d38dff1ae757f7fffc7b76fffdd9ef3dcf3dabf7bbfe656adf7decfd9ecf3bf7f16acfdfd7bf9f67d997af2d7bfcff7bedc73eff3dbe76d9aee7ac7fb6dfeb7b76fedeefcde7bbbcef9cfa53bf7b5cdf5ff565cbe27fbf73eaeff7dfa52cdbb9ffbf1befffb779f9cf92
#time theorem periodic_word_small : compositeMask 896 1024 seedsSmall=wordSmall := by decide +kernel
#print axioms periodic_word_small
def seedHighChunk0 : List FactorSeed := [⟨5,0⟩,⟨7,1⟩,⟨11,4⟩,⟨13,6⟩,⟨17,11⟩,⟨19,14⟩,⟨23,21⟩,⟨29,5⟩,⟨31,8⟩,⟨37,19⟩,⟨41,28⟩,⟨43,33⟩,⟨47,44⟩,⟨53,10⟩,⟨59,26⟩,⟨61,32⟩,⟨67,52⟩,⟨71,67⟩,⟨73,2⟩,⟨79,22⟩,⟨83,37⟩,⟨89,62⟩,⟨97,3⟩,⟨101,20⟩,⟨103,29⟩,⟨107,48⟩,⟨109,58⟩,⟨113,79⟩,⟨127,36⟩,⟨131,59⟩,⟨137,96⟩,⟨139,109⟩,⟨149,30⟩,⟨151,43⟩,⟨157,84⟩,⟨163,128⟩,⟨167,159⟩,⟨173,35⟩,⟨179,81⟩,⟨181,97⟩,⟨191,182⟩,⟨193,7⟩,⟨197,40⟩,⟨199,57⟩,⟨211,166⟩,⟨223,64⟩,⟨227,103⟩,⟨229,123⟩,⟨233,164⟩,⟨239,228⟩,⟨241,9⟩,⟨251,114⟩,⟨257,181⟩,⟨263,251⟩,⟨269,55⟩,⟨271,78⟩,⟨277,149⟩,⟨281,198⟩,⟨283,223⟩,⟨293,60⟩,⟨307,242⟩,⟨311,297⟩,⟨313,12⟩,⟨317,65⟩,⟨331,261⟩,⟨337,13⟩,⟨347,158⟩,⟨349,188⟩,⟨353,249⟩,⟨359,343⟩,⟨367,106⟩,⟨373,201⟩]
def seedHighChunk1 : List FactorSeed := [⟨379,299⟩,⟨383,366⟩,⟨389,80⟩,⟨397,214⟩,⟨401,283⟩,⟨409,16⟩,⟨419,191⟩,⟨421,227⟩,⟨431,412⟩,⟨433,17⟩,⟨439,127⟩,⟨443,202⟩,⟨449,317⟩,⟨457,18⟩,⟨461,95⟩,⟨463,134⟩,⟨467,213⟩,⟨479,458⟩,⟨487,141⟩,⟨491,224⟩,⟨499,394⟩,⟨503,481⟩,⟨509,105⟩,⟨521,368⟩,⟨523,413⟩,⟨541,292⟩,⟨547,432⟩,⟨557,115⟩,⟨563,257⟩,⟨569,402⟩,⟨571,451⟩,⟨577,23⟩,⟨587,268⟩,⟨593,419⟩,⟨599,573⟩,⟨601,24⟩,⟨607,176⟩,⟨613,331⟩,⟨617,436⟩,⟨619,489⟩,⟨631,183⟩,⟨641,453⟩,⟨643,508⟩,⟨647,619⟩,⟨653,135⟩,⟨659,301⟩,⟨661,357⟩,⟨673,27⟩,⟨677,140⟩,⟨683,312⟩,⟨691,546⟩,⟨701,145⟩,⟨709,383⟩,⟨719,688⟩,⟨727,211⟩,⟨733,396⟩,⟨739,584⟩,⟨743,711⟩,⟨751,218⟩,⟨757,409⟩,⟨761,538⟩,⟨769,31⟩,⟨773,160⟩,⟨787,622⟩,⟨797,165⟩,⟨809,572⟩,⟨811,641⟩,⟨821,170⟩,⟨823,239⟩,⟨827,378⟩,⟨829,448⟩,⟨839,803⟩]
def seedHighChunk2 : List FactorSeed := [⟨853,461⟩,⟨857,606⟩,⟨859,679⟩,⟨863,826⟩,⟨877,474⟩,⟨881,623⟩,⟨883,698⟩,⟨887,849⟩,⟨907,717⟩,⟨911,872⟩,⟨919,267⟩,⟨929,657⟩,⟨937,38⟩,⟨941,195⟩,⟨947,433⟩,⟨953,674⟩,⟨967,281⟩,⟨971,444⟩,⟨977,691⟩,⟨983,941⟩,⟨991,288⟩,⟨997,539⟩,⟨1009,41⟩,⟨1013,210⟩,⟨1019,466⟩,⟨1021,552⟩,⟨1031,987⟩,⟨1033,42⟩,⟨1039,302⟩,⟨1049,742⟩,⟨1051,831⟩,⟨1061,220⟩,⟨1063,309⟩,⟨1069,578⟩,⟨1087,316⟩,⟨1091,499⟩,⟨1093,591⟩,⟨1097,776⟩,⟨1103,1056⟩,⟨1109,230⟩,⟨1117,604⟩,⟨1123,888⟩,⟨1129,46⟩,⟨1151,1102⟩,⟨1153,47⟩,⟨1163,532⟩,⟨1171,926⟩,⟨1181,245⟩,⟨1187,543⟩,⟨1193,844⟩,⟨1201,49⟩,⟨1213,656⟩,⟨1217,861⟩,⟨1223,1171⟩,⟨1229,255⟩,⟨1231,358⟩,⟨1237,669⟩,⟨1249,51⟩,⟨1259,576⟩,⟨1277,265⟩,⟨1279,372⟩,⟨1283,587⟩,⟨1289,912⟩,⟨1291,1021⟩,⟨1297,53⟩,⟨1301,270⟩,⟨1303,379⟩,⟨1307,598⟩,⟨1319,1263⟩,⟨1321,54⟩,⟨1327,386⟩,⟨1361,963⟩]
def seedHighChunk3 : List FactorSeed := [⟨1367,1309⟩,⟨1373,285⟩,⟨1381,747⟩,⟨1399,407⟩,⟨1409,997⟩,⟨1423,414⟩,⟨1427,653⟩,⟨1429,773⟩,⟨1433,1014⟩,⟨1439,1378⟩,⟨1447,421⟩,⟨1451,664⟩,⟨1453,786⟩,⟨1459,1154⟩,⟨1471,428⟩,⟨1481,1048⟩,⟨1483,1173⟩,⟨1487,1424⟩,⟨1489,61⟩,⟨1493,310⟩,⟨1499,686⟩,⟨1511,1447⟩,⟨1523,697⟩,⟨1531,1211⟩,⟨1543,449⟩,⟨1549,838⟩,⟨1553,1099⟩,⟨1559,1493⟩,⟨1567,456⟩,⟨1571,719⟩,⟨1579,1249⟩,⟨1583,1516⟩,⟨1597,864⟩,⟨1601,1133⟩,⟨1607,1539⟩,⟨1609,66⟩,⟨1613,335⟩,⟨1619,741⟩,⟨1621,877⟩,⟨1627,1287⟩,⟨1637,340⟩,⟨1657,68⟩,⟨1663,484⟩,⟨1667,763⟩,⟨1669,903⟩,⟨1693,916⟩,⟨1697,1201⟩,⟨1699,1344⟩,⟨1709,355⟩,⟨1721,1218⟩,⟨1723,1363⟩,⟨1733,360⟩,⟨1741,942⟩,⟨1747,1382⟩,⟨1753,72⟩,⟨1759,512⟩,⟨1777,73⟩,⟨1783,519⟩,⟨1787,818⟩,⟨1789,968⟩,⟨1801,74⟩,⟨1811,829⟩,⟨1823,1746⟩,⟨1831,533⟩,⟨1847,1769⟩,⟨1861,1007⟩,⟨1867,1477⟩,⟨1871,1792⟩,⟨1873,77⟩,⟨1877,390⟩,⟨1879,547⟩,⟨1889,1337⟩]
def seedHighChunk4 : List FactorSeed := [⟨1901,395⟩,⟨1907,873⟩,⟨1913,1354⟩,⟨1931,884⟩,⟨1933,1046⟩,⟨1949,405⟩,⟨1951,568⟩,⟨1973,410⟩,⟨1979,906⟩,⟨1987,1572⟩,⟨1993,82⟩,⟨1997,415⟩,⟨1999,582⟩,⟨2003,917⟩,⟨2011,1591⟩,⟨2017,83⟩,⟨2027,928⟩,⟨2029,1098⟩,⟨2039,1953⟩,⟨2053,1111⟩,⟨2063,1976⟩,⟨2069,430⟩,⟨2081,1473⟩,⟨2083,1648⟩,⟨2087,1999⟩,⟨2089,86⟩,⟨2099,961⟩,⟨2111,2022⟩,⟨2113,87⟩,⟨2129,1507⟩,⟨2131,1686⟩,⟨2137,88⟩,⟨2141,445⟩,⟨2143,624⟩,⟨2153,1524⟩,⟨2161,89⟩,⟨2179,1724⟩,⟨2203,1743⟩,⟨2207,2114⟩,⟨2213,460⟩,⟨2221,1202⟩,⟨2237,465⟩,⟨2239,652⟩,⟨2243,1027⟩,⟨2251,1781⟩,⟨2267,1038⟩,⟨2269,1228⟩,⟨2273,1609⟩,⟨2281,94⟩,⟨2287,666⟩,⟨2293,1241⟩,⟨2297,1626⟩,⟨2309,480⟩,⟨2311,673⟩,⟨2333,485⟩,⟨2339,1071⟩,⟨2341,1267⟩,⟨2347,1857⟩,⟨2351,2252⟩,⟨2357,490⟩,⟨2371,1876⟩,⟨2377,98⟩,⟨2381,495⟩,⟨2383,694⟩,⟨2389,1293⟩,⟨2393,1694⟩,⟨2399,2298⟩,⟨2411,1104⟩,⟨2417,1711⟩,⟨2423,2321⟩,⟨2437,1319⟩,⟨2441,1728⟩]
def seedHighChunk5 : List FactorSeed := [⟨2447,2344⟩,⟨2459,1126⟩,⟨2467,1952⟩,⟨2473,102⟩,⟨2477,515⟩,⟨2503,729⟩,⟨2521,104⟩,⟨2531,1159⟩,⟨2539,2009⟩,⟨2543,2436⟩,⟨2549,530⟩,⟨2551,743⟩,⟨2557,1384⟩,⟨2579,1181⟩,⟨2591,2482⟩,⟨2593,107⟩,⟨2609,1847⟩,⟨2617,108⟩,⟨2621,545⟩,⟨2633,1864⟩,⟨2647,771⟩,⟨2657,1881⟩,⟨2659,2104⟩,⟨2663,2551⟩,⟨2671,778⟩,⟨2677,1449⟩,⟨2683,2123⟩,⟨2687,2574⟩,⟨2689,111⟩,⟨2693,560⟩,⟨2699,1236⟩,⟨2707,2142⟩,⟨2711,2597⟩,⟨2713,112⟩,⟨2719,792⟩,⟨2729,1932⟩,⟨2731,2161⟩,⟨2741,570⟩,⟨2749,1488⟩,⟨2753,1949⟩,⟨2767,806⟩,⟨2777,1966⟩,⟨2789,580⟩,⟨2791,813⟩,⟨2797,1514⟩,⟨2801,1983⟩,⟨2803,2218⟩,⟨2819,1291⟩,⟨2833,117⟩,⟨2837,590⟩,⟨2843,1302⟩,⟨2851,2256⟩,⟨2857,118⟩,⟨2861,595⟩,⟨2879,2758⟩,⟨2887,841⟩,⟨2897,2051⟩,⟨2903,2781⟩,⟨2909,605⟩,⟨2917,1579⟩,⟨2927,2804⟩,⟨2939,1346⟩,⟨2953,122⟩,⟨2957,615⟩,⟨2963,1357⟩,⟨2969,2102⟩,⟨2971,2351⟩,⟨2999,2873⟩,⟨3001,124⟩,⟨3011,1379⟩,⟨3019,2389⟩,⟨3023,2896⟩]
def seedHighChunk6 : List FactorSeed := [⟨3037,1644⟩,⟨3041,2153⟩,⟨3049,126⟩,⟨3061,1657⟩,⟨3067,2427⟩,⟨3079,897⟩,⟨3083,1412⟩,⟨3089,2187⟩,⟨3109,1683⟩,⟨3119,2988⟩,⟨3121,129⟩,⟨3137,2221⟩,⟨3163,2503⟩,⟨3167,3034⟩,⟨3169,131⟩,⟨3181,1722⟩,⟨3187,2522⟩,⟨3191,3057⟩,⟨3203,1467⟩,⟨3209,2272⟩,⟨3217,133⟩,⟨3221,670⟩,⟨3229,1748⟩,⟨3251,1489⟩,⟨3253,1761⟩,⟨3257,2306⟩,⟨3259,2579⟩,⟨3271,953⟩,⟨3299,1511⟩,⟨3301,1787⟩,⟨3307,2617⟩,⟨3313,137⟩,⟨3319,967⟩,⟨3323,1522⟩,⟨3329,2357⟩,⟨3331,2636⟩,⟨3343,974⟩,⟨3347,1533⟩,⟨3359,3218⟩,⟨3361,139⟩,⟨3371,1544⟩,⟨3373,1826⟩,⟨3389,705⟩,⟨3391,988⟩,⟨3407,3264⟩,⟨3413,710⟩,⟨3433,142⟩,⟨3449,2442⟩,⟨3457,143⟩,⟨3461,720⟩,⟨3463,1009⟩,⟨3467,1588⟩,⟨3469,1878⟩,⟨3491,1599⟩,⟨3499,2769⟩,⟨3511,1023⟩,⟨3517,1904⟩,⟨3527,3379⟩,⟨3529,146⟩,⟨3533,735⟩,⟨3539,1621⟩,⟨3541,1917⟩,⟨3547,2807⟩,⟨3557,740⟩,⟨3559,1037⟩,⟨3571,2826⟩,⟨3581,745⟩,⟨3583,1044⟩,⟨3593,2544⟩,⟨3607,1051⟩,⟨3613,1956⟩,⟨3617,2561⟩]
def seedHighChunk7 : List FactorSeed := [⟨3623,3471⟩,⟨3631,1058⟩,⟨3637,1969⟩,⟨3643,2883⟩,⟨3659,1676⟩,⟨3671,3517⟩,⟨3673,152⟩,⟨3677,765⟩,⟨3691,2921⟩,⟨3697,153⟩,⟨3701,770⟩,⟨3709,2008⟩,⟨3719,3563⟩,⟨3727,1086⟩,⟨3733,2021⟩,⟨3739,2959⟩,⟨3761,2663⟩,⟨3767,3609⟩,⟨3769,156⟩,⟨3779,1731⟩,⟨3793,157⟩,⟨3797,790⟩,⟨3803,1742⟩,⟨3821,795⟩,⟨3823,1114⟩,⟨3833,2714⟩,⟨3847,1121⟩,⟨3851,1764⟩,⟨3853,2086⟩,⟨3863,3701⟩,⟨3877,2099⟩,⟨3881,2748⟩,⟨3889,161⟩,⟨3907,3092⟩,⟨3911,3747⟩,⟨3917,815⟩,⟨3919,1142⟩,⟨3923,1797⟩,⟨3929,2782⟩,⟨3931,3111⟩,⟨3943,1149⟩,⟨3947,1808⟩,⟨3967,1156⟩,⟨3989,830⟩,⟨4001,2833⟩,⟨4003,3168⟩,⟨4007,3839⟩,⟨4013,835⟩,⟨4019,1841⟩,⟨4021,2177⟩,⟨4027,3187⟩,⟨4049,2867⟩,⟨4051,3206⟩,⟨4057,168⟩,⟨4073,2884⟩,⟨4079,3908⟩,⟨4091,1874⟩,⟨4093,2216⟩,⟨4099,3244⟩,⟨4111,1198⟩,⟨4127,3954⟩,⟨4129,171⟩,⟨4133,860⟩,⟨4139,1896⟩,⟨4153,172⟩,⟨4157,865⟩,⟨4159,1212⟩,⟨4177,173⟩,⟨4201,174⟩,⟨4211,1929⟩,⟨4217,2986⟩,⟨4219,3339⟩]
def seedHighChunk8 : List FactorSeed := [⟨4229,880⟩,⟨4231,1233⟩,⟨4241,3003⟩,⟨4243,3358⟩,⟨4253,885⟩,⟨4259,1951⟩,⟨4261,2307⟩,⟨4271,4092⟩,⟨4273,177⟩,⟨4283,1962⟩,⟨4289,3037⟩,⟨4297,178⟩,⟨4327,1261⟩,⟨4337,3071⟩,⟨4339,3434⟩,⟨4349,905⟩,⟨4357,2359⟩,⟨4363,3453⟩,⟨4373,910⟩,⟨4391,4207⟩,⟨4397,915⟩,⟨4409,3122⟩,⟨4421,920⟩,⟨4423,1289⟩,⟨4441,184⟩,⟨4447,1296⟩,⟨4451,2039⟩,⟨4457,3156⟩,⟨4463,4276⟩,⟨4481,3173⟩,⟨4483,3548⟩,⟨4493,935⟩,⟨4507,3567⟩,⟨4513,187⟩,⟨4517,940⟩,⟨4519,1317⟩,⟨4523,2072⟩,⟨4547,2083⟩,⟨4549,2463⟩,⟨4561,189⟩,⟨4567,1331⟩,⟨4583,4391⟩,⟨4591,1338⟩,⟨4597,2489⟩,⟨4603,3643⟩,⟨4621,2502⟩,⟨4637,965⟩,⟨4639,1352⟩,⟨4643,2127⟩,⟨4649,3292⟩,⟨4651,3681⟩,⟨4657,193⟩,⟨4663,1359⟩,⟨4673,3309⟩,⟨4679,4483⟩,⟨4691,2149⟩,⟨4703,4506⟩,⟨4721,3343⟩,⟨4723,3738⟩,⟨4729,196⟩,⟨4733,985⟩,⟨4751,4552⟩,⟨4759,1387⟩,⟨4783,1394⟩,⟨4787,2193⟩,⟨4789,2593⟩,⟨4793,3394⟩,⟨4799,4598⟩,⟨4801,199⟩,⟨4813,2606⟩,⟨4817,3411⟩,⟨4831,1408⟩]
def seedHighChunk9 : List FactorSeed := [⟨4861,2632⟩,⟨4871,4667⟩,⟨4877,1015⟩,⟨4889,3462⟩,⟨4903,1429⟩,⟨4909,2658⟩,⟨4919,4713⟩,⟨4931,2259⟩,⟨4933,2671⟩,⟨4937,3496⟩,⟨4943,4736⟩,⟨4951,1443⟩,⟨4957,2684⟩,⟨4967,4759⟩,⟨4969,206⟩,⟨4973,1035⟩,⟨4987,3947⟩,⟨4993,207⟩,⟨4999,1457⟩,⟨5003,2292⟩,⟨5009,3547⟩,⟨5011,3966⟩,⟨5021,1045⟩,⟨5023,1464⟩,⟨5039,4828⟩,⟨5051,2314⟩,⟨5059,4004⟩,⟨5077,2749⟩,⟨5081,3598⟩,⟨5087,4874⟩,⟨5099,2336⟩,⟨5101,2762⟩,⟨5107,4042⟩,⟨5113,212⟩,⟨5119,1492⟩,⟨5147,2358⟩,⟨5153,3649⟩,⟨5167,1506⟩,⟨5171,2369⟩,⟨5179,4099⟩,⟨5189,1080⟩,⟨5197,2814⟩,⟨5209,216⟩,⟨5227,4137⟩,⟨5231,5012⟩,⟨5233,217⟩,⟨5237,1090⟩,⟨5261,1095⟩,⟨5273,3734⟩,⟨5279,5058⟩,⟨5281,219⟩,⟨5297,3751⟩,⟨5303,5081⟩,⟨5309,1105⟩,⟨5323,4213⟩,⟨5333,1110⟩,⟨5347,4232⟩,⟨5351,5127⟩,⟨5381,1120⟩,⟨5387,2468⟩,⟨5393,3819⟩,⟨5399,5173⟩,⟨5407,1576⟩,⟨5413,2931⟩,⟨5417,3836⟩,⟨5419,4289⟩,⟨5431,1583⟩,⟨5437,2944⟩,⟨5441,3853⟩,⟨5443,4308⟩,⟨5449,226⟩,⟨5471,5242⟩]
def seedHighChunk10 : List FactorSeed := [⟨5477,1140⟩,⟨5479,1597⟩,⟨5483,2512⟩,⟨5501,1145⟩,⟨5503,1604⟩,⟨5507,2523⟩,⟨5519,5288⟩,⟨5521,229⟩,⟨5527,1611⟩,⟨5531,2534⟩,⟨5557,3009⟩,⟨5563,4403⟩,⟨5569,231⟩,⟨5573,1160⟩,⟨5581,3022⟩,⟨5591,5357⟩,⟨5623,1639⟩,⟨5639,5403⟩,⟨5641,234⟩,⟨5647,1646⟩,⟨5651,2589⟩,⟨5653,3061⟩,⟨5657,4006⟩,⟨5659,4479⟩,⟨5669,1180⟩,⟨5683,4498⟩,⟨5689,236⟩,⟨5693,1185⟩,⟨5701,3087⟩,⟨5711,5472⟩,⟨5717,1190⟩,⟨5737,238⟩,⟨5741,1195⟩,⟨5743,1674⟩,⟨5749,3113⟩,⟨5779,4574⟩,⟨5783,5541⟩,⟨5791,1688⟩,⟨5801,4108⟩,⟨5807,5564⟩,⟨5813,1210⟩,⟨5821,3152⟩,⟨5827,4612⟩,⟨5839,1702⟩,⟨5843,2677⟩,⟨5849,4142⟩,⟨5851,4631⟩,⟨5857,243⟩,⟨5861,1220⟩,⟨5867,2688⟩,⟨5869,3178⟩,⟨5879,5633⟩,⟨5881,244⟩,⟨5897,4176⟩,⟨5903,5656⟩,⟨5923,4688⟩,⟨5927,5679⟩,⟨5939,2721⟩,⟨5953,247⟩,⟨5981,1245⟩,⟨5987,2743⟩,⟨6007,1751⟩,⟨6011,2754⟩,⟨6029,1255⟩,⟨6037,3269⟩,⟨6043,4783⟩,⟨6047,5794⟩,⟨6053,1260⟩,⟨6067,4802⟩,⟨6073,252⟩,⟨6079,1772⟩,⟨6089,4312⟩]
def seedHighChunk11 : List FactorSeed := [⟨6091,4821⟩,⟨6101,1270⟩,⟨6113,4329⟩,⟨6121,254⟩,⟨6131,2809⟩,⟨6133,3321⟩,⟨6143,5886⟩,⟨6151,1793⟩,⟨6163,4878⟩,⟨6173,1285⟩,⟨6197,1290⟩,⟨6199,1807⟩,⟨6203,2842⟩,⟨6211,4916⟩,⟨6217,258⟩,⟨6221,1295⟩,⟨6229,3373⟩,⟨6247,1821⟩,⟨6257,4431⟩,⟨6263,6001⟩,⟨6269,1305⟩,⟨6271,1828⟩,⟨6277,3399⟩,⟨6287,6024⟩,⟨6299,2886⟩,⟨6301,3412⟩,⟨6311,6047⟩,⟨6317,1315⟩,⟨6323,2897⟩,⟨6329,4482⟩,⟨6337,263⟩,⟨6343,1849⟩,⟨6353,4499⟩,⟨6359,6093⟩,⟨6361,264⟩,⟨6367,1856⟩,⟨6373,3451⟩,⟨6379,5049⟩,⟨6389,1330⟩,⟨6397,3464⟩,⟨6421,3477⟩,⟨6427,5087⟩,⟨6449,4567⟩,⟨6451,5106⟩,⟨6469,3503⟩,⟨6473,4584⟩,⟨6481,269⟩,⟨6491,2974⟩,⟨6521,4618⟩,⟨6529,271⟩,⟨6547,5182⟩,⟨6551,6277⟩,⟨6553,272⟩,⟨6563,3007⟩,⟨6569,4652⟩,⟨6571,5201⟩,⟨6577,273⟩,⟨6581,1370⟩,⟨6599,6323⟩,⟨6607,1926⟩,⟨6619,5239⟩,⟨6637,3594⟩,⟨6653,1385⟩,⟨6659,3051⟩,⟨6661,3607⟩,⟨6673,277⟩,⟨6679,1947⟩,⟨6689,4737⟩,⟨6691,5296⟩,⟨6701,1395⟩,⟨6703,1954⟩,⟨6709,3633⟩]
def seedHighChunk12 : List FactorSeed := [⟨6719,6438⟩,⟨6733,3646⟩,⟨6737,4771⟩,⟨6761,4788⟩,⟨6763,5353⟩,⟨6779,3106⟩,⟨6781,3672⟩,⟨6791,6507⟩,⟨6793,282⟩,⟨6803,3117⟩,⟨6823,1989⟩,⟨6827,3128⟩,⟨6829,3698⟩,⟨6833,4839⟩,⟨6841,284⟩,⟨6857,4856⟩,⟨6863,6576⟩,⟨6869,1430⟩,⟨6871,2003⟩,⟨6883,5448⟩,⟨6899,3161⟩,⟨6907,5467⟩,⟨6911,6622⟩,⟨6917,1440⟩,⟨6947,3183⟩,⟨6949,3763⟩,⟨6959,6668⟩,⟨6961,289⟩,⟨6967,2031⟩,⟨6971,3194⟩,⟨6977,4941⟩,⟨6983,6691⟩,⟨6991,2038⟩,⟨6997,3789⟩,⟨7001,4958⟩,⟨7013,1460⟩,⟨7019,3216⟩,⟨7027,5562⟩,⟨7039,2052⟩,⟨7043,3227⟩,⟨7057,293⟩,⟨7069,3828⟩,⟨7079,6783⟩,⟨7103,6806⟩,⟨7109,1480⟩,⟨7121,5043⟩,⟨7127,6829⟩,⟨7129,296⟩,⟨7151,6852⟩,⟨7159,2087⟩,⟨7177,298⟩,⟨7187,3293⟩,⟨7193,5094⟩,⟨7207,2101⟩,⟨7211,3304⟩,⟨7213,3906⟩,⟨7219,5714⟩,⟨7229,1505⟩,⟨7237,3919⟩,⟨7243,5733⟩,⟨7247,6944⟩,⟨7253,1510⟩,⟨7283,3337⟩,⟨7297,303⟩,⟨7307,3348⟩,⟨7309,3958⟩,⟨7321,304⟩,⟨7331,3359⟩,⟨7333,3971⟩,⟨7349,1530⟩,⟨7351,2143⟩,⟨7369,306⟩]
def seedHighChunk13 : List FactorSeed := [⟨7393,307⟩,⟨7411,5866⟩,⟨7417,308⟩,⟨7433,5264⟩,⟨7451,3414⟩,⟨7457,5281⟩,⟨7459,5904⟩,⟨7477,4049⟩,⟨7481,5298⟩,⟨7487,7174⟩,⟨7489,311⟩,⟨7499,3436⟩,⟨7507,5942⟩,⟨7517,1565⟩,⟨7523,3447⟩,⟨7529,5332⟩,⟨7537,313⟩,⟨7541,1570⟩,⟨7547,3458⟩,⟨7549,4088⟩,⟨7559,7243⟩,⟨7561,314⟩,⟨7573,4101⟩,⟨7577,5366⟩,⟨7583,7266⟩,⟨7589,1580⟩,⟨7591,2213⟩,⟨7603,6018⟩,⟨7607,7289⟩,⟨7621,4127⟩,⟨7639,2227⟩,⟨7643,3502⟩,⟨7649,5417⟩,⟨7669,4153⟩,⟨7673,5434⟩,⟨7681,319⟩,⟨7687,2241⟩,⟨7691,3524⟩,⟨7699,6094⟩,⟨7703,7381⟩,⟨7717,4179⟩,⟨7723,6113⟩,⟨7727,7404⟩,⟨7741,4192⟩,⟨7753,322⟩,⟨7757,1615⟩,⟨7759,2262⟩,⟨7789,4218⟩,⟨7793,5519⟩,⟨7817,5536⟩,⟨7823,7496⟩,⟨7829,1630⟩,⟨7841,5553⟩,⟨7853,1635⟩,⟨7867,6227⟩,⟨7873,327⟩,⟨7877,1640⟩,⟨7879,2297⟩,⟨7883,3612⟩,⟨7901,1645⟩,⟨7907,3623⟩,⟨7919,7588⟩,⟨7927,2311⟩,⟨7933,4296⟩,⟨7937,5621⟩,⟨7949,1655⟩,⟨7951,2318⟩,⟨7963,6303⟩,⟨7993,332⟩,⟨8009,5672⟩,⟨8011,6341⟩,⟨8017,333⟩]
def seedHighChunk14 : List FactorSeed := [⟨8039,7703⟩,⟨8053,4361⟩,⟨8059,6379⟩,⟨8069,1680⟩,⟨8081,5723⟩,⟨8087,7749⟩,⟨8089,336⟩,⟨8093,1685⟩,⟨8101,4387⟩,⟨8111,7772⟩,⟨8117,1690⟩,⟨8123,3722⟩,⟨8147,3733⟩,⟨8161,339⟩,⟨8167,2381⟩,⟨8171,3744⟩,⟨8179,6474⟩,⟨8191,2388⟩,⟨8209,341⟩,⟨8219,3766⟩,⟨8221,4452⟩,⟨8231,7887⟩,⟨8233,342⟩,⟨8237,1715⟩,⟨8243,3777⟩,⟨8263,2409⟩,⟨8269,4478⟩,⟨8273,5859⟩,⟨8287,2416⟩,⟨8291,3799⟩,⟨8293,4491⟩,⟨8297,5876⟩,⟨8311,2423⟩,⟨8317,4504⟩,⟨8329,346⟩,⟨8353,347⟩,⟨8363,3832⟩,⟨8369,5927⟩,⟨8377,348⟩,⟨8387,3843⟩,⟨8389,4543⟩,⟨8419,6664⟩,⟨8423,8071⟩,⟨8429,1755⟩,⟨8431,2458⟩,⟨8443,6683⟩,⟨8447,8094⟩,⟨8461,4582⟩,⟨8467,6702⟩,⟨8501,1770⟩,⟨8513,6029⟩,⟨8521,354⟩,⟨8527,2486⟩,⟨8537,6046⟩,⟨8539,6759⟩,⟨8543,8186⟩,⟨8563,6778⟩,⟨8573,1785⟩,⟨8581,4647⟩,⟨8597,1790⟩,⟨8599,2507⟩,⟨8609,6097⟩,⟨8623,2514⟩,⟨8627,3953⟩,⟨8629,4673⟩,⟨8641,359⟩,⟨8647,2521⟩,⟨8663,8301⟩,⟨8669,1805⟩,⟨8677,4699⟩,⟨8681,6148⟩,⟨8689,361⟩]
def seedHighChunk15 : List FactorSeed := [⟨8693,1810⟩,⟨8699,3986⟩,⟨8707,6892⟩,⟨8713,362⟩,⟨8719,2542⟩,⟨8731,6911⟩,⟨8737,363⟩,⟨8741,1820⟩,⟨8747,4008⟩,⟨8753,6199⟩,⟨8761,364⟩,⟨8779,6949⟩,⟨8783,8416⟩,⟨8803,6968⟩,⟨8807,8439⟩,⟨8819,4041⟩,⟨8821,4777⟩,⟨8831,8462⟩,⟨8837,1840⟩,⟨8839,2577⟩,⟨8849,6267⟩,⟨8861,1845⟩,⟨8863,2584⟩,⟨8867,4063⟩,⟨8887,2591⟩,⟨8893,4816⟩,⟨8923,7063⟩,⟨8929,371⟩,⟨8933,1860⟩,⟨8941,4842⟩,⟨8951,8577⟩,⟨8963,4107⟩,⟨8969,6352⟩,⟨8971,7101⟩,⟨8999,8623⟩,⟨9001,374⟩,⟨9007,2626⟩,⟨9011,4129⟩,⟨9013,4881⟩,⟨9029,1880⟩,⟨9041,6403⟩,⟨9043,7158⟩,⟨9049,376⟩,⟨9059,4151⟩,⟨9067,7177⟩,⟨9091,7196⟩,⟨9103,2654⟩,⟨9109,4933⟩,⟨9127,2661⟩,⟨9133,4946⟩,⟨9137,6471⟩,⟨9151,2668⟩,⟨9157,4959⟩,⟨9161,6488⟩,⟨9173,1910⟩,⟨9181,4972⟩,⟨9187,7272⟩,⟨9199,2682⟩,⟨9203,4217⟩,⟨9209,6522⟩,⟨9221,1920⟩,⟨9227,4228⟩,⟨9239,8853⟩,⟨9241,384⟩,⟨9257,6556⟩,⟨9277,5024⟩,⟨9281,6573⟩,⟨9283,7348⟩,⟨9293,1935⟩,⟨9311,8922⟩,⟨9319,2717⟩,⟨9323,4272⟩]
def seedHighChunk16 : List FactorSeed := [⟨9337,388⟩,⟨9341,1945⟩,⟨9343,2724⟩,⟨9349,5063⟩,⟨9371,4294⟩,⟨9377,6641⟩,⟨9391,2738⟩,⟨9397,5089⟩,⟨9403,7443⟩,⟨9413,1960⟩,⟨9419,4316⟩,⟨9421,5102⟩,⟨9431,9037⟩,⟨9433,392⟩,⟨9437,1965⟩,⟨9439,2752⟩,⟨9461,1970⟩,⟨9463,2759⟩,⟨9467,4338⟩,⟨9473,6709⟩,⟨9479,9083⟩,⟨9491,4349⟩,⟨9497,6726⟩,⟨9511,2773⟩,⟨9521,6743⟩,⟨9533,1985⟩,⟨9539,4371⟩,⟨9547,7557⟩,⟨9551,9152⟩,⟨9587,4393⟩,⟨9601,399⟩,⟨9613,5206⟩,⟨9619,7614⟩,⟨9623,9221⟩,⟨9629,2005⟩,⟨9631,2808⟩,⟨9643,7633⟩,⟨9649,401⟩,⟨9661,5232⟩,⟨9677,2015⟩,⟨9679,2822⟩,⟨9689,6862⟩,⟨9697,403⟩,⟨9719,9313⟩,⟨9721,404⟩,⟨9733,5271⟩,⟨9739,7709⟩,⟨9743,9336⟩,⟨9749,2030⟩,⟨9767,9359⟩,⟨9769,406⟩,⟨9781,5297⟩,⟨9787,7747⟩,⟨9791,9382⟩,⟨9803,4492⟩,⟨9811,7766⟩,⟨9817,408⟩,⟨9829,5323⟩,⟨9833,6964⟩,⟨9839,9428⟩,⟨9851,4514⟩,⟨9857,6981⟩,⟨9859,7804⟩,⟨9871,2878⟩,⟨9883,7823⟩,⟨9887,9474⟩,⟨9901,5362⟩,⟨9907,7842⟩,⟨9923,4547⟩,⟨9929,7032⟩,⟨9931,7861⟩,⟨9941,2070⟩]
def seedHighChunk17 : List FactorSeed := [⟨9949,5388⟩,⟨9967,2906⟩,⟨9973,5401⟩,⟨10007,9589⟩,⟨10009,416⟩,⟨10037,2090⟩,⟨10039,2927⟩,⟨10061,2095⟩,⟨10067,4613⟩,⟨10069,5453⟩,⟨10079,9658⟩,⟨10091,4624⟩,⟨10093,5466⟩,⟨10099,7994⟩,⟨10103,9681⟩,⟨10111,2948⟩,⟨10133,2110⟩,⟨10139,4646⟩,⟨10141,5492⟩,⟨10151,9727⟩,⟨10159,2962⟩,⟨10163,4657⟩,⟨10169,7202⟩,⟨10177,423⟩,⟨10181,2120⟩,⟨10193,7219⟩,⟨10211,4679⟩,⟨10223,9796⟩,⟨10243,8108⟩,⟨10247,9819⟩,⟨10253,2135⟩,⟨10259,4701⟩,⟨10267,8127⟩,⟨10271,9842⟩,⟨10273,427⟩,⟨10289,7287⟩,⟨10301,2145⟩,⟨10303,3004⟩,⟨10313,7304⟩,⟨10321,429⟩,⟨10331,4734⟩,⟨10333,5596⟩,⟨10337,7321⟩,⟨10343,9911⟩,⟨10357,5609⟩,⟨10369,431⟩,⟨10391,9957⟩,⟨10399,3032⟩,⟨10427,4778⟩,⟨10429,5648⟩,⟨10433,7389⟩,⟨10453,5661⟩,⟨10457,7406⟩,⟨10459,8279⟩,⟨10463,10026⟩,⟨10477,5674⟩,⟨10487,10049⟩,⟨10499,4811⟩,⟨10501,5687⟩,⟨10513,437⟩,⟨10529,7457⟩,⟨10531,8336⟩,⟨10559,10118⟩,⟨10567,3081⟩,⟨10589,2205⟩,⟨10597,5739⟩,⟨10601,7508⟩,⟨10607,10164⟩,⟨10613,2210⟩,⟨10627,8412⟩,⟨10631,10187⟩,⟨10639,3102⟩]
def seedHighChunk18 : List FactorSeed := [⟨10651,8431⟩,⟨10657,443⟩,⟨10663,3109⟩,⟨10667,4888⟩,⟨10687,3116⟩,⟨10691,4899⟩,⟨10709,2230⟩,⟨10711,3123⟩,⟨10723,8488⟩,⟨10729,446⟩,⟨10733,2235⟩,⟨10739,4921⟩,⟨10753,447⟩,⟨10771,8526⟩,⟨10781,2245⟩,⟨10789,5843⟩,⟨10799,10348⟩,⟨10831,3158⟩,⟨10837,5869⟩,⟨10847,10394⟩,⟨10853,2260⟩,⟨10859,4976⟩,⟨10861,5882⟩,⟨10867,8602⟩,⟨10883,4987⟩,⟨10889,7712⟩,⟨10891,8621⟩,⟨10903,3179⟩,⟨10909,5908⟩,⟨10937,7746⟩,⟨10939,8659⟩,⟨10949,2280⟩,⟨10957,5934⟩,⟨10973,2285⟩,⟨10979,5031⟩,⟨10987,8697⟩,⟨10993,457⟩,⟨11003,5042⟩,⟨11027,5053⟩,⟨11047,3221⟩,⟨11057,7831⟩,⟨11059,8754⟩,⟨11069,2305⟩,⟨11071,3228⟩,⟨11083,8773⟩,⟨11087,10624⟩,⟨11093,2310⟩,⟨11113,462⟩,⟨11117,2315⟩,⟨11119,3242⟩,⟨11131,8811⟩,⟨11149,6038⟩,⟨11159,10693⟩,⟨11161,464⟩,⟨11171,5119⟩,⟨11173,6051⟩,⟨11177,7916⟩,⟨11197,6064⟩,⟨11213,2335⟩,⟨11239,3277⟩,⟨11243,5152⟩,⟨11251,8906⟩,⟨11257,468⟩,⟨11261,2345⟩,⟨11273,7984⟩,⟨11279,10808⟩,⟨11287,3291⟩,⟨11299,8944⟩,⟨11311,3298⟩,⟨11317,6129⟩,⟨11321,8018⟩,⟨11329,471⟩]
def seedHighChunk19 : List FactorSeed := [⟨11351,10877⟩,⟨11353,472⟩,⟨11369,8052⟩,⟨11383,3319⟩,⟨11393,8069⟩,⟨11399,10923⟩,⟨11411,5229⟩,⟨11423,10946⟩,⟨11437,6194⟩,⟨11443,9058⟩,⟨11447,10969⟩,⟨11467,9077⟩,⟨11471,10992⟩,⟨11483,5262⟩,⟨11489,8137⟩,⟨11491,9096⟩,⟨11497,478⟩,⟨11503,3354⟩,⟨11519,11038⟩,⟨11527,3361⟩,⟨11549,2405⟩,⟨11551,3368⟩,⟨11579,5306⟩,⟨11587,9172⟩,⟨11593,482⟩,⟨11597,2415⟩,⟨11617,483⟩,⟨11621,2420⟩,⟨11633,8239⟩,⟨11657,8256⟩,⟨11677,6324⟩,⟨11681,8273⟩,⟨11689,486⟩,⟨11699,5361⟩,⟨11701,6337⟩,⟨11717,2440⟩,⟨11719,3417⟩,⟨11731,9286⟩,⟨11743,3424⟩,⟨11777,8341⟩,⟨11779,9324⟩,⟨11783,11291⟩,⟨11789,2455⟩,⟨11801,8358⟩,⟨11807,11314⟩,⟨11813,2460⟩,⟨11821,6402⟩,⟨11827,9362⟩,⟨11831,11337⟩,⟨11833,492⟩,⟨11839,3452⟩,⟨11863,3459⟩,⟨11867,5438⟩,⟨11887,3466⟩,⟨11897,8426⟩,⟨11903,11406⟩,⟨11909,2480⟩,⟨11923,9438⟩,⟨11927,11429⟩,⟨11933,2485⟩,⟨11939,5471⟩,⟨11941,6467⟩,⟨11953,497⟩,⟨11959,3487⟩,⟨11969,8477⟩,⟨11971,9476⟩,⟨11981,2495⟩,⟨11987,5493⟩,⟨12007,3501⟩,⟨12011,5504⟩,⟨12037,6519⟩,⟨12041,8528⟩]
def seedHighChunk20 : List FactorSeed := [⟨12043,9533⟩,⟨12049,501⟩,⟨12071,11567⟩,⟨12073,502⟩,⟨12097,503⟩,⟨12101,2520⟩,⟨12107,5548⟩,⟨12109,6558⟩,⟨12113,8579⟩,⟨12119,11613⟩,⟨12143,11636⟩,⟨12149,2530⟩,⟨12157,6584⟩,⟨12161,8613⟩,⟨12163,9628⟩,⟨12197,2540⟩,⟨12203,5592⟩,⟨12211,9666⟩,⟨12227,5603⟩,⟨12239,11728⟩,⟨12241,509⟩,⟨12251,5614⟩,⟨12253,6636⟩,⟨12263,11751⟩,⟨12269,2555⟩,⟨12277,6649⟩,⟨12281,8698⟩,⟨12289,511⟩,⟨12301,6662⟩,⟨12323,5647⟩,⟨12329,8732⟩,⟨12343,3599⟩,⟨12347,5658⟩,⟨12373,6701⟩,⟨12377,8766⟩,⟨12379,9799⟩,⟨12391,3613⟩,⟨12401,8783⟩,⟨12409,516⟩,⟨12413,2585⟩,⟨12421,6727⟩,⟨12433,517⟩,⟨12437,2590⟩,⟨12451,9856⟩,⟨12457,518⟩,⟨12473,8834⟩,⟨12479,11958⟩,⟨12487,3641⟩,⟨12491,5724⟩,⟨12497,8851⟩,⟨12503,11981⟩,⟨12511,3648⟩,⟨12517,6779⟩,⟨12527,12004⟩,⟨12539,5746⟩,⟨12541,6792⟩,⟨12547,9932⟩,⟨12553,522⟩,⟨12569,8902⟩,⟨12577,523⟩,⟨12583,3669⟩,⟨12589,6818⟩,⟨12601,524⟩,⟨12611,5779⟩,⟨12613,6831⟩,⟨12619,9989⟩,⟨12637,6844⟩,⟨12641,8953⟩,⟨12647,12119⟩,⟨12653,2635⟩,⟨12659,5801⟩,⟨12671,12142⟩]
def seedHighChunk21 : List FactorSeed := [⟨12689,8987⟩,⟨12697,528⟩,⟨12703,3704⟩,⟨12713,9004⟩,⟨12721,529⟩,⟨12739,10084⟩,⟨12743,12211⟩,⟨12757,6909⟩,⟨12763,10103⟩,⟨12781,6922⟩,⟨12791,12257⟩,⟨12799,3732⟩,⟨12809,9072⟩,⟨12821,2670⟩,⟨12823,3739⟩,⟨12829,6948⟩,⟨12841,534⟩,⟨12853,6961⟩,⟨12889,536⟩,⟨12893,2685⟩,⟨12899,5911⟩,⟨12907,10217⟩,⟨12911,12372⟩,⟨12917,2690⟩,⟨12919,3767⟩,⟨12923,5922⟩,⟨12941,2695⟩,⟨12953,9174⟩,⟨12959,12418⟩,⟨12967,3781⟩,⟨12973,7026⟩,⟨12979,10274⟩,⟨12983,12441⟩,⟨13001,9208⟩,⟨13003,10293⟩,⟨13007,12464⟩,⟨13009,541⟩,⟨13033,542⟩,⟨13037,2715⟩,⟨13043,5977⟩,⟨13049,9242⟩,⟨13063,3809⟩,⟨13093,7091⟩,⟨13099,10369⟩,⟨13103,12556⟩,⟨13109,2730⟩,⟨13121,9293⟩,⟨13127,12579⟩,⟨13147,10407⟩,⟨13151,12602⟩,⟨13159,3837⟩,⟨13163,6032⟩,⟨13171,10426⟩,⟨13177,548⟩,⟨13183,3844⟩,⟨13187,6043⟩,⟨13217,9361⟩,⟨13219,10464⟩,⟨13229,2755⟩,⟨13241,9378⟩,⟨13249,551⟩,⟨13259,6076⟩,⟨13267,10502⟩,⟨13291,10521⟩,⟨13297,553⟩,⟨13309,7208⟩,⟨13313,9429⟩,⟨13327,3886⟩,⟨13331,6109⟩,⟨13337,9446⟩,⟨13339,10559⟩,⟨13367,12809⟩]
def seedHighChunk22 : List FactorSeed := [⟨13381,7247⟩,⟨13397,2790⟩,⟨13399,3907⟩,⟨13411,10616⟩,⟨13417,558⟩,⟨13421,2795⟩,⟨13441,559⟩,⟨13451,6164⟩,⟨13457,9531⟩,⟨13463,12901⟩,⟨13469,2805⟩,⟨13477,7299⟩,⟨13487,12924⟩,⟨13499,6186⟩,⟨13513,562⟩,⟨13523,6197⟩,⟨13537,563⟩,⟨13553,9599⟩,⟨13567,3956⟩,⟨13577,9616⟩,⟨13591,3963⟩,⟨13597,7364⟩,⟨13613,2835⟩,⟨13619,6241⟩,⟨13627,10787⟩,⟨13633,567⟩,⟨13649,9667⟩,⟨13669,7403⟩,⟨13679,13108⟩,⟨13681,569⟩,⟨13687,3991⟩,⟨13691,6274⟩,⟨13693,7416⟩,⟨13697,9701⟩,⟨13709,2855⟩,⟨13711,3998⟩,⟨13721,9718⟩,⟨13723,10863⟩,⟨13729,571⟩,⟨13751,13177⟩,⟨13757,2865⟩,⟨13759,4012⟩,⟨13763,6307⟩,⟨13781,2870⟩,⟨13789,7468⟩,⟨13799,13223⟩,⟨13807,4026⟩,⟨13829,2880⟩,⟨13831,4033⟩,⟨13841,9803⟩,⟨13859,6351⟩,⟨13873,577⟩,⟨13877,2890⟩,⟨13879,4047⟩,⟨13883,6362⟩,⟨13901,2895⟩,⟨13903,4054⟩,⟨13907,6373⟩,⟨13913,9854⟩,⟨13921,579⟩,⟨13931,6384⟩,⟨13933,7546⟩,⟨13963,11053⟩,⟨13967,13384⟩,⟨13997,2915⟩,⟨13999,4082⟩,⟨14009,9922⟩,⟨14011,11091⟩,⟨14029,7598⟩,⟨14033,9939⟩,⟨14051,6439⟩,⟨14057,9956⟩]
def seedHighChunk23 : List FactorSeed := [⟨14071,4103⟩,⟨14081,9973⟩,⟨14083,11148⟩,⟨14087,13499⟩,⟨14107,11167⟩,⟨14143,4124⟩,⟨14149,7663⟩,⟨14153,10024⟩,⟨14159,13568⟩,⟨14173,7676⟩,⟨14177,10041⟩,⟨14197,7689⟩,⟨14207,13614⟩,⟨14221,7702⟩,⟨14243,6527⟩,⟨14249,10092⟩,⟨14251,11281⟩,⟨14281,594⟩,⟨14293,7741⟩,⟨14303,13706⟩]
def seedsHigh : List FactorSeed := seedHighChunk0 ++ seedHighChunk1 ++ seedHighChunk2 ++ seedHighChunk3 ++ seedHighChunk4 ++ seedHighChunk5 ++ seedHighChunk6 ++ seedHighChunk7 ++ seedHighChunk8 ++ seedHighChunk9 ++ seedHighChunk10 ++ seedHighChunk11 ++ seedHighChunk12 ++ seedHighChunk13 ++ seedHighChunk14 ++ seedHighChunk15 ++ seedHighChunk16 ++ seedHighChunk17 ++ seedHighChunk18 ++ seedHighChunk19 ++ seedHighChunk20 ++ seedHighChunk21 ++ seedHighChunk22 ++ seedHighChunk23
def wordHigh : Nat := 0xffdef3fffff7ef7ffbf7fddbdbbffff3feffffffef3ff7ffffebfb6fbeff6d7be7ff9ffffff7779fffaeefbff6fbdffffeedff3fdfffafffbffeb7ffedeaffdfbfbffedfffbfeb7ffe5de7ef5ffbfffdffbf7e7fbffffedffbd7f7fff6fbefaf3aff9dbdfbffeb9bfffbfb7ffffd77fcfbdff7f7fdfb7ebcbffff7ddffefdcffb7fff3ffdffdffbfefe3feef6ffffeffefffffef7fbf7fdffff5ffffff729ffffffb7f3bffffeffffbfffbffff7bbffffeffffff6feffbffffef9f6ebfff7ffffefbc7f77bffffd7ff7bcfdffff36bfbd6fff9fdf7fdff2fdffe7eeef7fff3dfcff3bee3bfffb5f8f777d7bffeffffbff9ffefbffd6ffe77fbf5bfff7f99fefbfbe7fffcfffdfafdf7effdffbfffed1fdefedcaffff7ffcffffceb7bff6f5fdffdb6ffff6ffffffffeff9fffbffbff7ffdffbeef7adfffefdbf6ccfffc6ff5fdfb7f7ff7f7fbffff3eafffebf2ffd7ff7ffb73ffa73effffffa7faffffefadbefffffffb7fcffbff7dffcffebcffbb7ffbfe7feffbfffdf3bef73efdbdf9fbb7eff9dff6dffd7fbfffbfe5ffbdf7bcfef5fefabfffef7f7ff3fffbebf6dfff77fbffff8efbfaefffeff77f7afdfffdfbd7dfefffeb7efffeeffdfffaf7fdef67fdffff6bf7f6ffff7ffedde5bfffef9ffcefffe63dbff9fffefffffd7ffffffff57fff9df7fb7bfbf6dfff7ff7fedfbbadfedefc6fefebbffff7edfbfb97ff6e7fffeffbdfdffbff7fcfff7fefbffd7f7fdd7bbfdedebefffffef5ffff79f3ffdf7ffd7ff3fcb5fff7fbfef979efdbffefdfeedceffb7fdeb5f677effebfddffafffbfcfff797e3fe5fbfbf7fdbff5e9ff9ef5fbdbff53fdbfcfff7fa5e7fdf757be75fde7f3e6efbffbf7def9ce7ffbddebfedff7ffbb5d7f5fd7effe7f7effffdffbfffc7f6ff3ff8ff53fdbfff4ffeff7fe977befdf7efeef9d67faff77ffeffff7fbffffdfad717feff5dfeffafefed7e7fe57f8fffdeeff7fdcff3bfed7bfff9fef5ff5fbfdffffdf7fabd3bff7ef5bff7ff7ffdffefeb7efeefffb9dfd7ffbfff7f3becffbffffffdf7e8ebbffffffff77dffffffff57fffdefdffdfdbbffdfffe7bfbfdeffffffbefffaff2d7de77ffffbfffedce7bf3ffff2e5f7df73ffbfffffffbfefffcfd3ffcff7ffffdfdffd6ffffffdefbe7bfbddbf7deff9f7f7efeb7ffffd3de6f7deaffff7f5feabdfe7fbbdf7ffff7eefffffeff1efffdeffd3fff7ff7e7fafbf3f67dfbebf6bfbbdedbf7fdf79ff73feffdffffb7fff7fdfb3be7ffaff7fbddffffefdefffbfbfef6edffafff7dbf77bbefd5ddbfff76ffffbf5f7a7ef6bbbf7e9bdef5ffdf7bfe6ffef7fd9fffed7edfbff1ff7ffddff7787adff77feffeffe7fb4eff5bbffb5ff7fffdbffdfffde77fefebf7bfffffff7fdffffcebd3e6bdfffff6e6afffffff9ef56dffb2ffbfddef7dedafffeffbedffbf5eddefffbfffffaffffefffee6ffffdfffd5ffffffbbbcfdfbefdcb5efcfefbefff7f9ffffeef7ffffddf7ffbef3fffffbfbefdff6f7ffe7dfbc3fff7ef4fffffffef5fffdfbe375ffffef5efffffdfad337f7f5cffe7f9ffffbdbbfecffdf7ff7fff79fffdebfffff7ebfbdff3f73fd8f3ffc7ff7fdf1dffed9f76ffdcf3fed3fdff2fbe7ef7fef3ff5fdbfef7eeefdfefffdb777afdabffeeffffffd9dffeffffffd7bfbfffb9ffbbdeffffdfffd7fb7ffbf6d5fffdee79fdff7fff9df7fbdf57fdaff9ecf3f79fb7fddbb8dfafefffffbfeddcf7ffd77ff9ff74aff7ddfff7f6efdb7effddffede2bdbeefbfffbfefff7fd7fe9cfbfbf7dffffd9ff77fafbffffff6effff9d3ffcefffefffbc7fd7ff7f6feefffe7dfffbfcbffb3fd7d7deff5ffff7ffffff5f7e97eddedfffbf7ffde3d7dfbffe7ef5fdffefffdfbfbffb7ffff76ff9ffbdfcf79f7effdfedfaf7bff7fffefadff73fff5ffaefe3ffffdfffffbfd7ffeffdfffe7ed7fffffffdf76b6df3b6bfff7fffddff6fbdef3faff7dfdb57fffffbffffd7ef7c76bdfdfdbfffffd7fdfffbbf9feddf7ffeef777ffedbf7efeffebfbdb5be7ff5ff3ff9fffbefff6fe77fbd77cfdbd7ffff9bf7dfffeffe5f3fedff9bf77efcfffbf3fbefffdafbfeffff7fdffeffb7ddebbfeeeb3f77dff7fb6dfe78afe9edff75bff77bf7f5bff7bafb3efef1fbfffdffffefffffbfffbcfff7ffe7ffff3eee77effefddefbfafbfff67f8cfabffff7ffe7ff97fbffefdff5fb7ffe7fbfffcdfefdf7ffffdaffefffabffb3eebdfd7ffff6e9fff7bef7bfffcf7fef7ffb7e7bf57fffffbdbeffb9dffffff1afffb7dff7df7bfefeeb3ef7fcf7ffdffffefdef7b6ef7bff7fddfbff7ffaf7bdfff7ffefafbdeffeedf7ffff9fefffefdf3effbdbef2fbfffddbffbef6f72fdfddffb7eaff3ffce9bffffeff3fdffbbcf7ffab7fd7efffbfffdbffaffffe7fcfbfffdfbff72d5beffefdffdb7af7affffeeffdef6fbfdff7df75fadfffefef6dfff4ffbfffdffb9f7ffeefbbf67fbe7edfdfbbbdfffff5efdbebdfffbfef72f7febf9fffbffcfffbdfdebde7ffdfd7feffffffffdfabffefffff77d96fbdbffbfcffb3ef7d7f5bfffcfddbfeffb4f7fdff7fdc3ffff77bff7fcefbfbfe69edcff7ef7fbff797fe7ff97b7dfeffdfffbbfffbfdfbffbf6dfffff8ff7f7fefdefd79fbf77ffcff7efbf5d73dfff7faefb78f7efaf76f7fd3ffedfd3ffeffbfef7fdbf7affbfffbf59ff7ad7edfef7f6ffe7ef7b3fee7fbbffdfffffef7ff7c6bf7cfff6fdfffeffbeffaf6ff7fbbfffdff6df9fffbd7bbdfdfddfef5efebffff7fdafe7bf7f7ffee7fbcfdefc67dbffbabfff7ffbfdef77fefffefef7bfff7feffffdfffff7bfffd6fffffdaf7ffdfff3dbfbf7defd7f7efcffffcf5f7af67bffebfdbefff9e7f7ff7fcd7ebffdff8f7ffaf7277defffffeffffefdff3f6eeffffe7fbffffebdfbfeff9fefff59f3bfcee5fa7fbffdfffefff7efff7eef7fb7fbfefefdfe75ffeb969f33fbfebfdfffffff3feff7ff7f7fff63edf3debfaffaff73fdeb7ffffeecf7cfdff7eef5aff3ffffefeedbb7efb76fff3fffefede7f6ff7f79f7ffa5effe5f79fffffbdf7eff3ffe7eddeffdfffefffeefdfdf3affeddff7ffd7f9fffb77bdfffffeffef7bffef7dfef7af7affdff7ddf2fbfff7fa7ffefefbdfffffbfffbff7fffff7fddbfffeffeffffdfe7fff5fdff76f4fdff7e7f77fefbbffff7bfbbff67b7deffdff3fff7edfbdfbeffeffccff6f6effffffbbfff7d7fffeffdfd7ef7bf37fefbddffe7ffdebeeffffacfdedfbb6ffff7e5bff96efff7bb5f7eb7f6fbbfdfbffffbfeeffff67feffffcfffbfedfdbf5fbdcffdbfdfffff7ddb5bffd6fffee7bdbcff59fbfed67bfffef1f7ffeeefddfdf7fbfffcbf7f3fe6b3df7fcf7ef7dfff7fff9fd6afffdfdfe76fffebfaefa7bffefff7ffffef7cfef7fffedfd7b7ffdbfdffff6edfbf9febf9ff7bbf7dffeef9eff7dffbf6fef7efeaffbebd7e62fffebfddffffefffdff65efeffffdfffb7fdfffef7dff7ffeffff6f9bf47fdfdffefdfbfdfadebd774ffb9dedf5efeffffeffeffbbbff756ddafbdfefdbfefa9f7ff9effadeffdffe5dfd77ae7f7fffe5db6fbded7bff7fffe77ffdfff7d5ffffcfdfffbdffd7fefffbff7f7deffb7ffffafeeffdc7ffefb3bf6ffdb7ffbff3fffdffbf7f5fbfa97fffdbfefdfffffaef7fefffbffffbadf3febe7dfcffdffffffdfbffdffb2fffdfb7ffdfffbafffffef7f5b5bf7eeffdedebfdf7fd9ffffbdff7f73fffff7ffcbbfbdebabff7eeffd7be2f7ffffddfffdffe7bfffdbff3bfdffbffdedfd77feff6bfdff77ffffddffdffffdeddfffd63f9edefdffafdf7ffbf7bdfedff6ff7bdbfbd7efffddea3fefe7ffd6bfffff7f6bbdffefadd377f7f7fedfbffffdfff7d7efff7f6f5ffd7fffefb3ff7fdffa9fddfffb7fb3ff3faef7ffefadebf7febdbbd9ef7ffefbffeafced7f9f5fbfbdffdfe7f5bfbf7ffaf5dfffdffffbdfafbff7f9bdfb7fef7ef73bfcff7fbd774feffdfff7fffe7ebfbffd7bfbee3d1dff77efff9bff7fff7f6ffbdffe6ffffed7ffefdfeff9f7efdd7ffddffb7effffffbfaff7fdfef3daffdeffffecffdeffaf7d7ffffdbbedffb0ff6faffe9fdc7d3ffff7fffffffffeffbfff7ffffd71fff7fff4affffffff7ff6fcff0f7fbbbdbd5edfdbd7ff7fffd7f7ef6fdbffff73ffeffffdfffefffdf7f57a5f7fdfafdff6ffbdfbf9fffeeefdfb77fff7bfcdffb7a6ffdf7f7ffdf7fdfbb7aeffcbfbf7dffd7ef7bffffbfde7ffffafbfffffff7f8eff7efdf7fd6ffcedf9ffeff3df6fffffbfdff7efff7bffe7f9ffbbfdfff9fffef7bfdcff3de57fbff7deffbfff6bbfffefebf6ffdfff5fdefefdffffffffeefdfe6a5fddfbefffbbfff7bbdb5ffe73fff7b9fe7f6ffbbfeeffff7fffd6fbfeefb7ffffffff5fd7fbfffffcf6fdffff77fcff7fffffbef73fff7ffffd6fcebcf5f7efff92affdbff77effbf7ffb5dfe79dfeffdcff53dfffd9e3f7f7ffdf5efffefdffdfbfeffdaffebfefff79ff77fefb7fffbffff7f9d7da9d7b7d7f79d5ffdf7effff7fdffbd5fcb7ff7ef3f7effffbffffebbefededfff5eebd6f77ddffb7fffe7defed5b7f7ffd7ffbffbff6fffffbffdd7ffffbffbdffbffedeeef5ffeffbff775ff7bef5ebaffffbfffffedf7eff3fdbebfdddf73f6f56adf5ddffbfdefffff7fbffbdaffff3fff3fffffdfdfffbf7ffef39dfef7fff777fdef6f67bffff9dfff9fefffff7bffffb7ddfb7fffeffffbffdffb7fffbbdfff19f7feffbb3fff5fffff7efb77debf7fefffedeffeeed9fffbbf6ef7bebfff7fdbcff7fffb37fdbfffdffffefdfffb1bdffbffffdfbfbf2e6f7fffffeff7fffe37bbdeddffffafff7fdfe77fe6ddfffdffdfbbe5fbdbfffea7fffdcffbffffefffbcbff7fffbffb737feffb5fdf7dbffdff5ff7dfffadebfff7ffbfffbee7effeff9fdeffffdffbd57ffc7ffabfbfff5ed1ffff8b5bffef7fffeef7befffffbbffefdafff7ffdeffff3dffffffefffeffaf6feffdbfe7e9dff5efff7fdffffeffff7ffbcdfffffef8dffbefdffafdbffffbffcdafdf7e73ff6ffbf63ddefffb77ffeeff7ffb7eeeedeff75dd66bdffffffdeb9f77ffff3fefeefafff7ff66ffed7ffffffbbefd7fffbfddb7df5f1ffeffedfffff5fffffadfd7ffbe7fd3f77fafebf7efbd7cffffcfefddfefdffffff4fdefff7eef7bfcf7f7bffffeff7deebf5fdfbf9fff5df7d7dffbbffff9d7ffff7fdffdffcffefedff9fdebfff6f75e7ebbffbd7fdfb9fdffeefbf7ff79bd77ffbfff7ffffdfefbeffbffffffbfe7f7ffefcffe7af7bfebfffffef3efcf5efcef7ff2dde7ef3feebff57ffff2fecffdf9feffee7f7f7bfffebffbd63bf77dfbffd7fffbfd6ff6f5ffddffbef5ffbbe7dffe3dfbebffbfffbefffcefffbffe5bfdff7ff7f3fffffffbfff57bdfcf7eefffbfdfdfafff6effffbf77fffefcfff7ff7fbcbff1f9cfb7ffffff7bff9fffcdff7feeefff6bffddfb79ffffef7fcfff7ef5ffefe7fdffbffdf3fbf73fdffffdff2ffc7bfbf5fbbddfbffff7fef6d5f77fbefe7ffeaf4bfffdfefffdf7defdbf3dff7fdffffffabeefff9bf77efefd7fdfffc7ffff7efbdfff7fffff9fe36ceffad73ffffff3ff77ffff7defedcd7f7fbffdbbf7d9ffffefdefff7affafefafc7ffef7fff72f7debfebff7ffdb7dbfffdfd7ddbffb3bdfdbefb5fffff7d7bffed7fdfe6f7fefb6bdff7ff7f7ffeffffffeffebff7ff6aef9fedfbfff37ffdfbfc7fdee7fffb63fdefffbbcfb
#time theorem periodic_word_high : compositeMask 8500000 32768 seedsHigh=wordHigh := by decide +kernel
#print axioms periodic_word_high
end CubicPeriodicComposite
