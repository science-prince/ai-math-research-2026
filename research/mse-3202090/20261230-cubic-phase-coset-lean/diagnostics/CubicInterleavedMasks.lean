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


namespace CubicInterleavedArithmetic

def index (lane tag : Nat) := 64*lane+tag

theorem index_tag (j i : Nat) (hi : i<64) : index j i%64=i := by
  unfold index
  rw [Nat.add_comm (64*j) i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem index_lane (j i : Nat) (hi : i<64) : index j i/64=j := by
  unfold index
  rw [Nat.add_comm (64*j) i,Nat.add_mul_div_left i j (by decide : 0<64),
    Nat.div_eq_of_lt hi,Nat.zero_add]

theorem index_inj (a b i k : Nat) (hi : i<64) (hk : k<64)
    (h : index a i=index b k) : a=b ∧ i=k := by
  have h1 := congrArg (fun n : Nat => n/64) h
  have h2 := congrArg (fun n : Nat => n%64) h
  rw [index_lane a i hi,index_lane b k hk] at h1
  rw [index_tag a i hi,index_tag b k hk] at h2
  exact ⟨h1,h2⟩

theorem packed_period (J j i ell : Nat) (hi : i<64) :
    (64*J+index j i)%(64*ell)=index ((J+j)%ell) i := by
  have form : 64*J+index j i=index (J+j) i := by unfold index; omega
  rw [form,Nat.mod_mul,index_tag _ _ hi,index_lane _ _ hi]
  exact Nat.add_comm _ _

def phaseAt (tag : Nat) := 6*(tag/2)+(2+2*(tag%2))
def phaseTag (e : Nat) := 2*(e/6)+(e%6)/4

theorem phaseAt_range (i : Nat) (hi : i<40) :
    phaseAt i<120 ∧ (phaseAt i%6=2∨phaseAt i%6=4) := by
  unfold phaseAt
  omega

theorem encode_decode (e : Nat) (he : e<120) (hr : e%6=2∨e%6=4) :
    phaseTag e<40 ∧ phaseAt (phaseTag e)=e := by
  unfold phaseAt phaseTag
  omega

theorem decode_encode (i : Nat) (_hi : i<40) : phaseTag (phaseAt i)=i := by
  unfold phaseAt phaseTag
  omega

theorem index_below (j i w : Nat) (hj : j<w) (hi : i<64) : index j i<64*w := by
  unfold index
  omega

theorem packed_example :
    (64*12813429+index 34 5)%(64*19)=index ((12813429+34)%19) 5 := by decide +kernel

#print axioms index_tag
#print axioms index_lane
#print axioms index_inj
#print axioms packed_period
#print axioms phaseAt_range
#print axioms encode_decode
#print axioms decode_encode
#print axioms index_below
#print axioms packed_example
end CubicInterleavedArithmetic


namespace CubicInterleavedMasks
open CubicPhaseTile CubicInitPhaseRows CubicInterleavedArithmetic

structure TaggedWitness where
  lane : Nat
  tag : Nat
  lifts : Nat

structure ModRow where
  ell : Nat
  fuel : Nat
  xs : List TaggedWitness

def indexedSeed (r : ModRow) : Nat :=
  bitsOf id ((r.xs.filter (fun a=>decide (a.tag<64))).map (fun a=>index a.lane a.tag))

def scalar (r : ModRow) (i : Nat) : PhaseRow :=
  ⟨phaseAt i,r.ell,r.fuel,((r.xs.filter (fun a=>a.tag==i)).map (fun a=>(a.lane,a.lifts)))⟩

theorem seed_bit_eq (r : ModRow) (j i : Nat) (hi : i<64) :
    (indexedSeed r).testBit (index j i)=(rowSeed (scalar r i)).testBit j := by
  apply Bool.eq_iff_iff.mpr
  unfold indexedSeed rowSeed scalar
  simp only [List.map_map,Function.comp_def,bits_spec]
  constructor
  · rintro ⟨c,cm,ce⟩
    obtain ⟨a,am,ae⟩ := List.mem_map.mp cm
    obtain ⟨ax,ab⟩ := List.mem_filter.mp am
    have hf : a.tag<64 := of_decide_eq_true ab
    have ⟨h1,h2⟩ := index_inj a.lane j a.tag i hf hi (ae.trans ce)
    exact ⟨a.lane,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ax,beq_iff_eq.mpr h2⟩,rfl⟩,h1⟩
  · rintro ⟨c,cm,ce⟩
    obtain ⟨a,am,ae⟩ := List.mem_map.mp cm
    obtain ⟨ax,ab⟩ := List.mem_filter.mp am
    have h2 : a.tag=i := beq_iff_eq.mp ab
    have hf : a.tag<64 := h2.symm ▸ hi
    exact ⟨index a.lane a.tag,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ax,decide_eq_true hf⟩,rfl⟩,
      by
        change index a.lane a.tag=index j i
        have cj : c=j := ce
        rw [ae,cj,h2]⟩

def packedOne (J w : Nat) (r : ModRow) : Nat :=
    shifted (64*r.ell) (indexedSeed r) r.fuel (64*J) (64*w)

theorem packed_one_bit_eq (J w j i : Nat) (r : ModRow) (hi : i<64) :
    (packedOne J w r).testBit (index j i)=(rowMask J w (scalar r i)).testBit j := by
  have shiftedStart : (64*J)%(64*r.ell)=64*(J%r.ell) := by
    simpa [index] using packed_period J 0 0 r.ell (by decide)
  have fits : 64*(J%r.ell)+index j i < (64*r.ell)*2^r.fuel ↔
    J%r.ell+j<r.ell*2^r.fuel := by
    rw [Nat.mul_assoc]
    unfold index
    omega
  have clip : index j i<64*w ↔ j<w := by unfold index; omega
  change (shifted (64*r.ell) (indexedSeed r) r.fuel (64*J) (64*w)).testBit (index j i)=
    (shifted r.ell (rowSeed (scalar r i)) r.fuel J w).testBit j
  rw [shifted_spec,shifted_spec,shiftedStart,packed_period J j i r.ell hi,
    seed_bit_eq r ((J+j)%r.ell) i hi]
  simp only [fits,clip]

def packedBad (J w : Nat) (rs : List ModRow) : Nat :=
  rs.foldr (fun r bits=>packedOne J w r ||| bits) 0

theorem packed_exact (J w j i : Nat) (rs : List ModRow) (hi : i<64) :
    (packedBad J w rs).testBit (index j i)=
      (badMask J w (phaseAt i) (rs.map (fun r=>scalar r i))).testBit j := by
  induction rs with
  | nil => simp [packedBad,badMask]
  | cons r rs ih =>
      change (packedOne J w r ||| packedBad J w rs).testBit (index j i)=
        (if (scalar r i).e=phaseAt i
          then rowMask J w (scalar r i) ||| badMask J w (phaseAt i) (rs.map (fun r=>scalar r i))
          else badMask J w (phaseAt i) (rs.map (fun r=>scalar r i))).testBit j
      have he : (scalar r i).e=phaseAt i := by rfl
      rw [if_pos he,Nat.testBit_or,Nat.testBit_or,packed_one_bit_eq J w j i r hi,ih]

theorem packed_bad_sound (p m J w j i : Nat) (rs : List ModRow)
    (hi : i<64) (he : phaseAt i=m%120)
    (hgood : tableGood 120 (rs.map (fun r=>scalar r i))=true)
    (hit : (packedBad J w rs).testBit (index j i)=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  rw [packed_exact J w j i rs hi,he] at hit
  exact table_sound p m 120 J w j _ hgood hit

#print axioms seed_bit_eq
#print axioms packed_one_bit_eq
#print axioms packed_exact
#print axioms packed_bad_sound
end CubicInterleavedMasks
