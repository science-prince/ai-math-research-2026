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

set_option maxHeartbeats 320000
namespace CubicPhaseOwnerPools

structure Bucket (A : Type) where
  owners : List Nat
  keys : List A

def oneKey {A : Type} [BEq A] (rows : List (Nat×A)) (key : A) : Bucket A :=
  ⟨(rows.filter (fun p=>p.2==key)).map Prod.fst,[key]⟩

/-- Reuse the exact same key (modulus, seed, fuel) for every owner phase. -/
def dictionary {A : Type} [BEq A] (rows : List (Nat×A)) : List (Bucket A) :=
  (rows.map Prod.snd).eraseDups.map (oneKey rows)

def oneOwners {A : Type} (bs : List (Bucket A)) (es : List Nat) : Bucket A :=
  ⟨es,(bs.filter (fun b=>b.owners==es)).flatMap Bucket.keys⟩

/-- Accumulate keys with identical owner lists before expanding the phases. -/
def pools {A : Type} (bs : List (Bucket A)) : List (Bucket A) :=
  (bs.map Bucket.owners).eraseDups.map (oneOwners bs)

def present {A : Type} (bs : List (Bucket A)) (e : Nat) (x : A) : Prop :=
  ∃ b∈bs, e∈b.owners ∧ x∈b.keys

theorem dictionary_present {A : Type} [BEq A] [LawfulBEq A]
    (rows : List (Nat×A)) (e : Nat) (x : A) :
    present (dictionary rows) e x ↔ (e,x)∈rows := by
  constructor
  · intro H
    obtain ⟨b,hb,he,hx⟩ := H
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    change x∈[k] at hx
    have E : x=k := List.mem_singleton.mp hx
    subst k
    change e∈(rows.filter (fun p=>p.2==x)).map Prod.fst at he
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp he
    obtain ⟨hp,hpx⟩ := List.mem_filter.mp hp
    have hpx' := beq_iff_eq.mp hpx
    have eq : p=(e,x) := Prod.ext ep hpx'
    exact eq ▸ hp
  · intro hx
    have hkey : x∈(rows.map Prod.snd).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(e,x),hx,rfl⟩)
    refine ⟨oneKey rows x,List.mem_map.mpr ⟨x,hkey,rfl⟩,?_,by simp [oneKey]⟩
    exact List.mem_map.mpr ⟨(e,x),List.mem_filter.mpr ⟨hx,beq_self_eq_true x⟩,rfl⟩

theorem pools_present {A : Type} (bs : List (Bucket A)) (e : Nat) (x : A) :
    present (pools bs) e x ↔ present bs e x := by
  constructor
  · intro H
    obtain ⟨b,hb,he,hx⟩ := H
    obtain ⟨es,_,rfl⟩ := List.mem_map.mp hb
    change x∈(bs.filter (fun p=>p.owners==es)).flatMap Bucket.keys at hx
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hl,hh⟩ := List.mem_filter.mp hl
    have hh' := beq_iff_eq.mp hh
    change e∈es at he
    exact ⟨l,hl,by simpa only [hh'] using he,hx⟩
  · intro H
    obtain ⟨b,hb,he,hx⟩ := H
    have ho : b.owners∈(bs.map Bucket.owners).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
    refine ⟨oneOwners bs b.owners,List.mem_map.mpr ⟨b.owners,ho,rfl⟩,he,?_⟩
    exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,beq_self_eq_true _⟩,hx⟩

def orFold {A : Type} (xs : List A) (f : A→Nat) : Nat :=
  xs.foldr (fun x M => f x ||| M) 0

theorem orFold_bit {A : Type} (xs : List A) (f : A→Nat) (j : Nat) :
    (orFold xs f).testBit j=true ↔ ∃ a∈xs,(f a).testBit j=true := by
  induction xs with
  | nil => simp [orFold]
  | cons x xs ih =>
    change (f x ||| orFold xs f).testBit j=true ↔
       ∃ a∈x::xs,(f a).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true_iff,ih]
    constructor
    · rintro (h|⟨a,ha,h⟩)
      · exact ⟨x,List.mem_cons_self ..,h⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,h⟩
    · rintro ⟨a,ha,h⟩
      rcases List.mem_cons.mp ha with rfl|hm
      · exact Or.inl h
      · exact Or.inr ⟨a,hm,h⟩

def committedMask {A : Type} (f : A→Nat) (rows : List (Nat×A)) (e : Nat) : Nat :=
  orFold (rows.filter (fun p=>p.1==e)) (fun p=>f p.2)

/-- Materialize each bucket's combined word before expanding its owners. -/
def groupedWords {A : Type} (f : A→Nat) (bs : List (Bucket A)) : List (List Nat×Nat) :=
  bs.map (fun b=>(b.owners,orFold b.keys f))

def rowWord (ws : List (List Nat×Nat)) (e : Nat) : Nat :=
  orFold (ws.filter (fun w=>w.1.contains e)) Prod.snd

theorem committed_bit {A : Type} (f : A→Nat) (rows : List (Nat×A)) (e j : Nat) :
    (committedMask f rows e).testBit j=true ↔
      ∃ x, (e,x)∈rows ∧ (f x).testBit j=true := by
  unfold committedMask
  rw [orFold_bit]
  constructor
  · rintro ⟨⟨q,x⟩,hm,ht⟩
    obtain ⟨h,qeq⟩ := List.mem_filter.mp hm
    have z : q=e := beq_iff_eq.mp qeq
    exact ⟨x,z ▸ h,ht⟩
  · rintro ⟨x,hx,ht⟩
    exact ⟨(e,x),List.mem_filter.mpr ⟨hx,beq_self_eq_true _⟩,ht⟩

theorem rowWord_bit {A : Type} (f : A→Nat) (bs : List (Bucket A)) (e j : Nat) :
    (rowWord (groupedWords f bs) e).testBit j=true ↔
      ∃ x, present bs e x ∧ (f x).testBit j=true := by
  unfold rowWord
  rw [orFold_bit]
  constructor
  · rintro ⟨w,hw,ht⟩
    obtain ⟨hh,he⟩ := List.mem_filter.mp hw
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    obtain ⟨x,hx,ht⟩ := (orFold_bit b.keys f j).mp ht
    exact ⟨x,⟨b,hb,List.contains_iff_mem.mp he,hx⟩,ht⟩
  · rintro ⟨x,⟨b,hb,he,hx⟩,ht⟩
    refine ⟨(b.owners,orFold b.keys f),List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact List.mem_map.mpr ⟨b,hb,rfl⟩
    · exact List.contains_iff_mem.mpr he
    · exact (orFold_bit b.keys f j).mpr ⟨x,hx,ht⟩

private theorem bool_eq_of_one (a b : Bool) (h : a=true↔b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem exact_pooled_word {A : Type} [BEq A] [LawfulBEq A]
    (f : A→Nat) (rows : List (Nat×A)) (e : Nat) :
    rowWord (groupedWords f (pools (dictionary rows))) e = committedMask f rows e := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_eq_of_one
  rw [rowWord_bit,committed_bit]
  simp only [pools_present,dictionary_present]

def exampleRows : List (Nat×Nat) :=
  [(0,2),(1,2),(2,5),(0,5),(1,5),(0,7),(1,7),(2,0),(2,5)]

theorem concrete_duplicate_case :
    let words := groupedWords (fun j=>1<<<j) (pools (dictionary exampleRows))
    rowWord words 0=164 ∧ rowWord words 1=164 ∧ rowWord words 2=33 ∧ rowWord words 3=0 := by
  decide +kernel

#print axioms dictionary_present
#print axioms pools_present
#print axioms orFold_bit
#print axioms committed_bit
#print axioms rowWord_bit
#print axioms exact_pooled_word
#print axioms concrete_duplicate_case
end CubicPhaseOwnerPools


/- Integration draft, not run. Use the mechanically corrected owner-pool
   source under the CubicPhaseOwnerPools module name only after a strict pass. -/
namespace CubicPhaseCosetPoolAdapter
open CubicPhaseTile CubicPhaseCoset CubicPhaseOwnerPools

abbrev Key := Nat×Nat×Nat

def transportKey (r : Row) (e : Nat) : Key := (r.ell,r.fuel,project e r)
def evalKey (J w : Nat) (k : Key) : Nat := shifted k.1 k.2.2 k.2.1 J w
def rowEntries (es : List Nat) (r : Row) : List (Nat×Key) :=
  (es.filter (fun e=>decide (project e r≠0))).map (fun e=>(e,transportKey r e))
def entries (es : List Nat) (rs : List Row) : List (Nat×Key) :=
  rs.flatMap (rowEntries es)

theorem entry_spec (es : List Nat) (rs : List Row) (e : Nat) (k : Key) :
    (e,k)∈entries es rs ↔
     ∃ r∈rs, e∈es ∧ project e r≠0 ∧ transportKey r e=k := by
  constructor
  · intro H
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp H
    obtain ⟨a,ha,Ep⟩ := List.mem_map.mp hx
    have ha0 : a=e := congrArg Prod.fst Ep
    subst a
    have hl := List.mem_filter.mp ha
    exact ⟨r,hr,hl.1,of_decide_eq_true hl.2,congrArg Prod.snd Ep⟩
  · rintro ⟨r,hr,he,hn,rfl⟩
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
       ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hn⟩,rfl⟩⟩

def pooledTable (J w : Nat) (es : List Nat) (rs : List Row) : List (List Nat×Nat) :=
  groupedWords (evalKey J w) (pools (dictionary (entries es rs)))

theorem pooled_mask_exact (J w e : Nat) (es : List Nat) (rs : List Row)
    (he : e∈es) :
    rowWord (pooledTable J w es rs) e=allMask J w e rs := by
  unfold pooledTable
  rw [exact_pooled_word]
  apply Nat.eq_of_testBit_eq
  intro j
  have bitEq : (allMask J w e rs).testBit j=true ↔
      ∃ r∈rs,(rowMask J w e r).testBit j=true := by
    change (orFold rs (rowMask J w e)).testBit j=true ↔ _
    exact orFold_bit rs (rowMask J w e) j
  suffices H : (committedMask (evalKey J w) (entries es rs) e).testBit j=true ↔
      (allMask J w e rs).testBit j=true by
    generalize l : (committedMask (evalKey J w) (entries es rs) e).testBit j = b at H ⊢
    generalize r : (allMask J w e rs).testBit j = c at H ⊢
    cases b <;> cases c <;> simp_all
  rw [committed_bit,bitEq]
  constructor
  · rintro ⟨k,hk,hbit⟩
    obtain ⟨r,hr,_,_,rfl⟩ := (entry_spec es rs e k).mp hk
    exact ⟨r,hr,hbit⟩
  · rintro ⟨r,hr,hbit⟩
    have hz : project e r≠0 := by
      intro h
      unfold rowMask at hbit
      rw [shifted_spec,h] at hbit
      simp at hbit
    exact ⟨transportKey r e,(entry_spec es rs e _).mpr ⟨r,hr,he,hz,rfl⟩,hbit⟩

theorem pooled_mask_sound (D p m J w e j : Nat)
    (es : List Nat) (rs : List Row) (he : e∈es)
    (ok : good D rs=true) (phase : m%D=e)
    (hbit : (rowWord (pooledTable J w es rs) e).testBit j=true) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  rw [pooled_mask_exact J w e es rs he] at hbit
  exact table_sound D p m J w e j rs ok phase hbit

#print axioms entry_spec
#print axioms pooled_mask_exact
#print axioms pooled_mask_sound
end CubicPhaseCosetPoolAdapter
