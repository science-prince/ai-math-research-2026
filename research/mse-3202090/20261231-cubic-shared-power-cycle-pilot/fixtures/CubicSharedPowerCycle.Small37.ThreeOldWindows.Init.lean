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

namespace CubicInitCachedImage
open CubicInitSharedPhase CubicInitPhaseRows

def subtractMod (a b l : Nat) : Nat := (a%l+l-b%l)%l

theorem subtractMod_add (a b l : Nat) (hl : 0<l) :
    (subtractMod a b l+b)%l=a%l := by
  unfold subtractMod
  rw [Nat.mod_add_mod, ←Nat.add_mod_mod]
  have h : b%l ≤ a%l+l := by
    have := Nat.mod_lt b hl
    omega
  rw [Nat.sub_add_cancel h, Nat.add_mod_right,Nat.mod_mod]

theorem subtractMod_add_aux (a b c l : Nat) (hl : 0<l) :
    (subtractMod a b l+(b+c))%l=(a+c)%l := by
  rw [←Nat.add_assoc, ←Nat.mod_add_mod, subtractMod_add a b l hl, Nat.mod_add_mod]

theorem add_cancel_lt (a b c l : Nat) (ha : a<l) (hb : b<l)
    (h : (a+c)%l=(b+c)%l) : a=b := by
  have ht : (a+c%l)%l=(b+c%l)%l := by simpa only [Nat.add_mod_mod] using h
  have ht2 := congrArg (fun n : Nat => (n+(l-c%l))%l) ht
  have he : c%l+(l-c%l)=l := by
    have hc : c%l≤l := Nat.le_of_lt (Nat.mod_lt c (Nat.zero_lt_of_lt ha))
    omega
  simp only [Nat.mod_add_mod,Nat.add_assoc,he,Nat.add_mod_right] at ht2
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using ht2

theorem subtractMod_cross (a b c d l : Nat) (hl : 0<l) :
    subtractMod a b l=subtractMod c d l ↔ (a+d)%l=(c+b)%l := by
  constructor
  · intro e
    rw [←subtractMod_add_aux a b d l hl, ←subtractMod_add_aux c d b l hl,e,Nat.add_comm b d]
  · intro e
    apply add_cancel_lt _ _ (b+d) l (Nat.mod_lt _ hl) (Nat.mod_lt _ hl)
    calc
      _ = (a+d)%l := subtractMod_add_aux a b d l hl
      _ = (c+b)%l := e
      _ = (subtractMod c d l+(d+b))%l := (subtractMod_add_aux c d b l hl).symm
      _ = _ := congrArg (fun x : Nat => (subtractMod c d l+x)%l) (Nat.add_comm d b)


end CubicInitCachedImage

namespace CubicForbiddenPeriod
open CubicInitSharedPhase CubicInitCachedImage CubicPhaseCoset

/-- A period is ready for a list of claimed forbidden target residues
    if no actual cubic residue is on that list. The list need not be complete. -/
def ready (ell : Nat) (marks : List Nat) : Bool :=
  decide (1<ell) && (List.range ell).all
    (fun a => !(marks.contains (subtractMod (a^3) a ell)))

theorem marked_pass_false (q ell m : Nat) (marks : List Nat)
    (checked : ready ell marks=true)
    (marked : marks.contains (subtractMod (dpow q ell m) q ell)=true) :
    pass q ell m=false := by
  cases pc : pass q ell m with
  | false => rfl
  | true =>
    have ⟨hl,tests⟩ := Bool.and_eq_true_iff.mp checked
    have ellpos : 0<ell := by
      have : 1<ell := of_decide_eq_true hl
      omega
    change (List.range ell).any (fun a =>
      decide ((a^3+q%ell)%ell=(dpow q ell m+a)%ell))=true at pc
    obtain ⟨a,ha,hm⟩ := List.any_eq_true.mp pc
    have match0 : (a^3+q%ell)%ell=(dpow q ell m+a)%ell := of_decide_eq_true hm
    have match1 : (a^3+q)%ell=(dpow q ell m+a)%ell := by
      rwa [Nat.add_mod_mod] at match0
    have eq := (subtractMod_cross (a^3) a (dpow q ell m) q ell ellpos).mpr match1
    have hfalse := (List.all_eq_true.mp tests) a ha
    have htrue : marks.contains (subtractMod (a^3) a ell)=true := by
      rw [eq]
      exact marked
    have impossible : (!true : Bool)=true := by simpa only [htrue] using hfalse
    exact False.elim ((by decide : (!true : Bool)≠true) impossible)

def claimCheck (D ell : Nat) (marks : List Nat) (c : Claim) : Bool :=
  (decide ((0<c.d ∧ c.d∣D ∧ c.e0<c.d) ∧ 0<c.lifts) &&
    (dpow (25+24*c.lane) ell (c.d*c.lifts)==1)) &&
  (List.range c.lifts).all (fun j =>
    marks.contains (subtractMod (dpow (25+24*c.lane) ell (c.e0+c.d*j)) (25+24*c.lane) ell))

theorem checked_claim_valid (D ell : Nat) (marks : List Nat) (c : Claim)
    (checked : ready ell marks=true) (claimOK : claimCheck D ell marks c=true) :
    valid D ell c=true := by
  obtain ⟨propsAndPower,tails⟩ := Bool.and_eq_true_iff.mp claimOK
  obtain ⟨props,period⟩ := Bool.and_eq_true_iff.mp propsAndPower
  have hc : (0<c.d ∧ c.d∣D ∧ c.e0<c.d) ∧ 0<c.lifts := of_decide_eq_true props
  have hl : 1<ell := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  unfold valid
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc.1,?_⟩
  unfold witnessOK
  refine Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl,hc.2,Nat.one_dvd _⟩,period⟩,?_⟩
  apply List.all_eq_true.mpr
  intro j hj
  have hj' : j∈List.range c.lifts := by simpa only [Nat.div_one] using hj
  have hmark := (List.all_eq_true.mp tails) j hj'
  have hpass := marked_pass_false (25+24*c.lane) ell (c.e0+c.d*j) marks checked hmark
  simp only [goodLift,Nat.one_mul,Nat.zero_add,hpass] <;> decide

def packedRowCheck (D : Nat) (marks : List Nat) (r : Row) : Bool :=
  r.claims.all (claimCheck D r.ell marks)

theorem packed_row_good (D : Nat) (marks : List Nat) (r : Row)
    (readyOnce : ready r.ell marks=true) (packOK : packedRowCheck D marks r=true) :
    rowGood D r=true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact checked_claim_valid D r.ell marks c readyOnce ((List.all_eq_true.mp packOK) c hc)

end CubicForbiddenPeriod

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

end CubicPhaseRefined

namespace CubicForbiddenBatch
open CubicPhaseCoset CubicForbiddenPeriod CubicPhaseRefined

/-- All local cosets with the same lane and period reuse the same record. -/
structure ClaimGroup where
  lane : Nat
  d : Nat
  lifts : Nat
  residues : List Nat

def ClaimGroup.expand (g : ClaimGroup) : List Claim :=
  g.residues.map (fun e0 => ⟨g.lane,g.d,e0,g.lifts⟩)

structure PeriodPack where
  ell : Nat
  marks : List Nat
  groups : List ClaimGroup

def claims (v : PeriodPack) : List Claim :=
  v.groups.flatMap ClaimGroup.expand

/-- Verify each period's sparse mark list once. Independently validate
    every claim at the smallest master modulus it needs, its own d. -/
def verify (v : PeriodPack) : Bool :=
  ready v.ell v.marks && (claims v).all (fun c => claimCheck c.d v.ell v.marks c)

structure CheckedPeriod where
  raw : PeriodPack
  accepted : verify raw=true

theorem valid_of_master_dvd (D E ell : Nat) (c : Claim)
    (hp : E∣D) (hv : valid E ell c=true) : valid D ell c=true := by
  have ⟨props,witness⟩ := Bool.and_eq_true_iff.mp hv
  have h : 0<c.d ∧ c.d∣E ∧ c.e0<c.d := of_decide_eq_true props
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨h.1,Nat.dvd_trans h.2.1 hp,h.2.2⟩,witness⟩

def toRow (D : Nat) (fuel : Nat→Nat) (v : CheckedPeriod) : Row :=
  ⟨v.raw.ell,fuel v.raw.ell,(claims v.raw).filter (fun c => decide (c.d∣D))⟩

theorem projected_row_ready (D : Nat) (fuel : Nat→Nat) (v : CheckedPeriod) :
    rowGood D (toRow D fuel v)=true := by
  have ⟨readyOnce,hcs⟩ := Bool.and_eq_true_iff.mp v.accepted
  apply List.all_eq_true.mpr
  intro c mc
  change c∈(claims v.raw).filter (fun c => decide (c.d∣D)) at mc
  have ⟨mem,hd⟩ := List.mem_filter.mp mc
  exact valid_of_master_dvd D c.d v.raw.ell c (of_decide_eq_true hd)
    (checked_claim_valid c.d v.raw.ell v.raw.marks c readyOnce ((List.all_eq_true.mp hcs) c mem))

def projected (D : Nat) (fuel : Nat→Nat) (vs : List CheckedPeriod) : List Row :=
  vs.map (toRow D fuel)

theorem projected_table_ready (D : Nat) (fuel : Nat→Nat) (vs : List CheckedPeriod) :
    good D (projected D fuel vs)=true := by
  apply List.all_eq_true.mpr
  intro row h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact projected_row_ready D fuel v

end CubicForbiddenBatch

namespace CubicForbiddenGroupGuard
open CubicInitSharedPhase CubicInitCachedImage CubicPhaseCoset CubicForbiddenPeriod CubicForbiddenBatch

def periodGuard (ell : Nat) (g : ClaimGroup) : Bool :=
  decide (0<g.d ∧ 0<g.lifts) && (dpow (25+24*g.lane) ell (g.d*g.lifts)==1)

def residueGuard (ell : Nat) (marks : List Nat) (g : ClaimGroup) (e : Nat) : Bool :=
  decide (e<g.d) &&
    (List.range g.lifts).all (fun j =>
      marks.contains (subtractMod (dpow (25+24*g.lane) ell (e+g.d*j)) (25+24*g.lane) ell))

def guardedGroup (ell : Nat) (marks : List Nat) (g : ClaimGroup) : Bool :=
  g.residues.isEmpty || (periodGuard ell g && g.residues.all (residueGuard ell marks g))

theorem split_claim (ell : Nat) (marks : List Nat) (g : ClaimGroup) (e : Nat) :
    claimCheck g.d ell marks ⟨g.lane,g.d,e,g.lifts⟩ =
      (periodGuard ell g && residueGuard ell marks g e) := by
  rw [Bool.eq_iff_iff]
  simp [claimCheck,periodGuard,residueGuard,Bool.and_eq_true_iff,Nat.dvd_refl,
    and_assoc,and_comm,and_left_comm]

theorem all_with_shared_guard {α : Type} (b : Bool) (f : α→Bool) (xs : List α) :
    xs.all (fun a=>b && f a) = (xs.isEmpty || (b && xs.all f)) := by
  cases b <;> cases xs <;> rfl

theorem group_eq_expanded (ell : Nat) (marks : List Nat) (g : ClaimGroup) :
    guardedGroup ell marks g =
      g.expand.all (fun c => claimCheck c.d ell marks c) := by
  unfold guardedGroup ClaimGroup.expand
  rw [←all_with_shared_guard,List.all_map]
  apply List.all_congr rfl
  intro e
  exact (split_claim ell marks g e).symm

def directClauses (v : PeriodPack) : Bool :=
  (claims v).all (fun c => claimCheck c.d v.ell v.marks c)

def groupedClauses (v : PeriodPack) : Bool :=
  v.groups.all (guardedGroup v.ell v.marks)

theorem grouped_clauses_eq (v : PeriodPack) : groupedClauses v=directClauses v := by
  unfold groupedClauses directClauses claims
  rw [List.all_flatMap]
  apply List.all_congr rfl
  exact group_eq_expanded v.ell v.marks

def verifyGroup (v : PeriodPack) : Bool := ready v.ell v.marks && groupedClauses v

theorem verify_group_eq (v : PeriodPack) : verifyGroup v=verify v := by
  unfold verifyGroup verify
  rw [grouped_clauses_eq] <;> rfl

def packSmall : PeriodPack := ⟨37,[2,4,11,15,16,18,19,21,22,26,33,35],[
 ⟨0,18,1,[14,16]⟩,
 ⟨1,9,1,[2,4,8]⟩,
 ⟨2,2,1,[0]⟩,
 ⟨3,12,1,[10]⟩,
 ⟨4,3,1,[2]⟩,
 ⟨5,9,1,[5,8]⟩,
 ⟨7,12,1,[2,4,8]⟩,
 ⟨8,36,1,[8,10,14,16,26]⟩,
 ⟨9,12,3,[10]⟩,
 ⟨9,36,1,[10,14,22,28,34]⟩,
 ⟨11,18,1,[2,14,16]⟩,
 ⟨12,36,1,[8,10,34]⟩,
 ⟨14,18,1,[2,4,10]⟩,
 ⟨15,36,1,[14,20,26,32]⟩,
 ⟨16,36,1,[2,22,34]⟩,
 ⟨17,3,1,[2]⟩,
 ⟨18,36,1,[4,8,26]⟩,
 ⟨20,36,1,[8,22,26]⟩,
 ⟨21,6,1,[4]⟩,
 ⟨22,36,1,[4,16,20]⟩,
 ⟨23,36,1,[2,8,14,32]⟩,
 ⟨24,9,1,[2]⟩,
 ⟨25,9,1,[5,7]⟩,
 ⟨26,36,1,[16,26,28]⟩,
 ⟨27,9,1,[4,5]⟩,
 ⟨29,12,3,[4]⟩,
 ⟨29,36,1,[4,10,16,28,32]⟩,
 ⟨30,36,1,[8,26,28,32,34]⟩,
 ⟨31,12,1,[2,8,10]⟩,
 ⟨32,9,1,[2,7]⟩,
 ⟨33,18,1,[4]⟩,
 ⟨35,12,1,[4]⟩]⟩

def packWide : PeriodPack := ⟨1873,[2,9,10,19,27,36,39,40,48,52,55,65,83,92,98,99,121,128,133,141,142,143,145,147,158,161,162,177,179,181,182,187,192,194,197,209,215,218,223,229,242,243,250,254,260,263,265,266,272,274,284,302,306,307,308,310,314,326,327,329,330,331,337,343,348,356,363,369,370,374,376,378,380,385,387,391,393,401,408,412,416,420,422,431,435,436,440,442,447,450,453,456,461,469,472,479,481,484,489,490,513,516,532,535,543,548,550,560,561,563,567,568,569,570,578,580,583,586,588,592,596,597,598,602,606,614,619,623,626,629,636,641,642,651,653,655,664,672,675,679,680,682,685,686,695,706,711,712,713,714,721,722,726,727,728,729,731,732,744,746,754,756,763,773,776,783,794,797,802,803,811,816,821,824,826,827,829,831,832,833,838,839,843,847,851,868,871,873,876,879,888,891,894,896,908,917,918,923,934,939,950,955,956,965,977,979,982,985,994,997,1000,1002,1005,1022,1026,1030,1034,1035,1040,1041,1042,1044,1046,1047,1049,1052,1057,1062,1070,1071,1076,1079,1090,1097,1100,1110,1117,1119,1127,1129,1141,1142,1144,1145,1146,1147,1151,1152,1159,1160,1161,1162,1167,1178,1187,1188,1191,1193,1194,1198,1201,1205,1209,1218,1220,1222,1231,1237,1244,1247,1250,1253,1254,1259,1267,1271,1275,1276,1277,1281,1285,1287,1290,1293,1295,1303,1304,1305,1306,1310,1312,1313,1323,1325,1330,1338,1341,1357,1360,1383,1384,1389,1392,1394,1401,1404,1412,1417,1420,1423,1426,1431,1433,1437,1438,1442,1451,1453,1457,1461,1465,1472,1480,1482,1486,1488,1493,1495,1497,1499,1503,1504,1510,1517,1525,1530,1536,1542,1543,1544,1546,1547,1559,1563,1565,1566,1567,1571,1589,1599,1601,1607,1608,1610,1613,1619,1623,1630,1631,1644,1650,1655,1658,1664,1676,1679,1681,1686,1691,1692,1694,1696,1711,1712,1715,1726,1728,1730,1731,1732,1740,1745,1752,1774,1775,1781,1790,1808,1818,1821,1825,1833,1834,1837,1846,1854,1863,1864],[
 ⟨7,72,2,[40,52]⟩,
 ⟨37,72,2,[2,46]⟩,
 ⟨50,72,1,[2,4,14,20,28,32,34,68]⟩,
 ⟨75,72,1,[2,8,20,26,28,58,64]⟩,
 ⟨79,72,1,[22,28,38,44,56,62,64]⟩,
 ⟨104,72,1,[32,38,40,50,56,64,68,70]⟩,
 ⟨117,72,2,[2,46]⟩,
 ⟨147,72,2,[40,52]⟩,
 ⟨155,2,1,[0]⟩,
 ⟨172,72,2,[64]⟩,
 ⟨173,36,1,[22,28,32,34]⟩,
 ⟨188,72,2,[10,14,46,68]⟩,
 ⟨216,24,1,[10]⟩,
 ⟨245,18,1,[4,8,14,16]⟩,
 ⟨247,18,1,[8,10,14,16]⟩,
 ⟨275,36,1,[14,22,26,34]⟩,
 ⟨278,12,3,[4]⟩,
 ⟨278,36,1,[2,4,10,16,28]⟩,
 ⟨279,72,2,[58]⟩,
 ⟨291,24,2,[16]⟩,
 ⟨302,8,1,[4,6]⟩,
 ⟨305,24,3,[4,16]⟩,
 ⟨305,72,1,[4,16,26,28,40,50,52,58,62,64]⟩,
 ⟨307,72,1,[2,4,8,10,20,32,38,40,44]⟩,
 ⟨326,24,2,[2,8,14]⟩,
 ⟨351,72,2,[16,22,44,62]⟩,
 ⟨360,24,3,[14]⟩,
 ⟨360,72,1,[10,14,32,38,44,50,62,68]⟩,
 ⟨368,24,2,[2,16]⟩,
 ⟨371,36,1,[16,22,26]⟩,
 ⟨379,72,2,[16,20,44,58]⟩,
 ⟨390,72,2,[2,28,32,44,64]⟩,
 ⟨408,72,2,[44,68]⟩,
 ⟨423,72,2,[28,62,70]⟩,
 ⟨424,24,1,[2,4,8,20,22]⟩,
 ⟨460,72,2,[56]⟩,
 ⟨476,72,1,[2,8,34,52,64,70]⟩,
 ⟨485,72,2,[8,50]⟩,
 ⟨498,72,1,[34,40,46,50,52,62]⟩,
 ⟨499,18,1,[2,8,16]⟩,
 ⟨515,36,1,[8,16,32]⟩,
 ⟨534,72,2,[10,56]⟩,
 ⟨550,3,1,[2]⟩,
 ⟨565,72,2,[32,50,52,58]⟩,
 ⟨611,72,1,[2,14,16,28,50,52,56,58,62,68,70]⟩,
 ⟨617,8,2,[4]⟩,
 ⟨629,72,2,[4,22,50]⟩,
 ⟨635,72,2,[14]⟩,
 ⟨639,8,2,[0,2]⟩,
 ⟨649,24,1,[2,4,8]⟩,
 ⟨660,72,2,[20,38,58,64]⟩,
 ⟨667,9,1,[2,5]⟩,
 ⟨682,72,2,[20,38]⟩,
 ⟨716,36,1,[14,16,28]⟩,
 ⟨718,72,1,[8,16,26,28,34,46,50,58]⟩,
 ⟨727,18,1,[4,10]⟩,
 ⟨745,72,1,[32,38,44,46,56]⟩,
 ⟨781,72,1,[2,8,14,16]⟩,
 ⟨791,72,2,[4,8,20,26]⟩,
 ⟨831,72,2,[28,46]⟩,
 ⟨877,12,1,[8]⟩,
 ⟨891,72,2,[22]⟩,
 ⟨897,9,1,[4,5]⟩,
 ⟨931,72,2,[14,20,32,52,64]⟩,
 ⟨934,72,2,[22]⟩,
 ⟨939,24,1,[14,22]⟩,
 ⟨949,8,1,[2,4,6]⟩,
 ⟨984,72,2,[16,56,64,68]⟩,
 ⟨1002,24,2,[4,16,20]⟩,
 ⟨1010,24,3,[16,20]⟩,
 ⟨1010,72,1,[10,16,20,22,32,34,40,44,46,62,64,68]⟩,
 ⟨1017,24,3,[4,8]⟩,
 ⟨1017,72,1,[4,8,10,26,28,32,46,52,56,58,68,70]⟩,
 ⟨1025,24,2,[4,16,20]⟩,
 ⟨1043,72,2,[16,56,64,68]⟩,
 ⟨1078,8,1,[0,2,6]⟩,
 ⟨1088,24,1,[2,10]⟩,
 ⟨1093,72,2,[22]⟩,
 ⟨1096,72,2,[14,20,32,52,64]⟩,
 ⟨1130,18,1,[2,8,10]⟩,
 ⟨1136,72,2,[22]⟩,
 ⟨1150,12,1,[2]⟩,
 ⟨1196,72,2,[28,46]⟩,
 ⟨1236,72,2,[4,8,20,26]⟩,
 ⟨1246,72,1,[38,44,50,52]⟩,
 ⟨1282,72,1,[2,8,10,20,68]⟩,
 ⟨1300,9,1,[2,5,7]⟩,
 ⟨1309,72,1,[10,14,22,44,52,62,64,70]⟩,
 ⟨1311,36,1,[10,32,34]⟩,
 ⟨1345,72,2,[20,38]⟩,
 ⟨1360,18,1,[4]⟩,
 ⟨1367,72,2,[20,38,58,64]⟩,
 ⟨1378,24,1,[14,16,20]⟩,
 ⟨1388,8,2,[0,2]⟩,
 ⟨1392,72,2,[14]⟩,
 ⟨1398,72,2,[4,22,50]⟩,
 ⟨1410,8,2,[4]⟩,
 ⟨1416,72,1,[14,16,20,22,26,32,34,38,50,52,64]⟩,
 ⟨1462,72,2,[32,50,52,58]⟩,
 ⟨1493,72,2,[10,56]⟩,
 ⟨1512,36,1,[14,26,34]⟩,
 ⟨1528,9,1,[5]⟩,
 ⟨1529,72,1,[4,10,14,16,26,70]⟩,
 ⟨1542,72,2,[8,50]⟩,
 ⟨1551,72,1,[16,28,34,38,44,70]⟩,
 ⟨1555,3,1,[2]⟩,
 ⟨1567,72,2,[56]⟩,
 ⟨1603,24,1,[8,10,14,16,20]⟩,
 ⟨1604,72,2,[28,62,70]⟩,
 ⟨1619,72,2,[44,68]⟩,
 ⟨1637,72,2,[2,28,32,44,64]⟩,
 ⟨1648,72,2,[16,20,44,58]⟩,
 ⟨1656,36,1,[4,8,34]⟩,
 ⟨1659,24,2,[2,16]⟩,
 ⟨1667,24,3,[2]⟩,
 ⟨1667,72,1,[2,8,14,26,32,46,50,68]⟩,
 ⟨1676,72,2,[16,22,44,62]⟩,
 ⟨1701,24,2,[2,8,14]⟩,
 ⟨1720,72,1,[2,4,8,38,40,44,46,56,68]⟩,
 ⟨1722,24,3,[4,16]⟩,
 ⟨1722,72,1,[4,14,16,22,26,28,40,52,62,64]⟩,
 ⟨1725,8,1,[0,2]⟩,
 ⟨1736,24,2,[16]⟩,
 ⟨1748,72,2,[58]⟩,
 ⟨1749,12,3,[10]⟩,
 ⟨1749,36,1,[10,20,22,28,34]⟩,
 ⟨1752,36,1,[4,8,16,32]⟩,
 ⟨1780,9,1,[2,8]⟩,
 ⟨1782,9,1,[2,8]⟩,
 ⟨1811,24,1,[22]⟩,
 ⟨1839,72,2,[10,14,46,68]⟩,
 ⟨1854,36,1,[4,10,14,16]⟩,
 ⟨1855,72,2,[64]⟩]⟩


end CubicForbiddenGroupGuard

namespace CubicSharedPowerCycle
open CubicInitSharedPhase CubicInitCachedImage CubicForbiddenPeriod CubicForbiddenBatch CubicForbiddenGroupGuard

def orbitFrom (r g a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a :: orbitFrom r g ((a*g)%r) n

theorem orbitFrom_at {r g a n i : Nat} (hr : 0<r) (ha : a<r) (hi : i<n) :
    (orbitFrom r g a n)[i]? = some ((a*g^i)%r) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [orbitFrom, List.getElem?_cons_zero,Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt ha]
    | succ i =>
      simp only [orbitFrom,List.getElem?_cons_succ]
      rw [ih (Nat.mod_lt _ hr) (by omega)]
      congr 1
      rw [Nat.mod_mul_mod,Nat.pow_succ]
      ac_rfl

def cycle (r g h : Nat) : Array Nat := (orbitFrom r g 1 (h+1)).toArray

theorem cycle_at {r g h i : Nat} (hr : 1<r) (hi : i≤h) :
    (cycle r g h)[i]?=some (g^i%r) := by
  unfold cycle
  rw [List.getElem?_toArray]
  simpa only [Nat.one_mul] using
    (orbitFrom_at (r:=r) (g:=g) (a:=1) (n:=h+1) (i:=i) (by omega) hr (by omega))

theorem period_of_cycle_closed {r g h : Nat} (hr : 1<r)
    (hclosed : (cycle r g h)[h]?=some 1) : g^h%r=1 := by
  rw [cycle_at hr (Nat.le_refl _)] at hclosed
  exact Option.some.inj hclosed

def readPower (h : Nat) (words : Array Nat) (t k : Nat) : Nat :=
  (words[(t*k)%h]?).getD 0

theorem readPower_eq {r g h q t k : Nat} (hr : 1<r) (hh : 0<h)
    (closed : (cycle r g h)[h]?=some 1) (ht : t<h)
    (ticket : (cycle r g h)[t]?=some (q%r)) :
    readPower h (cycle r g h) t k=dpow q r k := by
  have Q : g^t%r=q%r := by
    rw [cycle_at hr (Nat.le_of_lt ht)] at ticket
    exact Option.some.inj ticket
  have K : ((t*k)%h)≤h := Nat.le_of_lt (Nat.mod_lt _ hh)
  unfold readPower
  rw [cycle_at hr K]
  change g^((t*k)%h)%r=dpow q r k
  rw [←power_period g r h (t*k) hr (period_of_cycle_closed hr closed),Nat.pow_mul,Nat.pow_mod (g^t),Q]
  rfl

def guardedGroupWith (r : Nat) (marks : List Nat) (g : ClaimGroup) (power : Nat→Nat) : Bool :=
  g.residues.isEmpty ||
    ((decide (0<g.d ∧ 0<g.lifts) && (power (g.d*g.lifts)==1)) &&
     g.residues.all (fun e => decide (e<g.d) &&
       (List.range g.lifts).all (fun j => marks.contains
         (subtractMod (power (e+g.d*j)) (25+24*g.lane) r))))

theorem guardedGroup_with_cycle_eq {r gen h t : Nat} (marks : List Nat) (g : ClaimGroup)
    (hr : 1<r) (hh : 0<h) (closed : (cycle r gen h)[h]?=some 1)
    (ht : t<h) (ticket : (cycle r gen h)[t]?=some ((25+24*g.lane)%r)) :
    guardedGroupWith r marks g (readPower h (cycle r gen h) t) =
      guardedGroup r marks g := by
  have P : readPower h (cycle r gen h) t =
      fun k => dpow (25+24*g.lane) r k := funext (fun _ => readPower_eq hr hh closed ht ticket)
  rw [P]
  rfl

def ticketIndex (r h : Nat) (words : Array Nat) : Array (Option Nat) :=
  (List.range h).foldl (fun index t =>
    match words[t]? with
    | none => index
    | some a => index.setIfInBounds a (some t)) (Array.replicate r none)

def ticketGate (r h : Nat) (words : Array Nat) (index : Array (Option Nat))
    (marks : List Nat) (g : ClaimGroup) : Bool :=
  if g.residues.isEmpty then true else
  let a := (25+24*g.lane)%r
  match (index[a]?).join with
  | none => false
  | some t =>
    (decide (t<h) && (words[t]?==some a)) &&
    guardedGroupWith r marks g (readPower h words t)

theorem ticketGate_sound {r gen h : Nat} (index : Array (Option Nat))
    (marks : List Nat) (g : ClaimGroup) (hr : 1<r) (hh : 0<h)
    (closed : (cycle r gen h)[h]?=some 1)
    (H : ticketGate r h (cycle r gen h) index marks g=true) :
    guardedGroup r marks g=true := by
  unfold ticketGate at H
  by_cases E : g.residues.isEmpty=true
  · simp only [guardedGroup,E,Bool.true_or]
  · have E' : g.residues.isEmpty=false := by
      cases Z : g.residues.isEmpty with
      | false => rfl
      | true => exact False.elim (E Z)
    simp only [E',Bool.false_eq_true,if_false] at H
    cases T : (index[((25+24*g.lane)%r)]?).join with
    | none => rw [T] at H; contradiction
    | some t =>
      rw [T] at H
      have ⟨C,B⟩ := Bool.and_eq_true_iff.mp H
      have ⟨A,D⟩ := Bool.and_eq_true_iff.mp C
      have ht : t<h := of_decide_eq_true A
      have hd := beq_iff_eq.mp D
      exact (guardedGroup_with_cycle_eq marks g hr hh closed ht hd) ▸ B

def closedWitness (r gen h : Nat) : Bool :=
  decide (1<r ∧ 0<h) && ((cycle r gen h)[h]?==some 1)

def cycleClauses (v : PeriodPack) (gen h : Nat) : Bool :=
  let p := cycle v.ell gen h
  let index := ticketIndex v.ell h p
  v.groups.all (ticketGate v.ell h p index v.marks)

theorem cycleClauses_sound (v : PeriodPack) (gen h : Nat)
    (hc : closedWitness v.ell gen h=true)
    (hg : cycleClauses v gen h=true) : groupedClauses v=true := by
  have ⟨B,C⟩ := Bool.and_eq_true_iff.mp hc
  have R : 1<v.ell ∧ 0<h := of_decide_eq_true B
  have H := beq_iff_eq.mp C
  apply List.all_eq_true.mpr
  intro g hgmem
  exact ticketGate_sound _ _ _ R.1 R.2 H ((List.all_eq_true.mp hg) g hgmem)

end CubicSharedPowerCycle
#print axioms CubicSharedPowerCycle.orbitFrom_at
#print axioms CubicSharedPowerCycle.cycle_at
#print axioms CubicSharedPowerCycle.readPower_eq
#print axioms CubicSharedPowerCycle.guardedGroup_with_cycle_eq
#print axioms CubicSharedPowerCycle.ticketGate_sound
#print axioms CubicSharedPowerCycle.cycleClauses_sound

namespace CubicSharedPowerCyclePilot
open CubicPhaseCoset CubicForbiddenPeriod CubicForbiddenBatch
open CubicForbiddenGroupGuard CubicSharedPowerCycle
set_option maxRecDepth 15000
set_option maxHeartbeats 6500000

#eval "BASELINE-37-CLAUSE-KERNEL"
#time theorem oldGuard37 : groupedClauses packSmall=true := by decide +kernel
#eval "CYCLE-37-PERIOD-KERNEL"
#time theorem readyCycle37 : closedWitness 37 2 36=true := by decide +kernel
#eval "CYCLE-37-CLAUSE-KERNEL"
#time theorem newGuard37 : cycleClauses packSmall 2 36=true := by decide +kernel
#eval "UNCHANGED-37-IMAGE-READY-ONCE"
#time theorem imageReady37 : ready packSmall.ell packSmall.marks=true := by decide +kernel

theorem accepted37_via_cycle : verify packSmall=true := by
  rw [←verify_group_eq]
  exact Bool.and_eq_true_iff.mpr ⟨imageReady37, cycleClauses_sound packSmall 2 36 readyCycle37 newGuard37⟩

theorem wrong_ticket_rejected :
    ticketGate 37 36 (cycle 37 2 36) (Array.replicate 37 (some 0)) packSmall.marks ⟨0,18,1,[14,16]⟩=false := by decide +kernel
theorem wrong_period_rejected : closedWitness 37 2 18=false := by decide +kernel

def row37 : Row := toRow 120 (fun _ => 4) ⟨packSmall,accepted37_via_cycle⟩
def phases : List Nat := (List.range 120).filter (fun e=>decide (e%6=2∨e%6=4))
def wordsAt (J w : Nat) : List Nat := phases.map (fun e => allMask J w e [row37])

#eval "TRANSFER-0-128-KERNEL"
#time theorem checkedTransfer_0_128 : wordsAt 0 128=[0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c,0x4a0200080250100040128080020094,0x422080800211040400108820200084,0x4a0200080250100040128080020094,0x106020080083010040041808020020c] := by decide +kernel

#eval "TRANSFER-256-256-KERNEL"
#time theorem checkedTransfer_256_256 : wordsAt 256 256=[0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060,0x4012808002009404001004a020008025010004012808002009404001004a0,0x4040010882020008441010004220808002110404001088202000844101000422,0x4012808002009404001004a020008025010004012808002009404001004a0,0x40041808020020c040100106020080083010040041808020020c0401001060] := by decide +kernel

#eval "TRANSFER-512-64-KERNEL"
#time theorem checkedTransfer_512_64 : wordsAt 512 64=[0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301,0x1004a02000802501,0x4220808002110,0x1004a02000802501,0x10602008008301] := by decide +kernel

#print axioms oldGuard37
#print axioms readyCycle37
#print axioms newGuard37
#print axioms imageReady37
#print axioms accepted37_via_cycle
#print axioms wrong_ticket_rejected
#print axioms wrong_period_rejected
#print axioms checkedTransfer_0_128
#print axioms checkedTransfer_256_256
#print axioms checkedTransfer_512_64
end CubicSharedPowerCyclePilot
