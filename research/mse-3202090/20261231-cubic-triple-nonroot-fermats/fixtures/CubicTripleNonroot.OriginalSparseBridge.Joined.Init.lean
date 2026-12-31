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

namespace CubicTripleNonroot
structure Vec where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq

def mono : Vec := ⟨0,1,0⟩
def one : Vec := ⟨1,0,0⟩

def raw (x : Nat) (v : Vec) : Nat := v.c0+v.c1*x+v.c2*x*x
def ev (r x : Nat) (v : Vec) : Nat := raw x v % r
def reduce (r : Nat) (v : Vec) : Vec := ⟨v.c0%r,v.c1%r,v.c2%r⟩
def addRaw (u v : Vec) : Vec := ⟨u.c0+v.c0,u.c1+v.c1,u.c2+v.c2⟩
def add (r : Nat) (u v : Vec) : Vec := reduce r (addRaw u v)
def carry (u v : Vec) : Nat := u.c1*v.c2+u.c2*v.c1
def high (u v : Vec) : Nat := u.c2*v.c2
def mulRaw (t : Nat) (u v : Vec) : Vec :=
  ⟨u.c0*v.c0+t*carry u v,
   u.c0*v.c1+u.c1*v.c0+carry u v+t*high u v,
   u.c0*v.c2+u.c1*v.c1+u.c2*v.c0+high u v⟩
def mul (r t : Nat) (u v : Vec) : Vec := reduce r (mulRaw t u v)

def M (r a b : Nat) : Prop := a%r=b%r
theorem mAdd {r a b c d : Nat} (h : M r a b) (k : M r c d) :
    M r (a+c) (b+d) := by
  unfold M at *
  rw [Nat.add_mod a c r,Nat.add_mod b d r,h,k]
theorem mMul {r a b c d : Nat} (h : M r a b) (k : M r c d) :
    M r (a*c) (b*d) := by
  unfold M at *
  rw [Nat.mul_mod a c r,Nat.mul_mod b d r,h,k]
theorem lt_cancel_mod_add (a b c r : Nat) (ha : a<r) (hb : b<r)
    (h : (a+c)%r=(b+c)%r) : a=b := by
  have ht : (a+c%r)%r=(b+c%r)%r := by simpa only [Nat.add_mod_mod] using h
  have ht2 := congrArg (fun n : Nat => (n+(r-c%r))%r) ht
  have he : c%r+(r-c%r)=r := by
    have hc : c%r≤r := Nat.le_of_lt (Nat.mod_lt c (Nat.zero_lt_of_lt ha))
    omega
  simp only [Nat.mod_add_mod,Nat.add_assoc,he,Nat.add_mod_right] at ht2
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using ht2

theorem mCancel {r a b c : Nat} (hr : 0<r) (h : M r (a+c) (b+c)) : M r a b := by
  unfold M at *
  exact lt_cancel_mod_add (a%r) (b%r) c r (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)
     (by simpa only [Nat.mod_add_mod] using h)

theorem ev_reduce (r x : Nat) (v : Vec) : ev r x (reduce r v)=ev r x v := by
  change M r (v.c0%r+(v.c1%r)*x+(v.c2%r)*x*x) (v.c0+v.c1*x+v.c2*x*x)
  exact mAdd (mAdd (Nat.mod_mod _ _) (mMul (Nat.mod_mod _ _) rfl))
    (mMul (mMul (Nat.mod_mod _ _) rfl) rfl)

theorem ev_mono (r x : Nat) : ev r x mono=x%r := by simp [ev,raw,mono]
theorem ev_one (r x : Nat) : ev r x one=1%r := by simp [ev,raw,one]
theorem ev_add (r x : Nat) (u v : Vec) :
    ev r x (add r u v)=(ev r x u+ev r x v)%r := by
  unfold add
  rw [ev_reduce]
  unfold ev
  rw [←Nat.add_mod]
  congr 1
  unfold raw addRaw
  grind only
theorem raw_mul_balance (t x : Nat) (u v : Vec) :
    raw x u*raw x v+(carry u v+high u v*x)*(x+t) =
    raw x (mulRaw t u v)+(carry u v+high u v*x)*(x*x*x) := by
  unfold raw mulRaw carry high
  grind only

theorem ev_mul {r t x : Nat} (hr : 0<r) (hx : M r (x*x*x) (x+t)) (u v : Vec) :
    ev r x (mul r t u v)=(ev r x u*ev r x v)%r := by
  unfold mul
  rw [ev_reduce]
  unfold ev
  rw [←Nat.mul_mod]
  change M r (raw x (mulRaw t u v)) (raw x u*raw x v)
  have E := congrArg (fun a : Nat=>a%r) (raw_mul_balance t x u v)
  have H := mAdd (r:=r) (a:=raw x (mulRaw t u v)) (b:=raw x (mulRaw t u v)) rfl
    (mMul (r:=r) (a:=carry u v+high u v*x) (b:=carry u v+high u v*x) rfl hx)
  exact (mCancel hr (E.trans H)).symm

def valueFrom (n : Nat) : List Bool → Nat
  | [] => n
  | b::bs => valueFrom (2*n+(if b then 1 else 0)) bs
def powFrom (r t : Nat) (acc : Vec) : List Bool → Vec
  | [] => acc
  | b::bs =>
    let sq := mul r t acc acc
    powFrom r t (if b then mul r t sq mono else sq) bs

theorem ev_powFrom {r t x : Nat} (hr : 0<r) (hx : M r (x*x*x) (x+t))
    (bs : List Bool) (u : Nat) (acc : Vec) (h : ev r x acc=x^u%r) :
    ev r x (powFrom r t acc bs)=x^(valueFrom u bs)%r := by
  induction bs generalizing acc u with
  | nil => exact h
  | cons b bs ih =>
    have Q : ev r x (mul r t acc acc)=x^(2*u)%r := by
      rw [ev_mul hr hx,h,←Nat.mul_mod,Nat.two_mul,Nat.pow_add]
    cases b with
    | false =>
      simpa only [powFrom,valueFrom,Bool.false_eq_true,if_false,Nat.add_zero] using
        ih (2*u) (mul r t acc acc) Q
    | true =>
      have T : ev r x (mul r t (mul r t acc acc) mono)=x^(2*u+1)%r := by
        rw [ev_mul hr hx,Q,ev_mono,←Nat.mul_mod,Nat.pow_succ]
      simpa only [powFrom,valueFrom,if_true] using
        ih (2*u+1) (mul r t (mul r t acc acc) mono) T

def check (r t : Nat) (bs : List Bool) (inverse : Vec) : Bool :=
  decide (valueFrom 0 bs = r ∧
    mul r t inverse (powFrom r t one bs) = add r one (mul r t inverse mono))

/-- Certificate vector times (X^r-X) is 1 in the cubic quotient.
    Fermat at the chosen auxiliary modulus rules out all cubic roots. -/
theorem nonroot_at_frobenius_point {r t : Nat} (hr : 1<r)
    (bs : List Bool) (inverse : Vec) (hc : check r t bs inverse=true)
    (x : Nat) (fermat : x^r%r=x%r) :
    x^3%r ≠ (x+t)%r := by
  intro hx
  have hr0 : 0<r := by omega
  have H : M r (x*x*x) (x+t) := by
    simpa only [M,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hx
  unfold check at hc
  have ⟨B,G⟩ := of_decide_eq_true hc
  have E := congrArg (ev r x) G
  have Epow := ev_powFrom hr0 H bs 0 one (by simp only [ev_one,Nat.pow_zero])
  rw [B,fermat] at Epow
  rw [ev_mul hr0 H,Epow,ev_add,ev_one,ev_mul hr0 H,ev_mono] at E
  have K := lt_cancel_mod_add 0 1 (ev r x inverse*(x%r)) r hr0 hr
    (by simpa only [Nat.zero_add,Nat.add_mod_mod,Nat.mod_add_mod] using E)
  omega
theorem nonroot_of_check {r t : Nat} (hr : 1<r)
    (fermat : ∀ x : Nat, x^r%r=x%r) (bs : List Bool) (inverse : Vec)
    (hc : check r t bs inverse=true) (x : Nat) : x^3%r ≠ (x+t)%r :=
  nonroot_at_frobenius_point hr bs inverse hc x (fermat x)

end CubicTripleNonroot

#print axioms CubicTripleNonroot.ev_reduce
#print axioms CubicTripleNonroot.ev_add
#print axioms CubicTripleNonroot.raw_mul_balance
#print axioms CubicTripleNonroot.ev_mul
#print axioms CubicTripleNonroot.ev_powFrom
#print axioms CubicTripleNonroot.nonroot_at_frobenius_point
#print axioms CubicTripleNonroot.nonroot_of_check

namespace CubicTripleNonroot
def residue (r x : Nat) : Nat := (x^3%r+r-x%r)%r
def imageReady (r : Nat) (marks : List Nat) : Bool :=
  decide (1<r) && (List.range r).all (fun a => !(marks.contains (residue r a)))
def checkList (r : Nat) (bs : List Bool) (pack : List (Nat×Vec)) : Bool :=
  pack.all (fun entry => check r entry.1 bs entry.2)

theorem residue_restore {r : Nat} (hr : 0<r) (x : Nat) :
    (residue r x + x)%r=x^3%r := by
  unfold residue
  rw [Nat.mod_add_mod,←Nat.add_mod_mod]
  have h : x%r≤x^3%r+r := by have Z := Nat.mod_lt x hr; omega
  rw [Nat.sub_add_cancel h,Nat.add_mod_right,Nat.mod_mod]

theorem checkList_ready {r : Nat} (hr : 1<r)
    (fermat : ∀ x : Nat, x^r%r=x%r) (bs : List Bool) (pack : List (Nat×Vec))
    (ok : checkList r bs pack=true) :
    imageReady r (pack.map Prod.fst)=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hr,List.all_eq_true.mpr ?_⟩
  intro x _
  cases hx : (pack.map Prod.fst).contains (residue r x) with
  | false => rfl
  | true =>
    have H : residue r x ∈ pack.map Prod.fst := List.contains_iff_mem.mp hx
    obtain ⟨e,he,Em⟩ := List.mem_map.mp H
    have NE := nonroot_of_check hr fermat bs e.2 ((List.all_eq_true.mp ok) e he) x
    have Z := (residue_restore (show 0<r by omega) x).symm
    rw [←Em,Nat.add_comm e.1 x] at Z
    exact False.elim (NE Z)

def fermatOnResidues (r : Nat) : Bool := (List.range r).all (fun a=>a^r%r==a)

theorem fermat_expands {r : Nat} (hr : 0<r) (h : fermatOnResidues r=true)
    (x : Nat) : x^r%r=x%r := by
  rw [Nat.pow_mod]
  exact beq_iff_eq.mp ((List.all_eq_true.mp h) _ (List.mem_range.mpr (Nat.mod_lt _ hr)))

end CubicTripleNonroot
#print axioms CubicTripleNonroot.residue_restore
#print axioms CubicTripleNonroot.checkList_ready
#print axioms CubicTripleNonroot.fermat_expands

namespace CubicTripleNonroot
theorem zero_mark_rejects_every_certificate {r : Nat} (hr : 1<r)
    (bs : List Bool) (v : Vec) : check r 0 bs v=false := by
  cases C : check r 0 bs v with
  | false => rfl
  | true =>
    have N := nonroot_at_frobenius_point hr bs v C 0
      (by rw [Nat.zero_pow (by omega : 0<r)])
    exact False.elim (N (by simp))

def bits37 : List Bool := [true,false,false,true,false,true]
def certs37 : List (Nat×Vec) := [(2,⟨0,26,31⟩),(4,⟨26,16,3⟩),(11,⟨4,11,30⟩),(15,⟨31,1,17⟩),(16,⟨18,30,35⟩),(18,⟨2,28,30⟩),(19,⟨35,28,7⟩),(21,⟨19,30,2⟩),(22,⟨6,1,20⟩),(26,⟨33,11,7⟩),(33,⟨11,16,34⟩),(35,⟨0,26,6⟩)]
def bits1873 : List Bool := [true,true,true,false,true,false,true,false,false,false,true]
def certs1873 : List (Nat×Vec) := [(918,⟨1434,931,1388⟩),(1193,⟨1323,804,908⟩),(1220,⟨1330,1610,769⟩),(1495,⟨724,98,394⟩)]

#eval "TRIPLE-CHECK-37-12-MARKS"
#time theorem certifiedMarkPacket37 : checkList 37 bits37 certs37=true := by decide +kernel
#eval "TRIPLE-CHECK-1873-4-MARKS"
#time theorem certifiedMarkPacket1873 : checkList 1873 bits1873 certs1873=true := by decide +kernel
#eval "SHARED-FERMAT-TABLE-37"
#time theorem providedFermat37 : fermatOnResidues 37=true := by decide +kernel
theorem via_cert_ready37 : imageReady 37 (certs37.map Prod.fst)=true :=
  checkList_ready (by decide) (fermat_expands (by decide) providedFermat37)
    bits37 certs37 certifiedMarkPacket37
theorem via_cert_ready1873_conditional (fermat : ∀ x : Nat, x^1873%1873=x%1873) :
    imageReady 1873 (certs1873.map Prod.fst)=true :=
  checkList_ready (by decide) fermat bits1873 certs1873 certifiedMarkPacket1873
theorem reachable_zero_all_certificates (bs : List Bool) (v : Vec) : check 1873 0 bs v=false :=
  zero_mark_rejects_every_certificate (by decide) bs v
theorem bad_exponent_bits_fails_example :
    check 1873 918 [true,false] ⟨1434,931,1388⟩=false := by decide
#eval "DIRECT-SPARSE-37-12-MARKS"
#time theorem oldImageReady37_actual : imageReady 37 (certs37.map Prod.fst)=true := by decide +kernel
set_option maxRecDepth 10000 in
#eval "DIRECT-SPARSE-1873-4-MARKS"
set_option maxRecDepth 10000 in
#time theorem oldImageReady1873_actual : imageReady 1873 (certs1873.map Prod.fst)=true := by decide +kernel

#print axioms zero_mark_rejects_every_certificate
#print axioms certifiedMarkPacket37
#print axioms certifiedMarkPacket1873
#print axioms providedFermat37
#print axioms via_cert_ready37
#print axioms via_cert_ready1873_conditional
#print axioms reachable_zero_all_certificates
#print axioms bad_exponent_bits_fails_example
#print axioms oldImageReady37_actual
#print axioms oldImageReady1873_actual
end CubicTripleNonroot


namespace CubicTripleNonroot
private theorem powOne_multiple {r g n u : Nat} (hr : 1<r)
    (H : g^n%r=1) (d : n∣u) : g^u%r=1 := by
  obtain ⟨j,rfl⟩ := d
  rw [Nat.pow_mul,Nat.pow_mod (g^n),H,Nat.one_pow,Nat.mod_eq_of_lt hr]

private theorem pow_reduces {r g n u : Nat} (hr : 1<r)
    (h : g^n%r=1) : g^u%r=g^(u%n)%r := by
  calc
    g^u%r = g^(u%n+n*(u/n))%r :=
      congrArg (fun i : Nat => g^i%r) (Nat.mod_add_div u n).symm
    _ = (g^(u%n)*(g^n)^(u/n))%r := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (g^n),h,Nat.one_pow,
      Nat.mod_eq_of_lt hr,Nat.mul_one,Nat.mod_mod]

private theorem powOne_gcd {r g n u : Nat} (hr : 1<r)
    (hn : g^n%r=1) (hu : g^u%r=1) : g^(n.gcd u)%r=1 := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      simpa only [Nat.gcd_zero_left] using hu
    · rw [Nat.gcd_rec]
      have hh : g^(u%n)%r=1 := (pow_reduces hr hn).symm.trans hu
      exact ih (u%n) (Nat.mod_lt _ (Nat.pos_of_ne_zero z)) hh hn

def coverProperDivisors (h : Nat) (cuts : List Nat) : Bool :=
  (List.range h).all (fun j =>
    if 0<j ∧ j∣h then cuts.any (fun k => decide (j∣k)) else true)

def sharedFermatReady (r gen : Nat) (cuts : List Nat) : Bool :=
  let h := r-1
  ((decide (1<r)) && (gen^h%r==1)) &&
    (coverProperDivisors h cuts &&
      cuts.all (fun u => !((gen^u%r)==1)))

private theorem noSmall_period {r g h : Nat} (cuts : List Nat) (hr : 1<r)
    (hP : g^h%r=1) (hCover : coverProperDivisors h cuts=true)
    (hCuts : cuts.all (fun u=>!((g^u%r)==1))=true)
    (n : Nat) (hn : 0<n) (hlt : n<h) : g^n%r≠1 := by
  intro hh
  let j := h.gcd n
  have j0 : 0<j := Nat.gcd_pos_of_pos_right h hn
  have jd : j∣h := Nat.gcd_dvd_left h n
  have jlt : j<h := Nat.lt_of_le_of_lt (Nat.gcd_le_right h hn) hlt
  have seen := (List.all_eq_true.mp hCover) j (List.mem_range.mpr jlt)
  simp only [if_pos (show 0<j ∧ j∣h from ⟨j0,jd⟩)] at seen
  obtain ⟨k,hk,has⟩ := List.any_eq_true.mp seen
  have J : g^j%r=1 := powOne_gcd hr hP hh
  have G := powOne_multiple hr J (of_decide_eq_true has)
  have B := (List.all_eq_true.mp hCuts) k hk
  rw [G] at B
  exact (by decide : !(1==1)=true → False) B

private theorem positive_power_residue {r g h i : Nat} (P : g^h%r=1) (hi : i≤h) :
    0<g^i%r := by
  by_cases Z : g^i%r=0
  · have E : (g^(h-i)*g^i)%r=1 := by rw [Nat.pow_sub_mul_pow _ hi,P]
    rw [Nat.mul_mod,Z,Nat.mul_zero,Nat.zero_mod] at E
    omega
  · omega

private theorem residue_strict_distinct {r g h i j : Nat}
    (P : g^h%r=1)
    (small : ∀ k : Nat, 0<k → k<h → g^k%r≠1)
    (H : i<j) (hj : j<h) : g^i%r≠g^j%r := by
  intro E
  have A : (g^(h-j)*g^j)%r=1 := by
    rw [Nat.pow_sub_mul_pow _ (Nat.le_of_lt hj),P]
  have B : (g^(h-j)*g^i)%r=1 := by
    rw [Nat.mul_mod,E,←Nat.mul_mod]
    exact A
  rw [←Nat.pow_add] at B
  exact small (h-j+i) (by omega) (by omega) B

private theorem nodup_range_map (F : Nat→Nat) (h : Nat)
    (sep : ∀ i j : Nat, i<j → j<h → F i≠F j) :
    ((List.range h).map F).Nodup := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨ih (fun i j hij hj => sep i j hij (by omega)), by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i,hi,HE⟩ := List.mem_map.mp ha
    have H := List.mem_range.mp hi
    rw [←HE,List.mem_singleton.mp hb]
    exact sep i h H (by omega)

private theorem nonzero_as_power {r g a : Nat} (hr : 1<r)
    (P : g^(r-1)%r=1) (small : ∀ k : Nat, 0<k → k<r-1 → g^k%r≠1)
    (ha : 0<a) (ar : a<r) : ∃ k, k<r-1 ∧ g^k%r=a := by
  let image := (List.range (r-1)).map (fun k => g^k%r)
  let univ := (List.range (r-1)).map Nat.succ
  have ami : a ∈ univ := List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  by_cases C : a∈image
  · obtain ⟨j,hj,E⟩ := List.mem_map.mp C
    exact ⟨j,List.mem_range.mp hj,E⟩
  · have nd : image.Nodup :=
      nodup_range_map (fun k => g^k%r) (r-1) (fun i j H J => residue_strict_distinct P small H J)
    have sub : image ⊆ univ.erase a := by
      intro y hy
      have ne : y≠a := fun E => C (E ▸ hy)
      apply (List.mem_erase_of_ne ne).mpr
      obtain ⟨j,hj,E⟩ := List.mem_map.mp hy
      have y0 : 0<y := E ▸ positive_power_residue P (Nat.le_of_lt (List.mem_range.mp hj))
      have yr : y<r := E ▸ Nat.mod_lt _ (by omega)
      exact List.mem_map.mpr ⟨y-1,List.mem_range.mpr (by omega),by omega⟩
    have B := List.Nodup.length_le_of_subset nd sub
    rw [List.length_erase_of_mem ami] at B
    simp only [image,univ,List.length_map,List.length_range] at B
    omega

/-- Compact shared certificate for the Frobenius fact; no stored power row,
    inverse index array, or assumption of primality is required. -/
theorem sharedFermat_of_ready {r gen : Nat} (cuts : List Nat)
    (H : sharedFermatReady r gen cuts=true) (x : Nat) : x^r%r=x%r := by
  have ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
  have ⟨L,P0⟩ := Bool.and_eq_true_iff.mp A
  have ⟨CV,CT⟩ := Bool.and_eq_true_iff.mp B
  have hr : 1<r := of_decide_eq_true L
  have period : gen^(r-1)%r=1 := beq_iff_eq.mp P0
  have pr := noSmall_period cuts hr period CV CT
  let a := x%r
  have ar : a<r := Nat.mod_lt _ (by omega)
  by_cases z : a=0
  · rw [Nat.pow_mod]
    change a^r%r=a
    rw [z,Nat.zero_pow (by omega : 0<r),Nat.zero_mod]
  · obtain ⟨j,_,E⟩ := nonzero_as_power hr period pr (by omega : 0<a) ar
    have hF : a^(r-1)%r=1 := by
      rw [←E,←Nat.pow_mod,←Nat.pow_mul,Nat.mul_comm j,Nat.pow_mul,
        Nat.pow_mod (gen^(r-1)),period,Nat.one_pow,Nat.mod_eq_of_lt hr]
    have K : x^(r-1)%r=1 := (Nat.pow_mod x (r-1) r).trans hF
    have nEq : (r-1).succ=r := by omega
    calc
      x^r%r = (x^(r-1)*x)%r := by rw [←Nat.pow_succ,nEq]
      _ = x%r := by rw [Nat.mul_mod,K,Nat.one_mul,Nat.mod_mod]

#eval "ONE-SHARED-FERMAT-1873-KERNEL"
#time theorem readyFermat1873 : sharedFermatReady 1873 10 [936,624,144]=true := by decide +kernel
theorem ready1873_without_assumptions : imageReady 1873 (certs1873.map Prod.fst)=true :=
  via_cert_ready1873_conditional (sharedFermat_of_ready [936,624,144] readyFermat1873)
#eval "ONE-SHARED-FERMAT-37-KERNEL"
#time theorem readyFermat37 : sharedFermatReady 37 2 [18,12]=true := by decide +kernel
theorem ready37_also_via_group : imageReady 37 (certs37.map Prod.fst)=true :=
  checkList_ready (by decide) (sharedFermat_of_ready [18,12] readyFermat37)
    bits37 certs37 certifiedMarkPacket37
theorem proper_divisor_cut_missing_rejected : sharedFermatReady 37 2 [18]=false := by decide
theorem weak_common_period_generator_rejected : sharedFermatReady 37 1 [18,12]=false := by decide

#print axioms sharedFermat_of_ready
#print axioms readyFermat1873
#print axioms ready1873_without_assumptions
#print axioms readyFermat37
#print axioms ready37_also_via_group
#print axioms proper_divisor_cut_missing_rejected
#print axioms weak_common_period_generator_rejected
end CubicTripleNonroot


namespace CubicTripleNonroot
theorem same_original_sparse_predicate (r : Nat) (marks : List Nat) :
    imageReady r marks=CubicForbiddenPeriod.ready r marks := rfl
theorem original_ready37_via_new_packet :
    CubicForbiddenPeriod.ready 37 (certs37.map Prod.fst)=true :=
  (same_original_sparse_predicate 37 _).symm ▸ ready37_also_via_group
theorem original_ready1873_via_new_packet :
    CubicForbiddenPeriod.ready 1873 (certs1873.map Prod.fst)=true :=
  (same_original_sparse_predicate 1873 _).symm ▸ ready1873_without_assumptions
#print axioms same_original_sparse_predicate
#print axioms original_ready37_via_new_packet
#print axioms original_ready1873_via_new_packet
end CubicTripleNonroot
