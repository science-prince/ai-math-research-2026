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

def pack37 : PeriodPack := ⟨37,[26],[⟨16,36,1,[34]⟩]⟩
def pack1873 : PeriodPack := ⟨1873,[918,1193,1220,1495],[⟨534,72,2,[10,56]⟩]⟩
def pack19 : PeriodPack := ⟨19,[8],[⟨2,9,1,[4]⟩]⟩

theorem checked37 : verify pack37=true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem checked1873 : verify pack1873=true := by decide +kernel

theorem checked19 : verify pack19=true := by decide +kernel

def catalogue : List CheckedPeriod := [⟨pack37,checked37⟩,⟨pack1873,checked1873⟩,⟨pack19,checked19⟩]
def sampleFuel (ell : Nat) : Nat := if ell≤37 then 6 else 0

theorem no_unjustified_coarse_mark :
    (allMask 512 64 106 (projected 120 sampleFuel catalogue)).testBit 22=false := by decide +kernel

theorem fine_360_covers :
    (refinedBad 512 64 120 3 106 (projected 360 sampleFuel catalogue)).testBit 22=true := by decide +kernel

theorem fine_720_covers :
    (refinedBad 512 512 120 6 106 (projected 720 sampleFuel catalogue)).testBit 22=true := by decide +kernel

theorem coarse_106_via_360 (p m : Nat) (hm : m%120=106) : p^3+12841≠12841^m+p :=
  refined_bad_sound 120 3 p m 512 64 106 22 (projected 360 sampleFuel catalogue)
    (by decide) (by decide) hm (projected_table_ready 360 sampleFuel catalogue) fine_360_covers

theorem coarse_106_via_720 (p m : Nat) (hm : m%120=106) : p^3+12841≠12841^m+p :=
  refined_bad_sound 120 6 p m 512 512 106 22 (projected 720 sampleFuel catalogue)
    (by decide) (by decide) hm (projected_table_ready 720 sampleFuel catalogue) fine_720_covers

#print axioms valid_of_master_dvd
#print axioms projected_row_ready
#print axioms projected_table_ready
#print axioms checked37
#print axioms checked1873
#print axioms checked19
#print axioms no_unjustified_coarse_mark
#print axioms fine_360_covers
#print axioms fine_720_covers
#print axioms coarse_106_via_360
#print axioms coarse_106_via_720

end CubicForbiddenBatch


namespace CubicForbiddenGroupBit
open CubicInitSharedPhase CubicInitCachedImage CubicPhaseCoset CubicForbiddenPeriod CubicForbiddenBatch

inductive Marks where
| listed (xs : List Nat)
| bits (word : Nat)

def Marks.test : Marks → Nat → Bool
| .listed xs, x => xs.contains x
| .bits word, x => word.testBit x

/- Expanded data are used only in the soundness theorem, never in the
   performance-critical verifier. Out-of-range bits cannot create claims. -/
def Marks.expand (ell : Nat) : Marks → List Nat
| .listed xs => xs
| .bits word => (List.range ell).filter word.testBit

theorem expanded_test (marks : Marks) (ell x : Nat) (hx : x<ell) :
    (marks.expand ell).contains x = marks.test x := by
  cases marks with
  | listed xs => rfl
  | bits word =>
    apply Bool.eq_iff_iff.mpr
    change ((List.range ell).filter word.testBit).contains x = true ↔ word.testBit x=true
    rw [List.contains_iff_mem, List.mem_filter, List.mem_range]
    exact and_iff_right hx

def readyCompact (ell : Nat) (marks : Marks) : Bool :=
  decide (1<ell) && (List.range ell).all
    (fun a => !(marks.test (subtractMod (a^3) a ell)))

theorem ready_expand (ell : Nat) (marks : Marks) (h : readyCompact ell marks=true) :
    ready ell (marks.expand ell)=true := by
  obtain ⟨hp, hxs⟩ := Bool.and_eq_true_iff.mp h
  have he : 0<ell := Nat.zero_lt_of_lt (of_decide_eq_true hp)
  refine Bool.and_eq_true_iff.mpr ⟨hp,List.all_eq_true.mpr ?_⟩
  intro a ha
  change (!(marks.expand ell).contains (subtractMod (a^3) a ell))=true
  rw [expanded_test marks ell (subtractMod (a^3) a ell) (Nat.mod_lt _ he)]
  exact List.all_eq_true.mp hxs a ha

def groupShape (ell : Nat) (g : ClaimGroup) : Bool :=
  decide (0<g.d ∧ 0<g.lifts) && (dpow (25+24*g.lane) ell (g.d*g.lifts)==1)

def groupResidue (ell : Nat) (marks : Marks) (g : ClaimGroup) (e : Nat) : Bool :=
  decide (e<g.d) && (List.range g.lifts).all (fun j =>
    marks.test (subtractMod (dpow (25+24*g.lane) ell (e+g.d*j)) (25+24*g.lane) ell))

def groupCheck (ell : Nat) (marks : Marks) (g : ClaimGroup) : Bool :=
  groupShape ell g && g.residues.all (groupResidue ell marks g)

theorem grouped_claim_check (ell : Nat) (marks : Marks)
    (hl : 0<ell) (g : ClaimGroup) (e : Nat) (hm : e∈g.residues)
    (ok : groupCheck ell marks g=true) :
    claimCheck g.d ell (marks.expand ell) ⟨g.lane,g.d,e,g.lifts⟩=true := by
  obtain ⟨shape, allE⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hds, ht⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨he, allJ⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allE e hm)
  obtain ⟨hd, hls⟩ : 0<g.d ∧ 0<g.lifts := of_decide_eq_true hds
  unfold claimCheck
  refine Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨⟨hd,Nat.dvd_refl _,of_decide_eq_true he⟩,hls⟩,ht⟩,
      List.all_eq_true.mpr ?_⟩
  intro j hj
  change (marks.expand ell).contains (subtractMod (dpow (25+24*g.lane) ell (e+g.d*j)) (25+24*g.lane) ell)=true
  rw [expanded_test marks ell (subtractMod (dpow (25+24*g.lane) ell (e+g.d*j)) (25+24*g.lane) ell) (Nat.mod_lt _ hl)]
  exact List.all_eq_true.mp allJ j hj

structure CompactPack where
  ell : Nat
  marks : Marks
  groups : List ClaimGroup

def CompactPack.expand (v : CompactPack) : PeriodPack :=
  ⟨v.ell,v.marks.expand v.ell,v.groups⟩

def verifyGrouped (v : CompactPack) : Bool :=
  readyCompact v.ell v.marks && v.groups.all (groupCheck v.ell v.marks)

theorem grouped_expands (v : CompactPack) (hv : verifyGrouped v=true) :
    verify v.expand=true := by
  obtain ⟨hp, hgs⟩ := Bool.and_eq_true_iff.mp hv
  have hl : 0<v.ell := Nat.zero_lt_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1)
  refine Bool.and_eq_true_iff.mpr ⟨ready_expand _ _ hp, List.all_eq_true.mpr ?_⟩
  intro c mc
  change c∈v.groups.flatMap ClaimGroup.expand at mc
  obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp mc
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp he
  exact grouped_claim_check _ _ hl g e hm (List.all_eq_true.mp hgs g hg)

def checked (v : CompactPack) (hv : verifyGrouped v=true) : CheckedPeriod :=
  ⟨v.expand, grouped_expands v hv⟩

def dense1873Fixture : CompactPack := ⟨1873,.bits (2^918+2^1193+2^1220+2^1495),
  [⟨534,72,2,[10,56]⟩]⟩
def invalidOverlap : CompactPack := ⟨37,.bits (2^26+1),[⟨16,36,1,[34]⟩]⟩
def invalidPeriod : CompactPack := ⟨1873,.bits (2^918+2^1193+2^1220+2^1495),
  [⟨534,72,1,[10,56]⟩]⟩
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem dense1873_accepted : verifyGrouped dense1873Fixture=true := by decide +kernel
theorem overlap_rejected : verifyGrouped invalidOverlap=false := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem bad_period_rejected : verifyGrouped invalidPeriod=false := by decide +kernel

#print axioms expanded_test
#print axioms ready_expand
#print axioms grouped_claim_check
#print axioms grouped_expands
#print axioms dense1873_accepted
#print axioms overlap_rejected
#print axioms bad_period_rejected
end CubicForbiddenGroupBit
