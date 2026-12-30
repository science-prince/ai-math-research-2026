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


def exactMask (ell : Nat) : Nat :=
  bitsOf (fun u=>subtractMod (u^3) u ell) (List.range ell)

def fastPass (q ell m word : Nat) : Bool :=
  word.testBit (subtractMod (dpow q ell m) q ell)

theorem fastPass_true_iff (q ell m : Nat) (hl : 0<ell) :
    fastPass q ell m (exactMask ell)=true ↔ pass q ell m=true := by
  unfold fastPass exactMask pass
  rw [bits_spec,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_⟩
    apply decide_eq_true
    have e := (subtractMod_cross (a^3) a (dpow q ell m) q ell hl).mp h
    simpa only [Nat.add_mod_mod] using e
  · rintro ⟨a,ha,h⟩
    have e := of_decide_eq_true h
    refine ⟨a,ha, (subtractMod_cross (a^3) a (dpow q ell m) q ell hl).mpr ?_⟩
    simpa only [Nat.add_mod_mod] using e

theorem fastPass_eq (q ell m word : Nat) (hl : 0<ell) (h : word=exactMask ell) :
    fastPass q ell m word=pass q ell m := by
  rw [h]
  exact Bool.eq_iff_iff.mpr (fastPass_true_iff q ell m hl)

def cachedWitnessOK (D q e g j : Nat) (w : Witness) (word : Nat) : Bool :=
  (decide (1<w.ell ∧ 0<w.h ∧ g∣w.h) &&
    (dpow q w.ell (D*w.h)==1)) &&
  (List.range (w.h/g)).all
    (fun r => !(fastPass q w.ell (e+D*(j+g*r)) word))

theorem cachedWitness_eq (D q e g j : Nat) (w : Witness) (word : Nat)
    (hl : 0<w.ell) (h : word=exactMask w.ell) :
    cachedWitnessOK D q e g j w word=witnessOK D q e g j w := by
  unfold cachedWitnessOK witnessOK goodLift
  simp only [fastPass_eq _ _ _ _ hl h]

structure Entry where
  modulus : Nat
  bits : Nat

structure CachedWitness where
  idx : Nat
  h : Nat

def cacheOK (tbl : List Entry) : Bool :=
  tbl.all (fun v=>(decide (0<v.modulus) && (v.bits==exactMask v.modulus)))

def useWitness (tbl : List Entry) (D q e g j : Nat) (w : CachedWitness) : Bool :=
  match tbl[w.idx]? with
  | none => false
  | some v => cachedWitnessOK D q e g j ⟨v.modulus,w.h⟩ v.bits

def cacheCoverOK (tbl : List Entry) (D q e g : Nat) (ws : Array CachedWitness) : Bool :=
  decide (0<g) && (List.range g).all
    (fun j=>useWitness tbl D q e g j (ws.getD j ⟨tbl.length,0⟩))

theorem cached_cover_sound (tbl : List Entry) (p q m D e g : Nat)
    (ws : Array CachedWitness) (he : m%D=e) (allCache : cacheOK tbl=true)
    (ok : cacheCoverOK tbl D q e g ws=true) :
    p^3+q≠q^m+p := by
  obtain ⟨gg,all⟩ := Bool.and_eq_true_iff.mp ok
  have hg : 0<g := of_decide_eq_true gg
  let j := m/D%g
  have hJ : j∈List.range g := List.mem_range.mpr (Nat.mod_lt _ hg)
  have hcover := (List.all_eq_true.mp all) j hJ
  let w := ws.getD j ⟨tbl.length,0⟩
  have h' : useWitness tbl D q e g j w=true := hcover
  unfold useWitness at h'
  cases hV : tbl[w.idx]? with
  | none =>
      simp only [hV] at h'
      exact False.elim (Bool.false_ne_true h')
  | some v =>
      rw [hV] at h'
      have hm : v∈tbl := List.mem_of_getElem? hV
      obtain ⟨hL,hM⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp allCache) v hm)
      have hw := (cachedWitness_eq D q e g j ⟨v.modulus,w.h⟩ v.bits
        (of_decide_eq_true hL) (beq_iff_eq.mp hM)).symm.trans h'
      exact witness_sound p q m D e g j ⟨v.modulus,w.h⟩ he hg rfl hw

def sampleTable : List Entry := [⟨97,0x1ec9ff798f93cf27c67bfe4df⟩,⟨17,0x12fd3⟩,⟨109,0x17f7ec76a77751e2bbb95b8dfbfb⟩,⟨19,0x7666f⟩,⟨37,0x15fb9277eb⟩]
theorem sample_cache_ok : cacheOK sampleTable=true := by decide +kernel
theorem cached_low_mixed : cacheCoverOK sampleTable 120 4993 82 2 #[⟨0,4⟩,⟨1,2⟩]=true := by decide +kernel
theorem cached_high_mixed : cacheCoverOK sampleTable 120 307546417 32 3 #[⟨2,9⟩,⟨3,3⟩,⟨4,3⟩]=true := by decide +kernel
theorem invalid_table_index_fails :
    cacheCoverOK sampleTable 120 4993 82 2 #[⟨0,4⟩,⟨5,2⟩]=false := by decide +kernel
theorem missing_cached_phase_fails :
    cacheCoverOK sampleTable 120 307546417 32 3 #[⟨2,9⟩,⟨3,3⟩]=false := by decide +kernel

#print axioms fastPass_true_iff
#print axioms fastPass_eq
#print axioms cachedWitness_eq
#print axioms cached_cover_sound
#print axioms sample_cache_ok
#print axioms cached_low_mixed
#print axioms cached_high_mixed
#print axioms invalid_table_index_fails
#print axioms missing_cached_phase_fails
end CubicInitCachedImage


namespace CubicInitCachedRows
open CubicInitSharedPhase CubicInitPhaseRows CubicInitCachedImage

def rowFastOK (tbl : List Entry) (D : Nat) (r : PhaseRow) (idx : Nat) : Bool :=
  match tbl[idx]? with
  | none => false
  | some v =>
     (v.modulus==r.ell) &&
     r.lanes.all (fun a=>cachedWitnessOK D (25+24*a.1) r.e 1 0 ⟨v.modulus,a.2⟩ v.bits)

theorem rowFast_sound (tbl : List Entry) (D : Nat) (r : PhaseRow) (idx : Nat)
    (c : cacheOK tbl=true) (h : rowFastOK tbl D r idx=true) :
    rowGood D r=true := by
  unfold rowFastOK at h
  cases e : tbl[idx]? with
  | none =>
      simp only [e] at h
      exact False.elim (Bool.false_ne_true h)
  | some v =>
      rw [e] at h
      obtain ⟨aligned,parts⟩ := Bool.and_eq_true_iff.mp h
      have ve : v.modulus=r.ell := beq_iff_eq.mp aligned
      have vm : v∈tbl := List.mem_of_getElem? e
      obtain ⟨lpos,same⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp c) v vm)
      apply List.all_eq_true.mpr
      intro a ha
      have bit := (List.all_eq_true.mp parts) a ha
      rw [cachedWitness_eq D (25+24*a.1) r.e 1 0 ⟨v.modulus,a.2⟩ v.bits
        (of_decide_eq_true lpos) (beq_iff_eq.mp same),ve] at bit
      exact bit

def manyFastOK (tbl : List Entry) (D : Nat) : List PhaseRow→List Nat→Bool
  | [],[] => true
  | r::rs,i::is => rowFastOK tbl D r i && manyFastOK tbl D rs is
  | _,_ => false

theorem manyFast_sound (tbl : List Entry) (D : Nat) (rs : List PhaseRow) (is : List Nat)
    (c : cacheOK tbl=true) (h : manyFastOK tbl D rs is=true) :
    tableGood D rs=true := by
  induction rs generalizing is with
  | nil => rfl
  | cons r rs ih =>
      cases is with
      | nil => simp [manyFastOK] at h
      | cons i is =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        change ((rowGood D r)&&tableGood D rs)=true
        rw [rowFast_sound tbl D r i c h1,ih is h2]
        rfl

def groupedFastOK (tbl : List Entry) (D : Nat)
    (rs : Array (List PhaseRow)) (ids : Array (List Nat)) : Bool :=
  (List.range D).all (fun e=>manyFastOK tbl D (rs.getD e []) (ids.getD e []))

theorem groupedFast_sound (tbl : List Entry) (D : Nat)
    (rs : Array (List PhaseRow)) (ids : Array (List Nat))
    (c : cacheOK tbl=true) (h : groupedFastOK tbl D rs ids=true) :
    (List.range D).all (fun e=>tableGood D (rs.getD e []))=true := by
  apply List.all_eq_true.mpr
  intro e he
  exact manyFast_sound tbl D _ _ c ((List.all_eq_true.mp h) e he)

def tableSeven : List Entry := [⟨7,0x5b⟩]
theorem tableSevenGood : cacheOK tableSeven=true := by decide +kernel
theorem rowSevenFast : rowFastOK tableSeven 120 sample 0=true := by decide +kernel
theorem rowSevenSound : rowGood 120 sample=true :=
  rowFast_sound tableSeven 120 sample 0 tableSevenGood rowSevenFast

#print axioms rowFast_sound
#print axioms manyFast_sound
#print axioms groupedFast_sound
#print axioms tableSevenGood
#print axioms rowSevenFast
#print axioms rowSevenSound
end CubicInitCachedRows
