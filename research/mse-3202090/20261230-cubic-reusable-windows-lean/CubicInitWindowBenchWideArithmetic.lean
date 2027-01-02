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


namespace CubicInitFactorWindows
open CubicPhaseTile

def atQ (j : Nat) := 25+24*j

def NoFactors (q : Nat) : Prop := ∀ a b : Nat, a*b=q → a=1∨b=1

structure FactorSeed where
  d : Nat
  residue : Nat
  fuel : Nat

def factorSeedOK (J0 : Nat) (r : FactorSeed) : Bool :=
  decide (1<r.d ∧ r.d<atQ J0 ∧ (atQ r.residue)%r.d=0)

def factorRow (J width : Nat) (r : FactorSeed) : Nat :=
  shifted r.d (2^r.residue) r.fuel J width

def compositeMask (J width : Nat) (rs : List FactorSeed) : Nat :=
  rs.foldr (fun r a=>factorRow J width r ||| a) 0

theorem factor_row_not_prime (J0 J w j : Nat) (r : FactorSeed)
    (start : J0≤J)
    (valid : factorSeedOK J0 r=true)
    (hit : (factorRow J w r).testBit j=true) :
    ¬NoFactors (atQ (J+j)) := by
  intro q
  have ⟨lo,hi,hr⟩ : 1<r.d ∧ r.d<atQ J0 ∧ (atQ r.residue)%r.d=0 :=
    of_decide_eq_true valid
  have hd : r.d ∣ atQ (J+j) :=
    one_factor_mask r.d r.residue r.fuel J w j hr hit
  have le : atQ J0 ≤ atQ (J+j) := by unfold atQ; omega
  obtain ⟨k,eq⟩ := hd
  rcases q r.d k eq.symm with a|b
  · omega
  · rw [b,Nat.mul_one] at eq
    omega

theorem composite_hit_not_prime (J0 J w j : Nat) (rs : List FactorSeed) (start : J0≤J)
    (valid : rs.all (factorSeedOK J0)=true)
    (hit : (compositeMask J w rs).testBit j=true) :
    ¬NoFactors (atQ (J+j)) := by
  induction rs with
  | nil => simp [compositeMask] at hit
  | cons r rs ih =>
     have ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
     change (factorRow J w r ||| compositeMask J w rs).testBit j=true at hit
     rw [Nat.testBit_or] at hit
     rcases Bool.or_eq_true_iff.mp hit with h|h
     · exact factor_row_not_prime J0 J w j r start a h
     · exact ih b h

theorem sound_composite_false (J0 J w j : Nat) (rs : List FactorSeed) (start : J0≤J)
    (valid : rs.all (factorSeedOK J0)=true) (hp : NoFactors (atQ (J+j))) :
    (compositeMask J w rs).testBit j=false := by
  cases h : (compositeMask J w rs).testBit j
  · rfl
  · exact False.elim ((composite_hit_not_prime J0 J w j rs start valid h) hp)

/-- Adjacent equal-width windows, with a possibly padded last window.
    Each member of a covered prefix lies in one exact quotient/remainder
    window; no per-base verifier is used in this joining theorem. -/
theorem prefix_from_windows (P : Nat→Prop) (B W R cap : Nat) (hw : 0<W)
    (top : cap≤B+R*W)
    (initial : ∀ i, i<B→P i)
    (windows : ∀ k<R, ∀ j<W, P (B+k*W+j)) :
    ∀ i<cap, P i := by
  intro i hi
  by_cases h : i<B
  · exact initial i h
  · have h0 : B≤i := Nat.le_of_not_lt h
    let z := i-B
    have hz : z<R*W := by
      change i-B<R*W
      omega
    have q : z/W<R := (Nat.div_lt_iff_lt_mul hw).mpr hz
    have rem : z%W<W := Nat.mod_lt _ hw
    have form : B+(z/W)*W+z%W=i := by
      calc
        _ = B+(z%W+W*(z/W)) := by
          rw [Nat.mul_comm (z/W) W,Nat.add_assoc,Nat.add_comm (W*(z/W)) (z%W)]
        _ = B+z := by rw [Nat.mod_add_div z W]
        _ = _ := Nat.add_sub_of_le h0
    exact form ▸ windows (z/W) q (z%W) rem

theorem q_below_675_cube_lattice (q : Nat)
    (ge : 25≤q) (grid : q%24=1) (lt : q<307546875) :
    ∃ j<12814453, q=atQ j := by
  have eq := Nat.mod_add_div q 24
  rw [grid] at eq
  refine ⟨q/24-1,?_,?_⟩
  · omega
  · unfold atQ
    omega

theorem bulk_675_geometry : 12814453≤1024+392*32768 := by decide +kernel
theorem bulk_previous_short : ¬(12814453≤1024+391*32768) := by decide +kernel

#print axioms factor_row_not_prime
#print axioms composite_hit_not_prime
#print axioms sound_composite_false
#print axioms prefix_from_windows
#print axioms q_below_675_cube_lattice
#print axioms bulk_675_geometry
#print axioms bulk_previous_short

def GoalAt (j : Nat) : Prop :=
  ∀ p m : Nat, NoFactors (atQ j) → (m%6=2∨m%6=4) →
    p^3+(atQ j)≠(atQ j)^m+p

/-- Exact finite reduction, not a validation of the remaining windows.
    There are 392 equal-width queries after the 1024-slot prefix; the
    last is padded above the analytic threshold. -/
theorem finite_675_from_complete_windows
    (initial : ∀ j<1024, GoalAt j)
    (blocks : ∀ k<392, ∀ j<32768, GoalAt (1024+k*32768+j))
    (p q m : Nat) (ge : 25≤q) (grid : q%24=1) (lt : q<307546875)
    (primeLike : NoFactors q) (phase : m%6=2∨m%6=4) :
    p^3+q≠q^m+p := by
  obtain ⟨j,jlim,qeq⟩ := q_below_675_cube_lattice q ge grid lt
  have known := prefix_from_windows GoalAt 1024 32768 392 12814453
    (by decide) bulk_675_geometry initial blocks j jlim
  rw [qeq] at primeLike ⊢
  exact known p m primeLike phase

def smallFactors : List FactorSeed := [⟨5,0,6⟩,⟨7,1,5⟩]
theorem smallFactorsReady : smallFactors.all (factorSeedOK 1024)=true := by decide +kernel
theorem sampleCompositeHit : (compositeMask 1024 128 smallFactors).testBit 1=true := by decide +kernel
theorem sampleCompositeSound : ¬NoFactors (atQ 1025) :=
  composite_hit_not_prime 1024 1024 128 1 smallFactors (by decide) smallFactorsReady sampleCompositeHit

#print axioms finite_675_from_complete_windows
#print axioms smallFactorsReady
#print axioms sampleCompositeHit
#print axioms sampleCompositeSound

end CubicInitFactorWindows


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


namespace CubicInitCertificateTree
open CubicInitSharedPhase

/-- The payload is untrusted. A leaf must prove a shared-g cover.
    A split must certify every residue in its complete lift. -/
inductive RejectCert where
  | cover (g : Nat) (ws : Array Witness)
  | split (children : List RejectCert)

def check : Nat→Nat→Nat→Nat→RejectCert→Bool
  | _, q, D, e, .cover g ws => coverOK D q e g ws
  | 0, _, _, _, .split _ => false
  | fuel+1, q, D, e, .split cs =>
      decide (0<cs.length) &&
      (List.range cs.length).all
        (fun j=>check fuel q (D*cs.length) (e+D*j)
          (cs[j]?.getD (.cover 0 #[])))

theorem check_sound (fuel p q m D e : Nat) (cert : RejectCert)
    (he : m%D=e) (ok : check fuel q D e cert=true) :
    p^3+q≠q^m+p := by
  induction fuel generalizing D e cert with
  | zero =>
      cases cert with
      | cover g ws => exact cover_sound p q m D e g ws he ok
      | split cs => exact False.elim (Bool.false_ne_true ok)
  | succ fuel ih =>
      cases cert with
      | cover g ws => exact cover_sound p q m D e g ws he ok
      | split cs =>
          have wp : (decide (0<cs.length) &&
            (List.range cs.length).all (fun j=>check fuel q (D*cs.length)
              (e+D*j) (cs[j]?.getD (.cover 0 #[]))))=true := ok
          obtain ⟨factor,children⟩ := Bool.and_eq_true_iff.mp wp
          have fp : 0<cs.length := of_decide_eq_true factor
          let j := m/D%cs.length
          have jm : j∈List.range cs.length := List.mem_range.mpr (Nat.mod_lt _ fp)
          have hLift : m%(D*cs.length)=e+D*j := by rw [Nat.mod_mul,he]
          exact ih (D*cs.length) (e+D*j) (cs[j]?.getD (.cover 0 #[])) hLift
            ((List.all_eq_true.mp children) j jm)

def mixedLowTree : RejectCert := .split [.cover 1 #[⟨97,2⟩], .cover 1 #[⟨17,1⟩]]
def mixedHighTree : RejectCert :=
  .split [.cover 1 #[⟨109,3⟩], .cover 1 #[⟨19,1⟩], .cover 1 #[⟨37,1⟩]]

theorem split_low_fixture : check 1 4993 120 82 mixedLowTree=true := by decide +kernel
theorem split_high_fixture : check 1 307546417 120 32 mixedHighTree=true := by decide +kernel
theorem empty_split_invalid : check 1 4993 120 82 (.split [])=false := by decide +kernel
theorem unfuelled_split_invalid : check 0 4993 120 82 mixedLowTree=false := by decide +kernel
theorem wrong_branch_count_invalid :
    check 1 4993 120 82 (.split [.cover 1 #[⟨97,2⟩]])=false := by decide +kernel

#print axioms check_sound
#print axioms split_low_fixture
#print axioms split_high_fixture
#print axioms empty_split_invalid
#print axioms unfuelled_split_invalid
#print axioms wrong_branch_count_invalid
end CubicInitCertificateTree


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


namespace CubicInitReusableWindows
open CubicPhaseTile CubicInitPhaseRows CubicInitSparseLanes CubicInitFactorWindows
open CubicInitCertificateTree

def alive (J depth e : Nat) (rows : Array (List PhaseRow)) (factors : List FactorSeed) : Nat :=
  let w := 2^depth
  widthMask w ^^^ (badMask J w e (rows.getD e []) ||| compositeMask J w factors)

def phaseCandidates (J depth e : Nat) (rows : Array (List PhaseRow))
    (factors : List FactorSeed) : List Nat :=
  offsets depth (alive J depth e rows factors)

def checkSeq (fuel J e : Nat) : List Nat→List RejectCert→Bool
  | [],[] => true
  | j::js,c::cs => check fuel (atQ (J+j)) 120 e c && checkSeq fuel J e js cs
  | _,_ => false

def checkWindowPhase (fuel J depth e : Nat) (rows : Array (List PhaseRow))
    (factors : List FactorSeed) (cert : List RejectCert) : Bool :=
  checkSeq fuel J e (phaseCandidates J depth e rows factors) cert

theorem checkSeq_mem (fuel J e j : Nat) (js : List Nat) (cs : List RejectCert)
    (m : j∈js) (h : checkSeq fuel J e js cs=true) :
    ∃ c : RejectCert, check fuel (atQ (J+j)) 120 e c=true := by
  induction js generalizing cs with
  | nil => simp at m
  | cons a as ih =>
    cases cs with
    | nil => simp [checkSeq] at h
    | cons c cs =>
      have z := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp m with same|later
      · cases same
        exact ⟨c,z.1⟩
      · exact ih cs later z.2

theorem live_of_equation (p m J0 J depth j : Nat)
    (rows : Array (List PhaseRow)) (factors : List FactorSeed)
    (start : J0≤J) (hj : j<2^depth)
    (phaseGood : tableGood 120 (rows.getD (m%120) [])=true)
    (factorsGood : factors.all (factorSeedOK J0)=true)
    (hp : NoFactors (atQ (J+j))) (H : p^3+atQ (J+j)=(atQ (J+j))^m+p) :
    j∈phaseCandidates J depth (m%120) rows factors := by
  have factorFalse := sound_composite_false J0 J (2^depth) j factors start factorsGood hp
  have phaseFalse : (badMask J (2^depth) (m%120) (rows.getD (m%120) [])).testBit j=false := by
    cases h : (badMask J (2^depth) (m%120) (rows.getD (m%120) [])).testBit j
    · rfl
    · exact False.elim ((table_sound p m 120 J (2^depth) j _ phaseGood h) H)
  apply (mem_offsets depth _ j).mpr
  refine ⟨hj,?_⟩
  unfold alive
  rw [Nat.testBit_xor,Nat.testBit_or,phaseFalse,factorFalse,widthMask,Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem one_phase_sound (fuel p m J0 J depth j : Nat)
    (rows : Array (List PhaseRow)) (factors : List FactorSeed) (cert : List RejectCert)
    (start : J0≤J) (hj : j<2^depth)
    (phaseGood : tableGood 120 (rows.getD (m%120) [])=true)
    (factorsGood : factors.all (factorSeedOK J0)=true)
    (hp : NoFactors (atQ (J+j)))
    (hcert : checkWindowPhase fuel J depth (m%120) rows factors cert=true) :
    p^3+atQ (J+j)≠(atQ (J+j))^m+p := by
  intro H
  have hm := live_of_equation p m J0 J depth j rows factors start hj phaseGood factorsGood hp H
  obtain ⟨c, hc⟩ := checkSeq_mem fuel J (m%120) j _ cert hm hcert
  exact (check_sound fuel p _ m 120 (m%120) c rfl hc) H

/-- Applicability to the entire exact 675 cutoff iff the data are supplied.
    Fixed tables are only assumed once. A phase checker uses exactly
    one slice, so the 392×40 independent certificates can be modular. -/
theorem finite_675_from_frozen_tables (fuel : Nat)
    (rows : Array (List PhaseRow)) (factors : List FactorSeed)
    (certs : Nat→Nat→List RejectCert)
    (initial : ∀ j<1024, GoalAt j)
    (phaseGood : ∀ e<120, tableGood 120 (rows.getD e [])=true)
    (factorsGood : factors.all (factorSeedOK 1024)=true)
    (checks : ∀ k<392, ∀ e<120, (e%6=2∨e%6=4) →
      checkWindowPhase fuel (1024+k*32768) 15 e rows factors (certs k e)=true)
    (p q m : Nat) (ge : 25≤q) (grid : q%24=1) (lt : q<307546875)
    (primeLike : NoFactors q) (phase : m%6=2∨m%6=4) :
    p^3+q≠q^m+p := by
  apply finite_675_from_complete_windows initial _ p q m ge grid lt primeLike phase
  intro k hk j hj p m hp hm
  have el : m%120<120 := Nat.mod_lt _ (by decide)
  have em : m%120%6=2∨m%120%6=4 := by
    rwa [Nat.mod_mod_of_dvd _ (show 6∣120 by decide)]
  exact one_phase_sound fuel p m 1024 (1024+k*32768) 15 j rows factors (certs k (m%120))
    (Nat.le_add_right _ _) hj (phaseGood _ el) factorsGood hp (checks k hk _ el em)

#print axioms checkSeq_mem
#print axioms live_of_equation
#print axioms one_phase_sound
#print axioms finite_675_from_frozen_tables

end CubicInitReusableWindows

namespace CubicInitWindowBenchmark
open CubicPhaseTile CubicInitSharedPhase CubicInitPhaseRows CubicInitFactorWindows CubicInitCertificateTree CubicInitReusableWindows
def benchmarkJ : Nat := 12813429
def rowsE16 : List PhaseRow := [
 ⟨16,7,4,[(3,1)]⟩,
 ⟨16,5,4,[(1,1),(2,1)]⟩,
 ⟨16,13,3,[(5,1),(10,1)]⟩,
 ⟨16,11,3,[(2,1),(5,1)]⟩,
 ⟨16,31,2,[(2,1),(10,1),(18,1),(22,1),(28,1)]⟩,
 ⟨16,41,2,[(0,1),(2,1),(6,1),(8,1),(9,1),(11,1),(22,1),(29,1),(30,1),(32,1),(33,1),(36,1),(37,1)]⟩,
 ⟨16,61,2,[(12,1),(15,1),(16,1),(19,1),(26,1),(27,1),(31,1),(33,1),(34,1),(35,1),(44,1),(45,1),(48,1),(50,1),(58,1)]⟩,
 ⟨16,29,2,[(19,1)]⟩,
 ⟨16,43,2,[(10,1),(24,1)]⟩,
 ⟨16,71,1,[(47,1),(63,1),(64,1)]⟩,
 ⟨16,37,2,[(2,1),(7,1),(21,1),(29,3),(35,1)]⟩,
 ⟨16,73,1,[(1,1),(9,1),(10,1),(19,1),(23,1),(26,1),(48,1),(54,1),(59,3)]⟩,
 ⟨16,127,1,[(8,3)]⟩,
 ⟨16,181,1,[(17,1),(18,1),(27,1),(30,3),(37,1),(39,1),(43,1),(45,1),(85,1),(114,1),(130,1),(135,1),(136,1),(149,1),(177,1),(178,3)]⟩,
 ⟨16,17,3,[(1,1),(6,1),(8,1),(14,1)]⟩,
 ⟨16,113,1,[(50,1),(108,1)]⟩,
 ⟨16,89,1,[(45,1),(79,1)]⟩,
 ⟨16,131,1,[(51,1),(95,1),(119,1)]⟩,
 ⟨16,157,1,[(78,1),(98,1)]⟩,
 ⟨16,97,1,[(2,1),(15,2),(19,1),(46,1),(65,1),(84,1),(88,2),(94,1)]⟩,
 ⟨16,109,1,[(8,1),(43,1),(69,1),(83,3),(94,1)]⟩,
 ⟨16,101,1,[(28,1),(31,1),(67,1),(68,1),(69,1)]⟩,
 ⟨16,151,1,[(8,1),(65,1),(68,1),(87,1),(93,1),(101,1),(131,1)]⟩,
 ⟨16,103,1,[(61,1)]⟩,
 ⟨16,137,1,[(85,1),(107,1),(123,1)]⟩,
 ⟨16,191,1,[(47,1)]⟩]

def allRowsE16 : Array (List PhaseRow) := Array.replicate 17 [] |>.set! 16 rowsE16

def commonFactors : List FactorSeed := [⟨5,0,4⟩,⟨7,1,4⟩,⟨11,4,3⟩,⟨13,6,3⟩,⟨17,11,3⟩,⟨19,14,3⟩,⟨23,21,2⟩,⟨29,5,2⟩,⟨31,8,2⟩,⟨37,19,2⟩,⟨41,28,2⟩,⟨43,33,2⟩,⟨47,44,2⟩,⟨53,10,2⟩,⟨61,32,2⟩,⟨67,52,1⟩,⟨71,67,1⟩,⟨73,2,1⟩,⟨109,58,1⟩,⟨113,79,1⟩,⟨127,36,1⟩,⟨137,96,1⟩,⟨149,30,1⟩,⟨197,40,1⟩,⟨199,57,1⟩,⟨233,164,1⟩,⟨239,228,1⟩,⟨367,106,1⟩,⟨379,299,1⟩,⟨809,572,1⟩,⟨1103,1056,1⟩,⟨1201,49,1⟩,⟨1249,51,1⟩,⟨1619,741,1⟩,⟨1699,1344,1⟩,⟨3167,3034,1⟩,⟨3989,830,1⟩,⟨6841,284,1⟩,⟨6947,3183,1⟩,⟨9643,7633,1⟩,⟨10093,5466,1⟩,⟨10159,2962,1⟩,⟨10601,7508,1⟩,⟨10711,3123,1⟩,⟨12781,6922,1⟩,⟨15991,4663,1⟩,⟨16993,707,1⟩]

def residualA : List RejectCert := [.cover 3 #[⟨19,3⟩,⟨37,3⟩,⟨19,3⟩],.cover 3 #[⟨37,3⟩,⟨73,3⟩,⟨181,3⟩]]

def residualB : List RejectCert := []

set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem tableReady16 : tableGood 120 (allRowsE16.getD 16 [])=true := by decide +kernel
theorem factorsReady : commonFactors.all (factorSeedOK 1024)=true := by decide +kernel
#print axioms tableReady16
#print axioms factorsReady

def rowsWide16 : List PhaseRow := [
 ⟨16,7,13,[(3,1)]⟩,
 ⟨16,5,13,[(1,1),(2,1)]⟩,
 ⟨16,13,12,[(5,1),(10,1)]⟩,
 ⟨16,11,12,[(2,1),(5,1)]⟩,
 ⟨16,31,11,[(2,1),(10,1),(18,1),(22,1),(28,1)]⟩,
 ⟨16,41,10,[(0,1),(2,1),(6,1),(8,1),(9,1),(11,1),(22,1),(29,1),(30,1),(32,1),(33,1),(36,1),(37,1)]⟩,
 ⟨16,61,10,[(12,1),(15,1),(16,1),(19,1),(26,1),(27,1),(31,1),(33,1),(34,1),(35,1),(44,1),(45,1),(48,1),(50,1),(58,1)]⟩,
 ⟨16,29,11,[(19,1)]⟩,
 ⟨16,43,10,[(10,1),(24,1)]⟩,
 ⟨16,71,9,[(47,1),(63,1),(64,1)]⟩,
 ⟨16,37,10,[(2,1),(7,1),(21,1),(29,3),(35,1)]⟩,
 ⟨16,73,9,[(1,1),(9,1),(10,1),(19,1),(23,1),(26,1),(48,1),(54,1),(59,3)]⟩,
 ⟨16,127,9,[(8,3)]⟩,
 ⟨16,181,8,[(17,1),(18,1),(27,1),(30,3),(37,1),(39,1),(43,1),(45,1),(85,1),(114,1),(130,1),(135,1),(136,1),(149,1),(177,1),(178,3)]⟩,
 ⟨16,17,11,[(1,1),(6,1),(8,1),(14,1)]⟩,
 ⟨16,113,9,[(50,1),(108,1)]⟩,
 ⟨16,89,9,[(45,1),(79,1)]⟩,
 ⟨16,131,8,[(51,1),(95,1),(119,1)]⟩,
 ⟨16,157,8,[(78,1),(98,1)]⟩,
 ⟨16,97,9,[(2,1),(15,2),(19,1),(46,1),(65,1),(84,1),(88,2),(94,1)]⟩,
 ⟨16,109,9,[(8,1),(43,1),(69,1),(83,3),(94,1)]⟩,
 ⟨16,101,9,[(28,1),(31,1),(67,1),(68,1),(69,1)]⟩,
 ⟨16,151,8,[(8,1),(65,1),(68,1),(87,1),(93,1),(101,1),(131,1)]⟩,
 ⟨16,103,9,[(61,1)]⟩,
 ⟨16,137,8,[(85,1),(107,1),(123,1)]⟩,
 ⟨16,191,8,[(47,1)]⟩]

def allRowsWide16 : Array (List PhaseRow) := Array.replicate 17 [] |>.set! 16 rowsWide16

def factorsWide : List FactorSeed := [⟨5,0,13⟩,⟨7,1,13⟩,⟨11,4,12⟩,⟨13,6,12⟩,⟨17,11,11⟩,⟨19,14,11⟩,⟨23,21,11⟩,⟨29,5,11⟩,⟨31,8,11⟩,⟨37,19,10⟩,⟨41,28,10⟩,⟨43,33,10⟩,⟨47,44,10⟩,⟨53,10,10⟩,⟨61,32,10⟩,⟨67,52,9⟩,⟨71,67,9⟩,⟨73,2,9⟩,⟨109,58,9⟩,⟨113,79,9⟩,⟨127,36,9⟩,⟨137,96,8⟩,⟨149,30,8⟩,⟨197,40,8⟩,⟨199,57,8⟩,⟨233,164,8⟩,⟨239,228,8⟩,⟨367,106,7⟩,⟨379,299,7⟩,⟨809,572,6⟩,⟨1103,1056,5⟩,⟨1201,49,5⟩,⟨1249,51,5⟩,⟨1619,741,5⟩,⟨1699,1344,5⟩,⟨3167,3034,4⟩,⟨3989,830,4⟩,⟨6841,284,3⟩,⟨6947,3183,3⟩,⟨9643,7633,3⟩,⟨10093,5466,3⟩,⟨10159,2962,3⟩,⟨10601,7508,3⟩,⟨10711,3123,3⟩,⟨12781,6922,2⟩,⟨15991,4663,2⟩,⟨16993,707,2⟩]

def expectedWideWord : Nat := 0x400000000000000000000000002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000008400000000000000000000000000000010000000002100000000000000000000000000020008000000000000004000000000040000000002200000000020000000000000000000000000000000800000000000010000000000000000000110000000000000000000000000000000020000000000000000000000000000000000000080000400000000000000000000020000000000000000000000400000000000000000000000000000000004000000000000100000000200002000000040000001000000000000000000001000000000008200000000000000000000008000000000000000000000000000000000000000000000000080000000000000000001000000000000210000000001000000800000000000000000000000000000000000001000000000110000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000002200000000000000000040000020000000000000000000000000100000000000000000000000000000008000000000000000000000100000000000000000000000000080000000000000000000000000000000000000000420000000000000000000000000000000000000000000200000000000000200000000000000000000000000000000000000000004001000000000000000040000000000000000000000000001080000000000000000000022000000000000000000400000008000000200000000000000000000000000000000000000000000000000000000000000804000000000000000000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000080000000000000004008000000000000000000000000000010000000000000000000000000040000800000000000000000000010000000000000000040000000000000000000000008001000000800000000000000000000000000200000000000000000000004000080000000004000000000000000000000000001000400000000000000000000000000000000000000000000000000000000000020000000000100000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000080020000008000000000000000000000000000000000080001000000000000000000000000000000004000000004000000000002000000000000000000000000000000000000000000000000000000000000000020000000000100000000000000100000000000000000000000000000000000080000001000000000000000000000000010000000001000000000000000000000001000000000000001000010004008000000000000000000000000000000000000200000000000000001000000000000000000010400000000000000000000200000000000000000000000000000000000000800000000040000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000020000000000000000004000000010800000000000000000000000000000400000000800000000000000000000000100000000000000000000002000000000000000000000000000000000400000000000000002000000000000040000020000000000000000000000000000000000200000000000000100002000400080000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000100000000000020000000800000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000042010000000000000000000000000000000000000010800000000000000000000000000000000000000000000000200000000010000010c0000000004000000000000000000004000000000000000000040000010000000040000000800000000000010000000000000200000000000000000000000002000000000000000000000000000000000000000000000000000000008000080020000000000000000000000000000000000000000000000002000000000000000000800000200004000000000000000000400000000000000000004000000000000000000000000000000010000000000000400800000000000000000008000000000000000001000000004000800000000000000000000000004000000000200080000000000000000000000000000000000000000000080000020000000004000000000000000000000000000000108000000000000000000000000000008000000000000000000000000000010001000000000000000000400000000040000000000000020000000000000800000000800000000000000000000000000000000000000000000000000800000000000000040000000000000000000010000000000000000000000002000000000000000004000000000000000000000000000000001000000000000000000000000000000000000000000000040000002080020004000000000000000000000000000000000000000000000000000100000004000000000000000000000000000000000000000000000000000008000000000001000000800000000000000000000000000000000000000000010000010000100000000000000000000000000040004200000008000000000000000000000000000000000000000800000000000000000000000100000000000000080010000000800000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000020000000000004000000000000000000000000000000000000000000000000000200000000000000000000080000000010000000000000000000000000000000000000000000000040000000080000040080020000100000000000000000000008000000000000000000080000000000000000000002000000000000000000000000000000000000000000020000000000000000000000000000000080010000000800000000000000000008000040000000000000000000002000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000200000000000000000000100000000000000000000000000000000000000000000000002000000000000000000000000000000080400002008040000000000000000008000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000100000000000080000000000000000000000000200000000000000000000000000000000000000000000000000000000000200000000001000000000000000000001000000000000400000000000000000004000000000000000000000000200000000000000000000008000000000000200000000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000040000400100000002000000000000000000000000000000010000000010000000840000000000000000100000000200000000000000000000084000040000000000400000000000000000000000000000000000000000000000000000000000000000200000000000000000001004000000000000000000000000002000010000000000000000800000000000000000000000000200000100000000000000000000008000000000000000001000000000000000000000000000000000000000000000000000000080000004000001000200040000000004000000000002000000000000000000200000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000200000200000000000000000000000000000000000000000004000000000000000000400000000000000000080000000000000000000800000002000000040000000000000000010000004000000000000000000000000020008000000000000000000000000000000000000018020000000800000000008000000000000000000000000000000400000000000000000000000000000000000000020000010000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000020000000000000000000001000000040000000000000000000000000000000000000004000000000000000000000080000000000000000000000000002000010000000000000010000000000100001000000000080000000000000000000000000020000000000000000000000000000000004010000000000000000000000000000000000000001000000000000000000000000008000000000000000000000000000000000000030000000000000000000000001000000000000000080200000000000000000004000000000000000000040000000000000000000000800000000000000000000000000000000000000000000000100000000000000000000000000000000001000000040000000000001000000000000000080000400000400000000000000000000000800000000000000020000000000000020000000000000000000000000000020000000000000000000000000000800000000000000040000001000000000000000000000000000000000000000000000004000000000000040000000000001002010000000200000100000000000000000000000000000000000000000000000040080020000000000000000000010000000000000100040000000000000000000000000000000000000000000000004401000000000000000000000000000000002000000000000000000000080000000000000000000080000000000000000200000000000040000000000000000100000000010000000000000400802100002000001000000000000000080000002100000000000000000000000000000000000000000000000000000000800000001000008000000000000000000000000000000000000000002000800000000000000000000020000000040000010804000000000000000000000000001000000400000000000000000008020000100000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000004001002000000000010000000000100000800000000000000000000000000000000000000000000000000000000000002000000000000000000800000000000000000000000002000400000000
theorem wideWordArithmetic :
    alive benchmarkJ 15 16 allRowsWide16 factorsWide=expectedWideWord := by decide +kernel
#print axioms wideWordArithmetic

end CubicInitWindowBenchmark
