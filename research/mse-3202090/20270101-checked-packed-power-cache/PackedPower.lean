import PowerTable

namespace CubicPackedPower
open CubicPowerTable CubicSyntheticPeriods CubicPhaseTile CubicInitSharedPhase CubicInitPhaseRows CubicInitCachedImage CubicInitPhaseBlock

def fld (w bits i : Nat) : Nat := (w >>> (bits*i)) &&& widthMask bits

/-- Certify a data table once by its initial value and every recurrence.
    Represent the table as one kernel integer, not a repeated array build. -/
def wordCheck (l g bits w : Nat) : Bool :=
  (fld w bits 0==1%l) &&
    (List.range (l-2)).all (fun i=>fld w bits (i+1)==(fld w bits i*g)%l)

theorem field_spec (l g bits w i : Nat) (h : i<l-1) (ok : wordCheck l g bits w=true) :
    fld w bits i=g^i%l := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  induction i with
  | zero => simpa only [Nat.pow_zero] using beq_iff_eq.mp first
  | succ i ih =>
    have h₁ : i<l-1 := by omega
    have h₂ : i<l-2 := by omega
    have z := beq_iff_eq.mp (List.all_eq_true.mp rest i (List.mem_range.mpr h₂))
    rw [ih h₁,Nat.mod_mul_mod,←Nat.pow_succ] at z
    exact z

structure CheckedCache where
  modulus : Nat
  gen : Nat
  inv : Nat
  bits : Nat
  word : Nat
  image : Nat
  order_ok : 1<modulus ∧ fastPow gen modulus (modulus-1)=1
  powers_ok : wordCheck modulus gen bits word=true
  image_ok : image=cubicImage modulus

def indexed (c : CheckedCache) (a : Nat) : Nat :=
  fld c.word c.bits (a%(c.modulus-1))

theorem valid_period (c : CheckedCache) : c.gen^(c.modulus-1)%c.modulus=1 := by
  have w := c.order_ok.2
  rw [fastPow_eq,dpow_eq] at w
  exact w

theorem indexed_eq (c : CheckedCache) (a : Nat) :
    indexed c a=grab c.modulus (tab c.gen c.modulus) a := by
  have h := c.order_ok.1
  have cut : 0<c.modulus-1 := by omega
  rw [indexed,field_spec _ _ _ _ _ (Nat.mod_lt _ cut) c.powers_ok,
    grab_eq _ _ _ h (valid_period c)]
  exact (power_period _ _ _ _ h (valid_period c)).symm

def checkedSlot (D e a h r : Nat) (c : CheckedCache) : Bool :=
  (decide (0<h) && ((a*(D*h))%(c.modulus-1)==0) &&
      (qAt 0 r % c.modulus == indexed c a)) &&
  (List.range h).all (fun k =>
      !c.image.testBit (subtractMod (indexed c (a*(e+D*k))) (indexed c a) c.modulus))

theorem checkedSlot_eq (D e a h r : Nat) (c : CheckedCache) :
    checkedSlot D e a h r c=
       tableCheck D c.modulus e a h r (tab c.gen c.modulus) (cubicImage c.modulus) := by
  simp only [checkedSlot,tableCheck,c.image_ok,indexed_eq]

def packedSeed (D e : Nat) (c : CheckedCache) : Nat :=
  bitsOf id ((List.range (c.modulus-1)).filterMap fun a =>
    let q := indexed c a
    let r := llane c.modulus c.inv q
    if checkedSlot D e a (shortOrder D c.modulus a) r c then some r else none)

theorem packedSeed_eq (D e : Nat) (c : CheckedCache) :
    packedSeed D e c=tableSeed D c.modulus e c.gen c.inv := by
  have z : (decide (1<c.modulus) && (fastPow c.gen c.modulus (c.modulus-1)==1))=true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true c.order_ok.1,beq_iff_eq.mpr c.order_ok.2⟩
  unfold tableSeed packedSeed
  rw [if_pos z]
  simp only [checkedSlot_eq,indexed_eq]

def packedMask (D J w e : Nat) (c : CheckedCache) : Nat :=
  shifted c.modulus (packedSeed D e c) (CubicScopedCosetFinite.tileFuel w c.modulus) J w

theorem packedMask_sound (D J w e p m j : Nat) (c : CheckedCache) (hm : m%D=e)
    (h : (packedMask D J w e c).testBit j=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  apply tableMask_sound D J w e c.modulus c.gen c.inv p m j hm
  simpa only [packedMask,tableMask,packedSeed_eq] using h

def packedListMask (D J w e : Nat) (ls : List CheckedCache) : Nat :=
  ls.foldr (fun l a=>packedMask D J w e l ||| a) 0

theorem packedListMask_sound (D J w e p m j : Nat) (ls : List CheckedCache) (hm : m%D=e)
    (h : (packedListMask D J w e ls).testBit j=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  induction ls with
  | nil => simp [packedListMask] at h
  | cons a ls ih =>
    change (packedMask D J w e a ||| packedListMask D J w e ls).testBit j=true at h
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · exact packedMask_sound D J w e p m j a hm h
    · exact ih h

#print axioms field_spec
#print axioms indexed_eq
#print axioms checkedSlot_eq
#print axioms packedSeed_eq
#print axioms packedMask_sound
#print axioms packedListMask_sound
end CubicPackedPower

