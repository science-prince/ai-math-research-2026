import GroupVerified
import ScopedBridge

namespace CubicSyntheticPeriods
open CubicPhaseTile CubicInitSharedPhase CubicInitPhaseRows CubicInitCachedImage CubicInitPhaseBlock

/-- Bounded binary modular exponentiation: the kernel never constructs
    the enormous unmodded power and no compiler axiom is involved. -/
def fastCore (q l : Nat) : Nat→Nat→Nat
  | 0,_ => 1%l
  | k+1,n =>
    let z := fastCore q l k (n/2)
    let sq := (z*z)%l
    if n%2=0 then sq else (sq*(q%l))%l

theorem fastCore_eq (q l k n : Nat) (h : n<2^k) :
    fastCore q l k n=q^n%l := by
  induction k generalizing n with
  | zero =>
    have hz : n=0 := by simpa using (show n<1 by simpa using h)
    subst n
    simp [fastCore]
  | succ k ih =>
    have h2 : n/2<2^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      rwa [←Nat.pow_succ]
    by_cases ev : n%2=0
    · simp only [fastCore,ih _ h2,if_pos ev,Nat.mul_mod_mod,Nat.mod_mul_mod]
      rw [←Nat.pow_add,show n/2+n/2=n by omega]
    · simp only [fastCore,ih _ h2,if_neg ev,Nat.mul_mod_mod,Nat.mod_mul_mod]
      rw [←Nat.pow_add,←Nat.pow_succ,show (n/2+n/2).succ=n by omega]

def fastPow (q l n : Nat) : Nat := fastCore q l (n.log2+1) n

theorem fastPow_eq (q l n : Nat) : fastPow q l n=dpow q l n :=
  (fastCore_eq q l _ n Nat.lt_log2_self).trans (dpow_eq q l n).symm

/-- The exact full cubic image word, not an unchecked list of missing values. -/
def cubicImage (l : Nat) : Nat :=
  bitsOf (fun a=>subtractMod (a^3) a l) (List.range l)

def fastImageHit (l I q m : Nat) : Bool :=
  I.testBit (subtractMod (fastPow q l m) q l)

theorem image_eq_pass (l q m : Nat) (hl : 0<l) :
    fastImageHit l (cubicImage l) q m=pass q l m := by
  unfold fastImageHit
  rw [fastPow_eq]
  apply Bool.eq_iff_iff.mpr
  change (cubicImage l).testBit (subtractMod (dpow q l m) q l)=true ↔
      (List.range l).any (fun a=>decide ((a^3+q%l)%l=(dpow q l m+a)%l))=true
  rw [cubicImage,bits_spec,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,eq⟩
    have z := (subtractMod_cross (a^3) a (dpow q l m) q l hl).mp eq
    refine ⟨a,ha,decide_eq_true ?_⟩
    rwa [Nat.add_mod_mod]
  · rintro ⟨a,ha,eq⟩
    have z : (a^3+q)%l=(dpow q l m+a)%l := by
      simpa only [Nat.add_mod_mod] using (of_decide_eq_true eq :
        (a^3+q%l)%l=(dpow q l m+a)%l)
    exact ⟨a,ha,(subtractMod_cross (a^3) a (dpow q l m) q l hl).mpr z⟩

def cycle (D l q : Nat) : Nat :=
  let r := fastPow q l D
  if r=1 then 1 else if (r*r)%l=1 then 2 else if (r*r*r)%l=1 then 3 else 0

def individual (D l I e q h : Nat) : Bool :=
  (decide (1<l ∧ 0<h ∧ (1:Nat)∣h) && (fastPow q l (D*h)==1)) &&
  (List.range (h/1)).all (fun r=> !fastImageHit l I q (e+D*(0+1*r)))

theorem individual_witness (D l e q h : Nat)
    (ok : individual D l (cubicImage l) e q h=true) :
    witnessOK D q e 1 0 ⟨l,h⟩=true := by
  have cast := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hl : 0<l := Nat.zero_lt_of_lt
    ((show 1<l ∧ 0<h ∧ (1:Nat)∣h from of_decide_eq_true cast).1)
  simpa only [witnessOK,goodLift,individual,fastPow_eq,image_eq_pass l _ _ hl] using ok

def laneReject (D l I e r : Nat) : Bool :=
  let q := qAt 0 r
  individual D l I e q (cycle D l q)

def seedSynthetic (D l e : Nat) : Nat :=
  let I := cubicImage l
  bitsOf id ((List.range l).filter (laneReject D l I e))

def spreadSynthetic (D J w e l : Nat) : Nat :=
  shifted l (seedSynthetic D l e) (CubicScopedCosetFinite.tileFuel w l) J w

theorem spread_sound (D J w e l p m j : Nat) (hm : m%D=e)
    (h : (spreadSynthetic D J w e l).testBit j=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  unfold spreadSynthetic at h
  rw [shifted_spec] at h
  have sq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨r,hr,rr⟩ := (bits_spec id _ _).mp sq
  change r=(J+j)%l at rr
  have pick := (List.mem_filter.mp hr).2
  let y := qAt 0 r
  have wy := individual_witness D l e y (cycle D l y) pick
  have same : (qAt J j)%l=y%l := by
    simp only [y,qAt,Nat.zero_add]
    rw [grid_mod_period,←rr]
  have wz := (witness_q_congr D (qAt J j) y e 1 0 ⟨l,cycle D l y⟩ same).trans wy
  exact witness_sound p _ m D e 1 0 _ hm (by decide) (Nat.mod_one _) wz

def blockSyntheticMask (D J w e : Nat) (ls : List Nat) : Nat :=
  ls.foldr (fun l a=>spreadSynthetic D J w e l ||| a) 0

theorem synthetic_mask_sound (D J w e p m j : Nat) (ls : List Nat) (hm : m%D=e)
    (h : (blockSyntheticMask D J w e ls).testBit j=true) :
    p^3+qAt J j≠(qAt J j)^m+p := by
  induction ls with
  | nil => simp [blockSyntheticMask] at h
  | cons l ls ih =>
    change (spreadSynthetic D J w e l ||| blockSyntheticMask D J w e ls).testBit j=true at h
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · exact spread_sound D J w e l p m j hm h
    · exact ih h

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

theorem big_numerical : fastPow 918274 6997 197553401=2393 := by decide +kernel
theorem available_sample : (spreadSynthetic 120 0 64 2 7).testBit 3=true := by decide +kernel
theorem known_missing_coarse : (spreadSynthetic 120 512 64 106 37).testBit 22=false := by decide +kernel
theorem same_q_fine_hit : (spreadSynthetic 360 512 64 106 37).testBit 22=true := by decide +kernel
theorem division_modulus_guard : (spreadSynthetic 120 0 64 2 1).testBit 3=false := by decide +kernel

#print axioms fastCore_eq
#print axioms fastPow_eq
#print axioms image_eq_pass
#print axioms individual_witness
#print axioms spread_sound
#print axioms synthetic_mask_sound
#print axioms big_numerical
#print axioms available_sample
#print axioms known_missing_coarse
#print axioms same_q_fine_hit
#print axioms division_modulus_guard
end CubicSyntheticPeriods

