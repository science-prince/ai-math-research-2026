import FastKeys
import SavedPrimeScreen

namespace CubicSelectedSeeds
open CubicFastKeys CubicPackedPower CubicPowerTable CubicPhaseTile CubicInitSharedPhase
open CubicInitPhaseRows CubicInitCachedImage CubicInitPhaseBlock CubicGridBitGate CubicSyntheticPeriods

structure Raw where
  cache : CheckedCache
  one : Nat
  two : Nat
  three : Nat

structure Tag where
  exponent : Nat
  period : Nat
  lane : Nat

/-- Decode only the periodic indices which the untrusted numerical certificate proposes to eliminate. -/
def tags (D h w : Nat) (c : CheckedCache) : List Tag :=
  let n := c.modulus-1
  let k := n / Nat.gcd (D*h) n
  (positionsFast 14 w).map fun b =>
    let a := k*b
    ⟨a,h,llane c.modulus c.inv (indexed c a)⟩

def expand (D : Nat) (r : Raw) : List Tag :=
  tags D 1 r.one r.cache ++ tags D 2 r.two r.cache ++ tags D 3 r.three r.cache

def check (D e : Nat) (r : Raw) : Bool :=
  (expand D r).all (fun t => checkedSlot D e t.exponent t.period t.lane r.cache)

def word (D : Nat) (r : Raw) : Nat := bitsOf id ((expand D r).map Tag.lane)

def tile (D J w : Nat) (r : Raw) : Nat := shifted r.cache.modulus (word D r)
    (CubicScopedCosetFinite.tileFuel w r.cache.modulus) J w

theorem tile_sound (D J w e i p m : Nat) (r : Raw) (ok : check D e r=true) (hm : m%D=e)
    (hit : (tile D J w r).testBit i=true) : p^3+qAt J i≠(qAt J i)^m+p := by
  unfold tile at hit
  rw [shifted_spec] at hit
  have marks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  obtain ⟨k,mk,eq⟩ := (bits_spec id ((expand D r).map Tag.lane) ((J+i)%r.cache.modulus)).mp marks
  obtain ⟨t,mem,kt⟩ := List.mem_map.mp mk
  have lane : t.lane=(J+i)%r.cache.modulus := kt.trans eq
  have v := List.all_eq_true.mp ok t mem
  rw [checkedSlot_eq] at v
  have prior := tableCheck_witness D r.cache.modulus e r.cache.gen t.exponent t.period t.lane
    r.cache.order_ok.1 (valid_period r.cache) v
  have congr : (qAt J i)%r.cache.modulus=(qAt 0 t.lane)%r.cache.modulus := by
    simp only [qAt,Nat.zero_add]
    rw [grid_mod_period,←lane]
  exact witness_sound p _ m D e 1 0 _ hm (by decide) (Nat.mod_one _)
    ((witness_q_congr D (qAt J i) (qAt 0 t.lane) e 1 0 ⟨r.cache.modulus,t.period⟩ congr).trans prior)

def allWords (D J w : Nat) (rs : List Raw) : Nat := rs.foldr (fun r a => tile D J w r ||| a) 0

theorem allWords_sound (D J w e i p m : Nat) (rs : List Raw) (ok : rs.all (check D e)=true)
    (hm : m%D=e) (hit : (allWords D J w rs).testBit i=true) : p^3+qAt J i≠(qAt J i)^m+p := by
  induction rs with
  | nil => simp [allWords] at hit
  | cons r rs ih =>
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change (tile D J w r ||| allWords D J w rs).testBit i=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
    rcases hit with q|q
    · exact tile_sound D J w e i p m r a hm q
    · exact ih b q

def live (D J w : Nat) (screen : Nat) (rs : List Raw) : Nat :=
  screen &&& unmarked w (allWords D J w rs)

theorem retained (D J w e i p m : Nat) (screen : Nat) (rs : List Raw)
    (hi : i<w) (hm : m%D=e) (ok : rs.all (check D e)=true) (primeBit : screen.testBit i=true)
    (H : p^3+qAt J i=(qAt J i)^m+p) : (live D J w screen rs).testBit i=true := by
  have z : (allWords D J w rs).testBit i=false := by
    cases t : (allWords D J w rs).testBit i with
    | false => rfl
    | true => exact False.elim ((allWords_sound D J w e i p m rs ok hm t) H)
  simp only [live,Nat.testBit_and,primeBit,unmarked_get _ _ _ hi,z,Bool.not_false,Bool.and_self]

#print axioms tile_sound
#print axioms allWords_sound
#print axioms retained
end CubicSelectedSeeds
