import PackedWholeGrid
import SeedCacheCover

namespace CubicCachedPackedWholeGrid
open CubicPackedWholeGrid CubicSeedCacheCover CubicSyntheticPeriods
open CubicCompactTail CubicInitPhaseBlock CubicFactorBands CubicPackedPower CubicGridBitGate

def checkSeedTape (D e : Nat) (ws : List (Nat × Nat)) : Bool :=
  ws.all (fun p => p.2 == seedSynthetic D p.1 e)

def closeSeedTape (D e : Nat) (ws : List (Nat × Nat)) (h : checkSeedTape D e ws = true) : List (Seed D e) :=
  ws.attach.map (fun p => fromSynthetic D e p.val.1 p.val.2
    (beq_iff_eq.mp (List.all_eq_true.mp h p.val p.property)))

def fastGrouped (D J w e : Nat) (gs : List FactorBand) (atlas : List CheckedCache)
    (ss : List (Seed D e)) : Nat :=
  groupedLive J w D e gs atlas &&& unmarked w (mask D J w e ss)

theorem fastGrouped_keeps (p m J w D e i : Nat) (gs : List FactorBand)
    (atlas : List CheckedCache) (ss : List (Seed D e))
    (hi : i < w) (hm : m % D = e) (hp : NoFactors (qAt J i))
    (H : p ^ 3 + qAt J i = (qAt J i) ^ m + p) :
    (fastGrouped D J w e gs atlas ss).testBit i = true := by
  have a := grouped_keeps p m J w D e i gs atlas hi hm hp H
  have b : (mask D J w e ss).testBit i = false := by
    cases hb : (mask D J w e ss).testBit i with
    | false => rfl
    | true => exact False.elim (maskSound D J w e p m i ss hm hb H)
  simp only [fastGrouped,Nat.testBit_and,a,unmarked_get w _ i hi,b,Bool.not_false,Bool.and_self]

theorem fast_closes_live_window (J w e depth : Nat) (marks : Array CheckedMark) (packs : List Packet)
    (gs : List FactorBand) (atlas : List CheckedCache) (ss : List (Seed 360 e)) (hw : w ≤ 2 ^ depth)
    (ok : checkPackets J e marks packs
      (CubicFiniteSparseKeys.positions depth (fastGrouped 360 J w e gs atlas ss)) = true)
    (i p m : Nat) (hi : i < w) (hm : m % 360 = e) (hp : NoFactors (qAt J i)) :
    p ^ 3 + qAt J i ≠ (qAt J i) ^ m + p := by
  intro H
  have h := fastGrouped_keeps p m J w 360 e i gs atlas ss hi hm hp H
  have mem := (CubicFiniteSparseKeys.mem_positions depth _ i).mpr ⟨Nat.lt_of_lt_of_le hi hw, h⟩
  exact packets_sound J e marks packs _ ok i p m mem hm hp H

#print axioms fastGrouped_keeps
#print axioms fast_closes_live_window
end CubicCachedPackedWholeGrid
