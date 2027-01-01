import CachedPackedWholeGrid
import PackedPhase200Derived
namespace CubicPackedPhase200Cached
open CubicPackedWholeGrid CubicCachedPackedWholeGrid CubicGroupCoarseMarks CubicGroupFactorData
open CubicPacked360Fixture CubicInitPhaseBlock

def seedWords : List (Nat × Nat) := [(151, 0x3a10010000020508000020000000000044100), (101, 0x1000004000080000810000020), (433, 0x20248000880001000200100000000840040000000182000000022611000040020051020000008014000000001000000040804000000), (163, 0x1000000810000808040000000000000208200), (71, 0x10000800000010000), (193, 0x4000000000000000000018000091000000000002002002), (127, 0x100000000000400000800020100), (211, 0x4000000024000030000008080000000000004000), (29, 0x80000), (131, 0x800000800000000008000010000004), (313, 0x8000000000240000000000800000000000000000000000000000010091000000800002080020), (281, 0x1000004000000004000401010008000001000000008000000000000080000000000), (337, 0x1000020800000800000000008800000000400004000000000000d000000008020000), (577, 0x20400000000008000000000104001000002200000000009001020000000000200000000008000000000b000000000040000800000000000000000000001200000000080084a0080), (199, 0x40000000000010000210000000004000004000)]

set_option maxRecDepth 85000 in
set_option maxHeartbeats 150000000 in
theorem checkedSeeds : checkSeedTape 360 200 seedWords = true := by decide +kernel

def packedSeeds := closeSeedTape 360 200 seedWords checkedSeeds

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem exactCachedTail :
    checkPackets 2944 200 unionMarks CubicPackedPhase200Derived.stream
      (CubicFiniteSparseKeys.positions 24 (fastGrouped 360 2944 8554514 200 groups601 atlas packedSeeds)) = true :=
  by decide +kernel

theorem wholePhase (p m j : Nat) (hj : j < 8557458) (hm : m % 360 = 200)
    (hp : NoFactors (25 + 24*j)) : p^3 + (25+24*j) ≠ (25+24*j)^m + p := by
  by_cases pre : j < 2944
  · have h6 : m % 6 = 2 := by
      rw [← Nat.mod_mod_of_dvd m (show 6∣360 by decide),hm] <;> decide
    exact CubicCompletePrefix.first2944 p m j pre (Or.inl h6) hp
  · let i := j-2944
    have zi : qAt 2944 i = 25 + 24*j := by unfold qAt; omega
    rw [←zi] at hp ⊢
    exact fast_closes_live_window 2944 8554514 200 24 unionMarks CubicPackedPhase200Derived.stream
      groups601 atlas packedSeeds (by decide) exactCachedTail i p m (by omega) hm hp

#print axioms checkedSeeds
#print axioms exactCachedTail
#print axioms wholePhase
end CubicPackedPhase200Cached
