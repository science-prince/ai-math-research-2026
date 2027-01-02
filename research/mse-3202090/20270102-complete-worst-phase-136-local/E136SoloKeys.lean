import E136SoloData
import SelectedSeedData
import FullPrimeScreen
namespace CubicExact136Records
open CubicSelectedSeedData CubicSelectedSeeds CubicFastKeys CubicInitPhaseBlock
set_option maxRecDepth 150000
set_option maxHeartbeats 750000000

def e136live : Nat := live 360 2944 8554514 CubicPrimeStrips.primeScreenFull.bits select136

def computed : List Nat := positionsFast 24 e136live
set_option profiler true in
theorem keysEqualBool : (computed == allKeys) = true := by decide +kernel

theorem allComputed : computed=allKeys := beq_iff_eq.mp keysEqualBool

theorem member (p m i : Nat) (hi : i<8554514) (phase : m%360=136) (hp : NoFactors (qAt 2944 i))
    (H : p^3+qAt 2944 i=(qAt 2944 i)^m+p) : i∈allKeys := by
  have v := CubicSelectedSeeds.retained 360 2944 8554514 136 i p m
    CubicPrimeStrips.primeScreenFull.bits select136 hi phase checked136
    (CubicPrimeStrips.primeScreenFull.keeps i hi hp) H
  have k : i∈computed := (mem_positionsFast _ _ _).mpr ⟨by omega,v⟩
  simpa only [allComputed] using k

#print axioms allComputed
#print axioms member
end CubicExact136Records
