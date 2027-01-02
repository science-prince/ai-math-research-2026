import FullRankedAtlas
import FastPeriodicScreen
import FastPeriodicData
import TieredWholeGrid
import FastKeys
import CoarsePackedData
import PrefixEntire2944
import FullPrimeScreen
import NextCover136

namespace CubicCompleteFast136
open CubicFullRankedAtlas CubicTieredWholeGrid CubicFastKeys CubicInitPhaseBlock
set_option maxRecDepth 100000
set_option maxHeartbeats 900000000

def baseWord : Nat := CubicPrimeStrips.primeScreenFull.bits

def caches : List CubicPackedPower.CheckedCache := CubicPacked360Fixture.atlas ++ CubicFastPeriodicData.extra136

def live : Nat := CubicFastPeriodicScreen.combine 2944 8554514 360 136 baseWord caches

def keys : List Nat := positionsFast 24 live

set_option profiler true in
theorem count : keys.length=8012 := by decide +kernel

#print axioms count
end CubicCompleteFast136
