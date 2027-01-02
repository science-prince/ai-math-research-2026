import ScreenBlock0
import ScreenBlock1
import ScreenBlock2
import ScreenBlock3
import ScreenBlock4
import ScreenBlock5
import ScreenBlock6
import ScreenBlock7
import ScreenBlock8
import ScreenBlock9
import ScreenBlock10
import ScreenBlock11
import ScreenBlock12
import ScreenBlock13
import ScreenBlock14
import ScreenBlock15
import ScreenBlock16
namespace CubicPrimeStrips
open CubicScreenJoin CubicSavedPrimeScreen CubicInitPhaseBlock
set_option maxRecDepth 40000
set_option maxHeartbeats 45000000
def allParts : List (Part 2944 524288) := [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16]
theorem actualOffsets : allParts.map Part.slot=List.range 17 := by decide +kernel
def primeScreenFull : Screen 2944 8554514 := screenedUnion 2944 8554514 524288 17 allParts (by decide) (by decide) actualOffsets
theorem primeRetained (j : Nat) (hi : j<8554514) (h : NoFactors (qAt 2944 j)) :
    primeScreenFull.bits.testBit j=true := primeScreenFull.keeps j hi h
#print axioms actualOffsets
#print axioms primeRetained
end CubicPrimeStrips
