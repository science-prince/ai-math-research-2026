import UnionMarks
namespace MultiCoarse260
open CubicSevenFinePhases CubicOneWholePhase CubicMultiCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks45 : List Nat := [8545440, 8549620, 8549924]
def certs45 : List Decision360 := [.direct 175 1,.direct 21 1,.factor 2621]
theorem packet45 : checked360 2944 260 unionMarks ks45 certs45=true := by decide +kernel
def obj45 : CheckedCoarse 2944 260 := pack360 2944 260 unionMarks ks45 certs45 packet45
#print axioms packet45
end MultiCoarse260
