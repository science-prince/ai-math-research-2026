import GroupUnionMarks
namespace GroupCoarse8
open CubicSevenFinePhases CubicOneWholePhase CubicGroupCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks30 : List Nat := [8526954, 8529684, 8533030, 8535360, 8546049]
def certs30 : List Decision360 := [.direct 7 1,.factor 3853,.factor 6329,.factor 1327,.factor 8423]
theorem packet30 : checked360 2944 8 unionMarks ks30 certs30=true := by decide +kernel
def obj30 : CheckedCoarse 2944 8 := pack360 2944 8 unionMarks ks30 certs30 packet30
#print axioms packet30
end GroupCoarse8
