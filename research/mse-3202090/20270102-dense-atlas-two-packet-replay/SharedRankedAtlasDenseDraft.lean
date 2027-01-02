import SharedRankedAtlasTwoPackets
namespace CubicDenseSharedAtlasDraft
open CubicCompactTail CubicCanonicalCubicMarks CubicRankedWitnessByte CubicSharedRankedAtlasPilot
def fallback : CheckedMark := checked 2 (by decide)
set_option maxRecDepth 90000 in
def denseAtlas : Array CheckedMark := #[
mark29,mark43,mark47,mark71,mark89,mark101,fallback,mark113,mark127,fallback,mark137,mark139,fallback,mark151,mark157,fallback,
fallback,fallback,mark191,mark193,mark197,fallback,mark211,mark223,fallback,fallback,fallback,fallback,mark257,mark277,mark281,mark283,
fallback,mark307,fallback,fallback,mark337,fallback,mark349,mark353,fallback,mark373,fallback,fallback,mark397,mark401,mark409,mark419,
fallback,fallback,mark433,fallback,fallback,mark449,fallback,fallback,fallback,fallback,mark487,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,mark571,mark577,mark593,fallback,fallback,fallback,fallback,mark631,fallback,fallback,fallback,fallback,mark673,
fallback,fallback,mark701,mark709,fallback,mark733,fallback,fallback,fallback,mark757,fallback,mark769,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,mark857,fallback,mark863,fallback,fallback,fallback,fallback,fallback,fallback,fallback,mark937,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,mark1009,fallback,mark1021,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,mark1231,fallback,fallback,fallback,fallback,mark1291,mark1297,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
mark1609,mark1621,fallback,fallback,fallback,fallback,fallback,mark1693,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,mark1801,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,mark3001,fallback,fallback,fallback,fallback,fallback,mark3061,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,mark4621,fallback,fallback,fallback,
fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,
fallback,mark4861,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback,fallback
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem packet104Dense : check 2944 104 denseAtlas dictionary CubicPhase104mod360.keys0 92 0x3ee0e1e0074f67e00205e1724f5927950145e28ae08ce00516e09a0ce20c2044a2430d42e15802e6e063e1f4e0c0e00287e1a7e1807221e29aa7e1020244e24f0ee02eb1e051e152e1c8e00b79e2a2a6e0417221e2184f9ae4e1053b = true := by decide +kernel
#print axioms packet104Dense

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem packet200Dense : check 2944 200 denseAtlas dictionary GroupCoarse200.ks0 118 0xb9e001010200070001032e96e11b967cb8e0dee18606010205000001031c207f852644b5e2668c5e810fe23b72e13a9d31e007e12db8e013201dbae121900404000007170003f7e1337be22155e02606118a6002070201050500034f14061cbfe13b307ee067e13fe1626808010169040000050318e1 = true := by decide +kernel
#print axioms packet200Dense

end CubicDenseSharedAtlasDraft
