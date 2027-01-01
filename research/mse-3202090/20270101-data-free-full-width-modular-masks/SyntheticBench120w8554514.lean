import SyntheticPeriods
namespace SyntheticBench120w8554514
open CubicSyntheticPeriods
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    blockSyntheticMask 120 2944 8554514 2 [5, 61, 17, 41, 7, 31, 11, 13, 241, 73, 37, 181] % 4294967291=215029379 := by decide +kernel
#print axioms exact_word_checksum
end SyntheticBench120w8554514
