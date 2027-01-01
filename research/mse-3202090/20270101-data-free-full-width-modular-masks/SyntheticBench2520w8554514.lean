import SyntheticPeriods
namespace SyntheticBench2520w8554514
open CubicSyntheticPeriods
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    blockSyntheticMask 2520 2944 8554514 1928 [5, 7, 13, 17, 19, 31, 37, 41, 61, 71, 73, 127, 181, 211, 241, 421, 631] % 4294967291=1786588277 := by decide +kernel
#print axioms exact_word_checksum
end SyntheticBench2520w8554514
