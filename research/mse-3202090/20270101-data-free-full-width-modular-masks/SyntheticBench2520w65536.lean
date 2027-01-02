import SyntheticPeriods
namespace SyntheticBench2520w65536
open CubicSyntheticPeriods
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    blockSyntheticMask 2520 2944 65536 1928 [5, 7, 13, 17, 19, 31, 37, 41, 61, 71, 73, 127, 181, 211, 241, 421, 631, 2521] % 4294967291=4047443465 := by decide +kernel
#print axioms exact_word_checksum
end SyntheticBench2520w65536
