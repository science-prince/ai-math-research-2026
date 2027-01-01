import SyntheticPeriods
namespace SyntheticBench120w65536
open CubicSyntheticPeriods
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    blockSyntheticMask 120 2944 65536 2 [5, 61, 17, 41, 7, 31, 11, 13, 241, 73, 37, 181] % 4294967291=4124508613 := by decide +kernel
#print axioms exact_word_checksum
end SyntheticBench120w65536
