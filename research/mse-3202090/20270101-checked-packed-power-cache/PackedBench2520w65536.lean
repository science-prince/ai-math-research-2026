import PackedFixture
namespace PackedBench2520w65536
open CubicPackedPower CubicPackedFixture
set_option maxRecDepth 48000
set_option maxHeartbeats 65000000
theorem same_mask_checksum : packedListMask 2520 2944 65536 1928 [field5,field7,field13,field17,field19,field31,field37,field41,field61,field71,field73,field127,field181,field211,field241,field421,field631,field2521] % 4294967291=4047443465 := by decide +kernel
#print axioms same_mask_checksum
end PackedBench2520w65536
