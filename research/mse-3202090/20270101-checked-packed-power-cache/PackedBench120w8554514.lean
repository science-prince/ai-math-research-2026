import PackedFixture
namespace PackedBench120w8554514
open CubicPackedPower CubicPackedFixture
set_option maxRecDepth 48000
set_option maxHeartbeats 65000000
theorem same_mask_checksum : packedListMask 120 2944 8554514 2 [field5,field61,field17,field41,field7,field31,field11,field13,field241,field73,field37,field181] % 4294967291=215029379 := by decide +kernel
#print axioms same_mask_checksum
end PackedBench120w8554514
