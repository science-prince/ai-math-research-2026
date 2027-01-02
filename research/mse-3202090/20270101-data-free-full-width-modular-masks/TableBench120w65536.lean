import PowerTable
namespace TableBench120w65536
open CubicPowerTable
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    listMask 120 2944 65536 2 [⟨5,2,4⟩,⟨61,2,28⟩,⟨17,3,5⟩,⟨41,6,12⟩,⟨7,3,5⟩,⟨31,3,22⟩,⟨11,2,6⟩,⟨13,2,6⟩,⟨241,7,231⟩,⟨73,5,70⟩,⟨37,2,17⟩,⟨181,2,83⟩] % 4294967291=4124508613 := by decide +kernel
#print axioms exact_word_checksum
end TableBench120w65536
