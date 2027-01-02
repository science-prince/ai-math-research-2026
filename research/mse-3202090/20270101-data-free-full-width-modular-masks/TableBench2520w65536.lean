import PowerTable
namespace TableBench2520w65536
open CubicPowerTable
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    listMask 2520 2944 65536 1928 [⟨5,2,4⟩,⟨7,3,5⟩,⟨13,2,6⟩,⟨17,3,5⟩,⟨19,2,4⟩,⟨31,3,22⟩,⟨37,2,17⟩,⟨41,6,12⟩,⟨61,2,28⟩,⟨71,7,3⟩,⟨73,5,70⟩,⟨127,3,90⟩,⟨181,2,83⟩,⟨211,2,44⟩,⟨241,7,231⟩,⟨421,2,193⟩,⟨631,3,447⟩,⟨2521,17,2416⟩] % 4294967291=4047443465 := by decide +kernel
#print axioms exact_word_checksum
end TableBench2520w65536
