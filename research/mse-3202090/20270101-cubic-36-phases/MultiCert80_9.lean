import UnionMarks
namespace MultiCoarse80
open CubicSevenFinePhases CubicOneWholePhase CubicMultiCoarseMarks
set_option maxRecDepth 45000
set_option maxHeartbeats 42000000
def ks45 : List Nat := [8149255, 8151200, 8156209, 8156454, 8162380, 8164235, 8169849, 8175330, 8179554, 8182084, 8183379, 8184220, 8185410, 8193015, 8197030, 8200355, 8208314, 8210389, 8211404, 8222720, 8224995, 8225705, 8235005, 8235579, 8236615, 8239589, 8244724, 8244755, 8244885, 8250160, 8256120, 8256705, 8256760, 8258385, 8258749, 8263204, 8263880, 8264509, 8265535, 8277929, 8278565, 8284155, 8290434, 8290934, 8296710, 8297424, 8301175, 8304025, 8305809, 8305900, 8306125, 8306474, 8313905, 8317150, 8320054, 8325420, 8326610, 8332304, 8333669, 8336389, 8336515, 8341170, 8349790, 8351534]
def certs45 : List Decision360 := [.factor 263,.direct 12 1,.direct 14 3,.direct 187 1,.factor 5563,.factor 181,.factor 1709,.direct 21 1,.factor 2837,.direct 140 1,.factor 6619,.direct 83 1,.direct 10 1,.direct 44 1,.direct 16 1,.direct 94 1,.direct 53 1,.direct 12 1,.factor 2099,.factor 277,.factor 563,.direct 137 1,.factor 173,.direct 1 1,.factor 443,.factor 1447,.factor 263,.direct 81 1,.factor 281,.factor 389,.direct 139 1,.refine7 #[.period 3 1,.period 7 1,.period 69 1,.period 0 1,.period 0 1,.period 109 2,.period 109 2],.factor 331,.direct 10 1,.direct 36 1,.factor 173,.factor 1301,.factor 181,.direct 44 1,.factor 3803,.direct 12 1,.factor 191,.direct 124 1,.direct 14 1,.factor 4051,.factor 509,.direct 212 1,.direct 70 1,.direct 19 1,.direct 18 1,.direct 12 1,.factor 12907,.factor 223,.factor 859,.direct 11 1,.factor 4129,.direct 1 1,.direct 27 1,.factor 7121,.factor 179,.factor 1409,.factor 293,.factor 9091,.factor 2083]
theorem packet45 : checked360 2944 80 unionMarks ks45 certs45=true := by decide +kernel
def obj45 : CheckedCoarse 2944 80 := pack360 2944 80 unionMarks ks45 certs45 packet45
#print axioms packet45
def ks46 : List Nat := [8357949, 8359230, 8359794, 8365999, 8366100, 8366615, 8370874, 8373734, 8374644, 8386505, 8388889, 8395609, 8399855, 8400414, 8401545, 8401979, 8405885, 8410589, 8415724, 8425349, 8426924, 8428019, 8431264, 8431610, 8434784, 8436079, 8438309, 8442729, 8443419, 8445670, 8448350, 8449645, 8452180, 8452690, 8459200, 8461259, 8465164, 8465185, 8468675, 8471884, 8473799, 8474030, 8478479, 8479290, 8480859, 8482819, 8482980, 8488915, 8490375, 8490715, 8490970, 8491404, 8502474, 8506300, 8507829, 8511050, 8512649, 8512939, 8515894, 8517160, 8517469, 8519744, 8519880, 8523979]
def certs46 : List Decision360 := [.direct 0 1,.factor 419,.factor 2699,.direct 6 1,.factor 757,.direct 59 1,.direct 127 1,.factor 191,.factor 599,.direct 35 1,.direct 12 1,.factor 599,.direct 96 1,.factor 331,.factor 179,.direct 48 2,.factor 1583,.direct 1 1,.factor 3673,.factor 977,.factor 1201,.factor 719,.direct 3 1,.direct 8 1,.factor 541,.factor 8179,.refine7 #[.period 7 1,.period 21 1,.period 7 1,.period 1 1,.period 1 1,.period 1 1,.period 1 1],.direct 12 1,.factor 2347,.direct 171 1,.direct 27 1,.factor 9679,.factor 9719,.factor 6221,.direct 26 1,.direct 74 1,.direct 14 1,.factor 11149,.direct 200 1,.direct 65 2,.factor 4451,.direct 8 1,.factor 223,.direct 206 1,.direct 5 1,.factor 167,.direct 5 1,.factor 383,.direct 24 1,.direct 28 1,.direct 232 1,.direct 11 1,.factor 2689,.direct 12 1,.factor 577,.factor 2273,.factor 601,.direct 12 1,.factor 1889,.direct 4 1,.factor 307,.direct 5 1,.factor 3083,.factor 1021]
theorem packet46 : checked360 2944 80 unionMarks ks46 certs46=true := by decide +kernel
def obj46 : CheckedCoarse 2944 80 := pack360 2944 80 unionMarks ks46 certs46 packet46
#print axioms packet46
def ks47 : List Nat := [8532130, 8534584, 8535360, 8535445, 8537775, 8540824, 8544639, 8546049, 8549165, 8549620, 8549924, 8551730]
def certs47 : List Decision360 := [.factor 431,.direct 48 1,.factor 1327,.direct 12 1,.direct 10 1,.direct 133 2,.direct 8 1,.factor 8423,.factor 7417,.direct 21 1,.factor 2621,.direct 21 1]
theorem packet47 : checked360 2944 80 unionMarks ks47 certs47=true := by decide +kernel
def obj47 : CheckedCoarse 2944 80 := pack360 2944 80 unionMarks ks47 certs47 packet47
#print axioms packet47
end MultiCoarse80
