import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s960 : span 960 980 := sound _ _ [6, 1164153218269348144531, 6, 31, 6, 781, 6, 5115431, 6, 31, 6, 4872479, 6, 19531, 6, 31, 6, 13679, 6, 12207031] rfl (by decide +kernel)
theorem s980 : span 980 1000 := sound _ _ [6, 31, 6, 2276629, 6, 781, 6, 31, 6, 2980232238769531, 6, 19401799, 6, 31, 6, 781, 6, 303089, 6, 31] rfl (by decide +kernel)
theorem s1000 : span 1000 1020 := sound _ _ [6, 19531, 6, 190734863281, 6, 31, 6, 4768371582031, 6, 10091, 6, 31, 6, 6079, 6, 781, 6, 31, 6, 2039] rfl (by decide +kernel)
theorem s1020 : span 1020 1040 := sound _ _ [6, 49009, 6, 31, 6, 781, 6, 305175781, 6, 31, 6, 2412541, 6, 6199, 6, 31, 6, 190734863281, 6, 10391] rfl (by decide +kernel)
theorem s1040 : span 1040 1060 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 2099, 6, 2249141, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s1060 : span 1060 1080 := sound _ _ [6, 594161, 6, 10631, 6, 31, 6, 12207031, 6, 10691, 6, 31, 6, 46566128730773925781, 6, 781, 6, 31, 6, 305175781] rfl (by decide +kernel)
theorem s1080 : span 1080 1100 := sound _ _ [6, 2980232238769531, 6, 31, 6, 781, 6, 4349, 6, 31, 6, 0, 6, 1202715341, 6, 31, 6, 0, 6, 19531] rfl (by decide +kernel)
theorem s1100 : span 1100 1120 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 0, 6, 12207031, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s1120 : span 1120 1140 := sound _ _ [6, 4768371582031, 6, 0, 6, 31, 6, 19531, 6, 304831, 6, 31, 6, 12207031, 6, 781, 6, 31, 6, 190734863281] rfl (by decide +kernel)
theorem s1140 : span 1140 1160 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 1164153218269348144531, 6, 31, 6, 9209, 6, 0, 6, 31, 6, 305175781, 6, 4768371582031] rfl (by decide +kernel)
theorem s1160 : span 1160 1180 := sound _ _ [6, 31, 6, 60703949, 6, 781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 781, 6, 12207031, 6, 31] rfl (by decide +kernel)
theorem s1180 : span 1180 1200 := sound _ _ [6, 909371, 6, 19531, 6, 31, 6, 0, 6, 46566128730773925781, 6, 31, 6, 0, 6, 781, 6, 31, 6, 12207031] rfl (by decide +kernel)
theorem s1200 : span 1200 1220 := sound _ _ [6, 12011, 6, 31, 6, 781, 6, 190734863281, 6, 31, 6, 19531, 6, 92189, 6, 31, 6, 1501393429, 6, 2980232238769531] rfl (by decide +kernel)
theorem s1220 : span 1220 1240 := sound _ _ [6, 31, 6, 31799, 6, 781, 6, 31, 6, 2459, 6, 6499681, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s1240 : span 1240 1260 := sound _ _ [6, 190734863281, 6, 12207031, 6, 31, 6, 46566128730773925781, 6, 12491, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 0] rfl (by decide +kernel)
theorem s1260 : span 1260 1280 := sound _ _ [6, 305175781, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 1164153218269348144531, 6, 4768371582031, 6, 31, 6, 0, 6, 15349] rfl (by decide +kernel)
theorem range3 : span 960 1280 := (combine (combine (combine (combine s960 s980) (combine s1000 s1020)) (combine (combine s1040 s1060) (combine s1080 s1100))) (combine (combine (combine s1120 s1140) (combine s1160 s1180)) (combine (combine s1200 s1220) (combine s1240 s1260))))
#print axioms range3
end VerifiedTen
