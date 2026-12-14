import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s640 : span 640 660 := sound _ _ [6, 49999, 6, 0, 6, 31, 6, 226451, 6, 12207031, 6, 31, 6, 428369, 6, 781, 6, 31, 6, 1319] rfl (by decide +kernel)
theorem s660 : span 660 680 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 2980232238769531, 6, 31, 6, 12207031, 6, 313348801, 6, 31, 6, 0, 6, 19531] rfl (by decide +kernel)
theorem s680 : span 680 700 := sound _ _ [6, 31, 6, 1861859, 6, 781, 6, 31, 6, 305175781, 6, 393871, 6, 31, 6, 781, 6, 190734863281, 6, 31] rfl (by decide +kernel)
theorem s700 : span 700 720 := sound _ _ [6, 33506399, 6, 4768371582031, 6, 31, 6, 19531, 6, 432491, 6, 31, 6, 2980232238769531, 6, 781, 6, 31, 6, 1439] rfl (by decide +kernel)
theorem s720 : span 720 740 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 2909, 6, 31, 6, 190734863281, 6, 3166561, 6, 31, 6, 12207031, 6, 186229] rfl (by decide +kernel)
theorem s740 : span 740 760 := sound _ _ [6, 31, 6, 693479051, 6, 781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s760 : span 760 780 := sound _ _ [6, 6089, 6, 19531, 6, 31, 6, 305175781, 6, 7691, 6, 31, 6, 4639, 6, 781, 6, 31, 6, 4768371582031] rfl (by decide +kernel)
theorem s780 : span 780 800 := sound _ _ [6, 12207031, 6, 31, 6, 781, 6, 679969, 6, 31, 6, 19531, 6, 305175781, 6, 31, 6, 0, 6, 190734863281] rfl (by decide +kernel)
theorem s800 : span 800 820 := sound _ _ [6, 31, 6, 12207031, 6, 781, 6, 31, 6, 1619, 6, 111919, 6, 31, 6, 781, 6, 4768371582031, 6, 31] rfl (by decide +kernel)
theorem s820 : span 820 840 := sound _ _ [6, 6569, 6, 0, 6, 31, 6, 1034874721, 6, 0, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 10069] rfl (by decide +kernel)
theorem s840 : span 840 860 := sound _ _ [6, 46566128730773925781, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 2980232238769531, 6, 0, 6, 31, 6, 0, 6, 0] rfl (by decide +kernel)
theorem s860 : span 860 880 := sound _ _ [6, 31, 6, 5179, 6, 781, 6, 31, 6, 12207031, 6, 305175781, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s880 : span 880 900 := sound _ _ [6, 1099489, 6, 31537229, 6, 31, 6, 83582011, 6, 19531, 6, 31, 6, 4768371582031, 6, 781, 6, 31, 6, 46566128730773925781] rfl (by decide +kernel)
theorem s900 : span 900 920 := sound _ _ [6, 190734863281, 6, 31, 6, 781, 6, 1470872831, 6, 31, 6, 182201, 6, 12207031, 6, 31, 6, 19531, 6, 0] rfl (by decide +kernel)
theorem s920 : span 920 940 := sound _ _ [6, 31, 6, 305175781, 6, 781, 6, 31, 6, 1, 6, 19531, 6, 31, 6, 781, 6, 28111, 6, 31] rfl (by decide +kernel)
theorem s940 : span 940 960 := sound _ _ [6, 4008661, 6, 2980232238769531, 6, 31, 6, 13259, 6, 305175781, 6, 31, 6, 0, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem range2 : span 640 960 := (combine (combine (combine (combine s640 s660) (combine s680 s700)) (combine (combine s720 s740) (combine s760 s780))) (combine (combine (combine s800 s820) (combine s840 s860)) (combine (combine s880 s900) (combine s920 s940))))
#print axioms range2
end VerifiedTen
