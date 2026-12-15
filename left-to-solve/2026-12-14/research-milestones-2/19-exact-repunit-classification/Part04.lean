import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s1280 : span 1280 1300 := sound _ _ [6, 31, 6, 123169, 6, 781, 6, 31, 6, 2579, 6, 12911, 6, 31, 6, 781, 6, 5189, 6, 31] rfl (by decide +kernel)
theorem s1300 : span 1300 1320 := sound _ _ [6, 0, 6, 0, 6, 31, 6, 33111539, 6, 19531, 6, 31, 6, 305175781, 6, 781, 6, 31, 6, 0] rfl (by decide +kernel)
theorem s1320 : span 1320 1340 := sound _ _ [6, 7764839, 6, 31, 6, 781, 6, 5309, 6, 31, 6, 12207031, 6, 1164153218269348144531, 6, 31, 6, 19531, 6, 305175781] rfl (by decide +kernel)
theorem s1340 : span 1340 1360 := sound _ _ [6, 31, 6, 190734863281, 6, 781, 6, 31, 6, 4768371582031, 6, 19531, 6, 31, 6, 781, 6, 2980232238769531, 6, 31] rfl (by decide +kernel)
theorem s1360 : span 1360 1380 := sound _ _ [6, 10889, 6, 46566128730773925781, 6, 31, 6, 7414609, 6, 18189894035458564758300781, 6, 31, 6, 1963391, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s1380 : span 1380 1400 := sound _ _ [6, 5151131, 6, 31, 6, 781, 6, 4768371582031, 6, 31, 6, 305175781, 6, 19531, 6, 31, 6, 12207031, 6, 0] rfl (by decide +kernel)
theorem s1400 : span 1400 1420 := sound _ _ [6, 31, 6, 2980232238769531, 6, 781, 6, 31, 6, 2819, 6, 190734863281, 6, 31, 6, 781, 6, 305175781, 6, 31] rfl (by decide +kernel)
theorem s1420 : span 1420 1440 := sound _ _ [6, 19531, 6, 341521, 6, 31, 6, 47990011, 6, 0, 6, 31, 6, 0, 6, 781, 6, 31, 6, 2879] rfl (by decide +kernel)
theorem s1440 : span 1440 1460 := sound _ _ [6, 12207031, 6, 31, 6, 781, 6, 0, 6, 31, 6, 79337779, 6, 415559, 6, 31, 6, 1164153218269348144531, 6, 20647769] rfl (by decide +kernel)
theorem s1460 : span 1460 1480 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 305175781, 6, 26479, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s1480 : span 1480 1500 := sound _ _ [6, 0, 6, 68219, 6, 31, 6, 0, 6, 0, 6, 31, 6, 128399, 6, 781, 6, 31, 6, 2999] rfl (by decide +kernel)
theorem s1500 : span 1500 1520 := sound _ _ [6, 4768371582031, 6, 31, 6, 781, 6, 12207031, 6, 31, 6, 616489, 6, 190734863281, 6, 31, 6, 18189894035458564758300781, 6, 19531] rfl (by decide +kernel)
theorem s1520 : span 1520 1540 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 12207031, 6, 0, 6, 31, 6, 781, 6, 46566128730773925781, 6, 31] rfl (by decide +kernel)
theorem s1540 : span 1540 1560 := sound _ _ [6, 2980232238769531, 6, 9236399, 6, 31, 6, 19531, 6, 483289, 6, 31, 6, 962861, 6, 781, 6, 31, 6, 3119] rfl (by decide +kernel)
theorem s1560 : span 1560 1580 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 6269, 6, 31, 6, 0, 6, 12207031, 6, 31, 6, 4768371582031, 6, 0] rfl (by decide +kernel)
theorem s1580 : span 1580 1600 := sound _ _ [6, 31, 6, 838991, 6, 781, 6, 31, 6, 19531, 6, 18189894035458564758300781, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem range4 : span 1280 1600 := (combine (combine (combine (combine s1280 s1300) (combine s1320 s1340)) (combine (combine s1360 s1380) (combine s1400 s1420))) (combine (combine (combine s1440 s1460) (combine s1480 s1500)) (combine (combine s1520 s1540) (combine s1560 s1580))))
#print axioms range4
end VerifiedTen
