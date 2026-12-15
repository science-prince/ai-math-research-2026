import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s1600 : span 1600 1620 := sound _ _ [6, 0, 6, 19531, 6, 31, 6, 38569, 6, 1531769, 6, 31, 6, 0, 6, 781, 6, 31, 6, 32381] rfl (by decide +kernel)
theorem s1620 : span 1620 1640 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 532263289, 6, 31, 6, 19531, 6, 2980232238769531, 6, 31, 6, 186619, 6, 12207031] rfl (by decide +kernel)
theorem s1640 : span 1640 1660 := sound _ _ [6, 31, 6, 1164153218269348144531, 6, 781, 6, 31, 6, 190734863281, 6, 305175781, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s1660 : span 1660 1680 := sound _ _ [6, 12207031, 6, 49891, 6, 31, 6, 90019, 6, 0, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 2980232238769531] rfl (by decide +kernel)
theorem s1680 : span 1680 1700 := sound _ _ [6, 11368683772161602973937988281, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 4768371582031, 6, 0, 6, 31, 6, 1601969, 6, 57918911] rfl (by decide +kernel)
theorem s1700 : span 1700 1720 := sound _ _ [6, 31, 6, 305175781, 6, 781, 6, 31, 6, 0, 6, 46566128730773925781, 6, 31, 6, 781, 6, 190734863281, 6, 31] rfl (by decide +kernel)
theorem s1720 : span 1720 1740 := sound _ _ [6, 0, 6, 0, 6, 31, 6, 12207031, 6, 19531, 6, 31, 6, 2193979, 6, 781, 6, 31, 6, 18189894035458564758300781] rfl (by decide +kernel)
theorem s1740 : span 1740 1760 := sound _ _ [6, 153013009, 6, 31, 6, 781, 6, 17471, 6, 31, 6, 190734863281, 6, 2647031, 6, 31, 6, 19531, 6, 0] rfl (by decide +kernel)
theorem s1760 : span 1760 1780 := sound _ _ [6, 31, 6, 11368683772161602973937988281, 6, 781, 6, 31, 6, 46566128730773925781, 6, 19531, 6, 31, 6, 781, 6, 7109, 6, 31] rfl (by decide +kernel)
theorem s1780 : span 1780 1800 := sound _ _ [6, 305175781, 6, 1740209, 6, 31, 6, 0, 6, 39359, 6, 31, 6, 12207031, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s1800 : span 1800 1820 := sound _ _ [6, 882491, 6, 31, 6, 781, 6, 305175781, 6, 31, 6, 0, 6, 19531, 6, 31, 6, 2980232238769531, 6, 190734863281] rfl (by decide +kernel)
theorem s1820 : span 1820 1840 := sound _ _ [6, 31, 6, 364601, 6, 781, 6, 31, 6, 1164153218269348144531, 6, 0, 6, 31, 6, 781, 6, 12207031, 6, 31] rfl (by decide +kernel)
theorem s1840 : span 1840 1860 := sound _ _ [6, 19531, 6, 4768371582031, 6, 31, 6, 55411, 6, 284217094304040074348449707031, 6, 31, 6, 190734863281, 6, 781, 6, 31, 6, 12207031] rfl (by decide +kernel)
theorem s1860 : span 1860 1880 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 884959, 6, 31, 6, 884530219, 6, 11239, 6, 31, 6, 0, 6, 22549] rfl (by decide +kernel)
theorem s1880 : span 1880 1900 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 3779, 6, 1164153218269348144531, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s1900 : span 1900 1920 := sound _ _ [6, 91249, 6, 12207031, 6, 31, 6, 0, 6, 2980232238769531, 6, 31, 6, 0, 6, 781, 6, 31, 6, 4768371582031] rfl (by decide +kernel)
theorem range5 : span 1600 1920 := (combine (combine (combine (combine s1600 s1620) (combine s1640 s1660)) (combine (combine s1680 s1700) (combine s1720 s1740))) (combine (combine (combine s1760 s1780) (combine s1800 s1820)) (combine (combine s1840 s1860) (combine s1880 s1900))))
#print axioms range5
end VerifiedTen
