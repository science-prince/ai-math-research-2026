import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s1920 : span 1920 1940 := sound _ _ [6, 190734863281, 6, 31, 6, 781, 6, 11368683772161602973937988281, 6, 31, 6, 2097625991, 6, 0, 6, 31, 6, 305175781, 6, 19531] rfl (by decide +kernel)
theorem s1940 : span 1940 1960 := sound _ _ [6, 31, 6, 46566128730773925781, 6, 781, 6, 31, 6, 1337325841, 6, 23291039, 6, 31, 6, 781, 6, 4768371582031, 6, 31] rfl (by decide +kernel)
theorem s1960 : span 1960 1980 := sound _ _ [6, 18189894035458564758300781, 6, 305175781, 6, 31, 6, 19531, 6, 12207031, 6, 31, 6, 2900311, 6, 781, 6, 31, 6, 13298881] rfl (by decide +kernel)
theorem s1980 : span 1980 2000 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 79481, 6, 31, 6, 12207031, 6, 0, 6, 31, 6, 0, 6, 19991] rfl (by decide +kernel)
theorem s2000 : span 2000 2020 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 19531, 6, 67750591, 6, 31, 6, 781, 6, 10698169, 6, 31] rfl (by decide +kernel)
theorem s2020 : span 2020 2040 := sound _ _ [6, 284217094304040074348449707031, 6, 19531, 6, 31, 6, 0, 6, 105509, 6, 31, 6, 4768371582031, 6, 781, 6, 31, 6, 4079] rfl (by decide +kernel)
theorem s2040 : span 2040 2060 := sound _ _ [6, 305175781, 6, 31, 6, 781, 6, 2980232238769531, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 12207031, 6, 46566128730773925781] rfl (by decide +kernel)
theorem s2060 : span 2060 2080 := sound _ _ [6, 31, 6, 12379, 6, 781, 6, 31, 6, 4139, 6, 4768371582031, 6, 31, 6, 781, 6, 1164153218269348144531, 6, 31] rfl (by decide +kernel)
theorem s2080 : span 2080 2100 := sound _ _ [6, 0, 6, 708221, 6, 31, 6, 0, 6, 0, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 0] rfl (by decide +kernel)
theorem s2100 : span 2100 2120 := sound _ _ [6, 12207031, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 16889, 6, 0, 6, 31, 6, 46566128730773925781, 6, 305175781] rfl (by decide +kernel)
theorem s2120 : span 2120 2140 := sound _ _ [6, 31, 6, 12207031, 6, 781, 6, 31, 6, 4259, 6, 42871459, 6, 31, 6, 781, 6, 1175351, 6, 31] rfl (by decide +kernel)
theorem s2140 : span 2140 2160 := sound _ _ [6, 0, 6, 2541599, 6, 31, 6, 4768371582031, 6, 19531, 6, 31, 6, 0, 6, 781, 6, 31, 6, 190734863281] rfl (by decide +kernel)
theorem s2160 : span 2160 2180 := sound _ _ [6, 8363071, 6, 31, 6, 781, 6, 12207031, 6, 31, 6, 305175781, 6, 11368683772161602973937988281, 6, 31, 6, 19531, 6, 0] rfl (by decide +kernel)
theorem s2180 : span 2180 2200 := sound _ _ [6, 31, 6, 18189894035458564758300781, 6, 781, 6, 31, 6, 12207031, 6, 19531, 6, 31, 6, 781, 6, 305175781, 6, 31] rfl (by decide +kernel)
theorem s2200 : span 2200 2220 := sound _ _ [6, 1164153218269348144531, 6, 13219, 6, 31, 6, 4422829, 6, 177635683940025046467781066894531, 6, 31, 6, 0, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s2220 : span 2220 2240 := sound _ _ [6, 39979, 6, 31, 6, 781, 6, 190734863281, 6, 31, 6, 2980232238769531, 6, 19531, 6, 31, 6, 187909, 6, 0] rfl (by decide +kernel)
theorem range6 : span 1920 2240 := (combine (combine (combine (combine s1920 s1940) (combine s1960 s1980)) (combine (combine s2000 s2020) (combine s2040 s2060))) (combine (combine (combine s2080 s2100) (combine s2120 s2140)) (combine (combine s2160 s2180) (combine s2200 s2220))))
#print axioms range6
end VerifiedTen
