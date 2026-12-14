import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s2560 : span 2560 2580 := sound _ _ [6, 305175781, 6, 12207031, 6, 31, 6, 190734863281, 6, 19531, 6, 31, 6, 1164153218269348144531, 6, 781, 6, 31, 6, 0] rfl (by decide +kernel)
theorem s2580 : span 2580 2600 := sound _ _ [6, 46566128730773925781, 6, 31, 6, 781, 6, 305175781, 6, 31, 6, 13571659, 6, 15559, 6, 31, 6, 19531, 6, 2980232238769531] rfl (by decide +kernel)
theorem s2600 : span 2600 2620 := sound _ _ [6, 31, 6, 4768371582031, 6, 781, 6, 31, 6, 0, 6, 19531, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s2620 : span 2620 2640 := sound _ _ [6, 0, 6, 284217094304040074348449707031, 6, 31, 6, 18189894035458564758300781, 6, 12207031, 6, 31, 6, 0, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s2640 : span 2640 2660 := sound _ _ [6, 4768371582031, 6, 31, 6, 781, 6, 1526164909, 6, 31, 6, 12207031, 6, 19531, 6, 31, 6, 0, 6, 19330931] rfl (by decide +kernel)
theorem s2660 : span 2660 2680 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 190734863281, 6, 0, 6, 31, 6, 781, 6, 10709, 6, 31] rfl (by decide +kernel)
theorem s2680 : span 2680 2700 := sound _ _ [6, 19531, 6, 1169789, 6, 31, 6, 37619, 6, 23991259, 6, 31, 6, 0, 6, 781, 6, 31, 6, 5399] rfl (by decide +kernel)
theorem s2700 : span 2700 2720 := sound _ _ [6, 18189894035458564758300781, 6, 31, 6, 781, 6, 1542991, 6, 31, 6, 753659, 6, 0, 6, 31, 6, 12207031, 6, 0] rfl (by decide +kernel)
theorem s2720 : span 2720 2740 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 32749, 6, 8356861, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s2740 : span 2740 2760 := sound _ _ [6, 35709749, 6, 305175781, 6, 31, 6, 11368683772161602973937988281, 6, 82471, 6, 31, 6, 0, 6, 781, 6, 31, 6, 1164153218269348144531] rfl (by decide +kernel)
theorem s2760 : span 2760 2780 := sound _ _ [6, 12207031, 6, 31, 6, 781, 6, 3680691071, 6, 31, 6, 190734863281, 6, 177635683940025046467781066894531, 6, 31, 6, 20133251, 6, 19531] rfl (by decide +kernel)
theorem s2780 : span 2780 2800 := sound _ _ [6, 31, 6, 12207031, 6, 781, 6, 31, 6, 736134239, 6, 6865861, 6, 31, 6, 781, 6, 335641, 6, 31] rfl (by decide +kernel)
theorem s2800 : span 2800 2820 := sound _ _ [6, 22409, 6, 60225259, 6, 31, 6, 19531, 6, 2775557561562891351059079170227050781, 6, 31, 6, 46566128730773925781, 6, 781, 6, 31, 6, 5639] rfl (by decide +kernel)
theorem s2820 : span 2820 2840 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 12207031, 6, 31, 6, 4768371582031, 6, 169810021, 6, 31, 6, 0, 6, 190734863281] rfl (by decide +kernel)
theorem s2840 : span 2840 2860 := sound _ _ [6, 31, 6, 1108771, 6, 781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s2860 : span 2860 2880 := sound _ _ [6, 0, 6, 19531, 6, 31, 6, 177635683940025046467781066894531, 6, 4768371582031, 6, 31, 6, 305175781, 6, 781, 6, 31, 6, 3907004531] rfl (by decide +kernel)
theorem range8 : span 2560 2880 := (combine (combine (combine (combine s2560 s2580) (combine s2600 s2620)) (combine (combine s2640 s2660) (combine s2680 s2700))) (combine (combine (combine s2720 s2740) (combine s2760 s2780)) (combine (combine s2800 s2820) (combine s2840 s2860))))
#print axioms range8
end VerifiedTen
