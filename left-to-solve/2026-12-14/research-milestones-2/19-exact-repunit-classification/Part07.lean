import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s2240 : span 2240 2260 := sound _ _ [6, 31, 6, 1493839, 6, 781, 6, 31, 6, 305175781, 6, 0, 6, 31, 6, 781, 6, 18189894035458564758300781, 6, 31] rfl (by decide +kernel)
theorem s2260 : span 2260 2280 := sound _ _ [6, 19531, 6, 1164153218269348144531, 6, 31, 6, 0, 6, 22691, 6, 31, 6, 1636561, 6, 781, 6, 31, 6, 284217094304040074348449707031] rfl (by decide +kernel)
theorem s2280 : span 2280 2300 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 0, 6, 31, 6, 46566128730773925781, 6, 13759, 6, 31, 6, 0, 6, 12207031] rfl (by decide +kernel)
theorem s2300 : span 2300 2320 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 46181, 6, 2491259, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s2320 : span 2320 2340 := sound _ _ [6, 12207031, 6, 2980232238769531, 6, 31, 6, 305175781, 6, 190734863281, 6, 31, 6, 0, 6, 781, 6, 31, 6, 4679] rfl (by decide +kernel)
theorem s2340 : span 2340 2360 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 0, 6, 31, 6, 0, 6, 305175781, 6, 31, 6, 0, 6, 19531] rfl (by decide +kernel)
theorem s2360 : span 2360 2380 := sound _ _ [6, 31, 6, 190734863281, 6, 781, 6, 31, 6, 2980232238769531, 6, 0, 6, 31, 6, 781, 6, 3494191, 6, 31] rfl (by decide +kernel)
theorem s2380 : span 2380 2400 := sound _ _ [6, 0, 6, 3288541, 6, 31, 6, 19531, 6, 382241, 6, 31, 6, 7753321, 6, 781, 6, 31, 6, 4799] rfl (by decide +kernel)
theorem s2400 : span 2400 2420 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 46566128730773925781, 6, 31, 6, 1200679, 6, 4768371582031, 6, 31, 6, 0, 6, 11368683772161602973937988281] rfl (by decide +kernel)
theorem s2420 : span 2420 2440 := sound _ _ [6, 31, 6, 145381, 6, 781, 6, 31, 6, 19531, 6, 12207031, 6, 31, 6, 781, 6, 24371, 6, 31] rfl (by decide +kernel)
theorem s2440 : span 2440 2460 := sound _ _ [6, 6371011, 6, 19531, 6, 31, 6, 719419, 6, 1164153218269348144531, 6, 31, 6, 12207031, 6, 781, 6, 31, 6, 4919] rfl (by decide +kernel)
theorem s2460 : span 2460 2480 := sound _ _ [6, 2980232238769531, 6, 31, 6, 781, 6, 838781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 34679, 6, 18189894035458564758300781] rfl (by decide +kernel)
theorem s2480 : span 2480 2500 := sound _ _ [6, 31, 6, 305175781, 6, 781, 6, 31, 6, 4768371582031, 6, 177635683940025046467781066894531, 6, 31, 6, 781, 6, 12207031, 6, 31] rfl (by decide +kernel)
theorem s2500 : span 2500 2520 := sound _ _ [6, 11368683772161602973937988281, 6, 0, 6, 31, 6, 2980232238769531, 6, 305175781, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 12207031] rfl (by decide +kernel)
theorem s2520 : span 2520 2540 := sound _ _ [6, 70589, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 0, 6, 190734863281, 6, 31, 6, 284217094304040074348449707031, 6, 25391] rfl (by decide +kernel)
theorem s2540 : span 2540 2560 := sound _ _ [6, 31, 6, 279731, 6, 781, 6, 31, 6, 5099, 6, 97494119, 6, 31, 6, 781, 6, 33010871, 6, 31] rfl (by decide +kernel)
theorem range7 : span 2240 2560 := (combine (combine (combine (combine s2240 s2260) (combine s2280 s2300)) (combine (combine s2320 s2340) (combine s2360 s2380))) (combine (combine (combine s2400 s2420) (combine s2440 s2460)) (combine (combine s2480 s2500) (combine s2520 s2540))))
#print axioms range7
end VerifiedTen
