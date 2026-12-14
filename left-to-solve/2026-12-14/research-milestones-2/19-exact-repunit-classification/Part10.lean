import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s3200 : span 3200 3220 := sound _ _ [6, 31, 6, 19219, 6, 781, 6, 31, 6, 52049981, 6, 305175781, 6, 31, 6, 781, 6, 10821989, 6, 31] rfl (by decide +kernel)
theorem s3220 : span 3220 3240 := sound _ _ [6, 0, 6, 12207031, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 2775557561562891351059079170227050781, 6, 781, 6, 31, 6, 11368683772161602973937988281] rfl (by decide +kernel)
theorem s3240 : span 3240 3260 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 190734863281, 6, 31, 6, 0, 6, 32531, 6, 31, 6, 0, 6, 136879] rfl (by decide +kernel)
theorem s3260 : span 3260 3280 := sound _ _ [6, 31, 6, 305175781, 6, 781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 781, 6, 46566128730773925781, 6, 31] rfl (by decide +kernel)
theorem s3280 : span 3280 3300 := sound _ _ [6, 190734863281, 6, 19531, 6, 31, 6, 4768371582031, 6, 12207031, 6, 31, 6, 18189894035458564758300781, 6, 781, 6, 31, 6, 6599] rfl (by decide +kernel)
theorem s3300 : span 3300 3320 := sound _ _ [6, 139566281, 6, 31, 6, 781, 6, 0, 6, 31, 6, 19531, 6, 99391, 6, 31, 6, 1164153218269348144531, 6, 0] rfl (by decide +kernel)
theorem s3320 : span 3320 3340 := sound _ _ [6, 31, 6, 598141, 6, 781, 6, 31, 6, 6659, 6, 0, 6, 31, 6, 781, 6, 177635683940025046467781066894531, 6, 31] rfl (by decide +kernel)
theorem s3340 : span 3340 3360 := sound _ _ [6, 305175781, 6, 120349, 6, 31, 6, 0, 6, 190734863281, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 6719] rfl (by decide +kernel)
theorem s3360 : span 3360 3380 := sound _ _ [6, 94109, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 1584160999, 6, 0, 6, 31, 6, 12207031, 6, 1164153218269348144531] rfl (by decide +kernel)
theorem s3380 : span 3380 3400 := sound _ _ [6, 31, 6, 190734863281, 6, 781, 6, 31, 6, 6779, 6, 0, 6, 31, 6, 781, 6, 284217094304040074348449707031, 6, 31] rfl (by decide +kernel)
theorem s3400 : span 3400 3407 := sound _ _ [6, 4768371582031, 6, 11368683772161602973937988281, 6, 31, 6] rfl (by decide +kernel)
theorem range10 : span 3200 3407 := (combine (combine (combine s3200 s3220) (combine s3240 (combine s3260 s3280))) (combine (combine s3300 (combine s3320 s3340)) (combine s3360 (combine s3380 s3400))))
#print axioms range10
end VerifiedTen
