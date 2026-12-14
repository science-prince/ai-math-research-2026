import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s320 : span 320 340 := sound _ _ [6, 31, 6, 190734863281, 6, 781, 6, 31, 6, 19531, 6, 0, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s340 : span 340 360 := sound _ _ [6, 12207031, 6, 19531, 6, 31, 6, 34911671, 6, 0, 6, 31, 6, 235099, 6, 781, 6, 31, 6, 719] rfl (by decide +kernel)
theorem s360 : span 360 380 := sound _ _ [6, 4768371582031, 6, 31, 6, 781, 6, 0, 6, 31, 6, 19531, 6, 2239, 6, 31, 6, 305175781, 6, 15919] rfl (by decide +kernel)
theorem s380 : span 380 400 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 179719, 6, 190734863281, 6, 31, 6, 781, 6, 0, 6, 31] rfl (by decide +kernel)
theorem s400 : span 400 420 := sound _ _ [6, 58161041, 6, 305175781, 6, 31, 6, 12207031, 6, 4909, 6, 31, 6, 19531, 6, 781, 6, 31, 6, 839] rfl (by decide +kernel)
theorem s420 : span 420 440 := sound _ _ [6, 14894981, 6, 31, 6, 781, 6, 19531, 6, 31, 6, 3449, 6, 25981, 6, 31, 6, 4768371582031, 6, 0] rfl (by decide +kernel)
theorem s440 : span 440 460 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 0, 6, 12207031, 6, 31, 6, 781, 6, 13711, 6, 31] rfl (by decide +kernel)
theorem s460 : span 460 480 := sound _ _ [6, 30083939, 6, 44449, 6, 31, 6, 2437741, 6, 19531, 6, 31, 6, 12207031, 6, 781, 6, 31, 6, 48859] rfl (by decide +kernel)
theorem s480 : span 480 500 := sound _ _ [6, 305175781, 6, 31, 6, 781, 6, 1949, 6, 31, 6, 111949, 6, 190734863281, 6, 31, 6, 19531, 6, 20959] rfl (by decide +kernel)
theorem s500 : span 500 520 := sound _ _ [6, 31, 6, 30181, 6, 781, 6, 31, 6, 1019, 6, 19531, 6, 31, 6, 781, 6, 12207031, 6, 31] rfl (by decide +kernel)
theorem s520 : span 520 540 := sound _ _ [6, 0, 6, 20921, 6, 31, 6, 190734863281, 6, 2980232238769531, 6, 31, 6, 305175781, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s540 : span 540 560 := sound _ _ [6, 3154031, 6, 31, 6, 781, 6, 5471, 6, 31, 6, 4768371582031, 6, 19531, 6, 31, 6, 634993369, 6, 305175781] rfl (by decide +kernel)
theorem s560 : span 560 580 := sound _ _ [6, 31, 6, 65309, 6, 781, 6, 31, 6, 1752521, 6, 5711, 6, 31, 6, 781, 6, 2309, 6, 31] rfl (by decide +kernel)
theorem s580 : span 580 600 := sound _ _ [6, 19531, 6, 12207031, 6, 31, 6, 328721, 6, 4768371582031, 6, 31, 6, 0, 6, 781, 6, 31, 6, 11981] rfl (by decide +kernel)
theorem s600 : span 600 620 := sound _ _ [6, 0, 6, 31, 6, 781, 6, 20639, 6, 31, 6, 305175781, 6, 0, 6, 31, 6, 0, 6, 1] rfl (by decide +kernel)
theorem s620 : span 620 640 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 190734863281, 6, 44171, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem range1 : span 320 640 := (combine (combine (combine (combine s320 s340) (combine s360 s380)) (combine (combine s400 s420) (combine s440 s460))) (combine (combine (combine s480 s500) (combine s520 s540)) (combine (combine s560 s580) (combine s600 s620))))
#print axioms range1
end VerifiedTen
