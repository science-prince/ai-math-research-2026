import Block
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem s0 : span 0 20 := sound _ _ [1, 1, 2, 1, 6, 11, 6, 1, 6, 31, 6, 1, 6, 1, 6, 31, 6, 409, 6, 191] rfl (by decide +kernel)
theorem s20 : span 20 40 := sound _ _ [6, 31, 6, 8971, 6, 781, 6, 31, 6, 59, 6, 1861, 6, 31, 6, 781, 6, 149, 6, 31] rfl (by decide +kernel)
theorem s40 : span 40 60 := sound _ _ [6, 0, 6, 0, 6, 31, 6, 1, 6, 19531, 6, 31, 6, 0, 6, 781, 6, 31, 6, 0] rfl (by decide +kernel)
theorem s60 : span 60 80 := sound _ _ [6, 8419, 6, 31, 6, 781, 6, 269, 6, 31, 6, 569, 6, 4853479, 6, 31, 6, 19531, 6, 0] rfl (by decide +kernel)
theorem s80 : span 80 100 := sound _ _ [6, 31, 6, 20515111, 6, 781, 6, 31, 6, 179, 6, 19531, 6, 31, 6, 781, 6, 389, 6, 31] rfl (by decide +kernel)
theorem s100 : span 100 120 := sound _ _ [6, 0, 6, 3709, 6, 31, 6, 6421, 6, 1091, 6, 31, 6, 2939, 6, 781, 6, 31, 6, 19531] rfl (by decide +kernel)
theorem s120 : span 120 140 := sound _ _ [6, 12207031, 6, 31, 6, 781, 6, 1, 6, 31, 6, 2621, 6, 19531, 6, 31, 6, 20551, 6, 0] rfl (by decide +kernel)
theorem s140 : span 140 160 := sound _ _ [6, 31, 6, 12207031, 6, 781, 6, 31, 6, 1, 6, 1175989, 6, 31, 6, 781, 6, 32029, 6, 31] rfl (by decide +kernel)
theorem s160 : span 160 180 := sound _ _ [6, 19531, 6, 4599209, 6, 31, 6, 18371, 6, 305175781, 6, 31, 6, 1039, 6, 781, 6, 31, 6, 359] rfl (by decide +kernel)
theorem s180 : span 180 200 := sound _ _ [6, 1, 6, 31, 6, 781, 6, 12207031, 6, 31, 6, 112691, 6, 0, 6, 31, 6, 0, 6, 53731] rfl (by decide +kernel)
theorem s200 : span 200 220 := sound _ _ [6, 31, 6, 19531, 6, 781, 6, 31, 6, 12207031, 6, 0, 6, 31, 6, 781, 6, 19531, 6, 31] rfl (by decide +kernel)
theorem s220 : span 220 240 := sound _ _ [6, 305175781, 6, 355909, 6, 31, 6, 0, 6, 2749, 6, 31, 6, 1318781, 6, 781, 6, 31, 6, 479] rfl (by decide +kernel)
theorem s240 : span 240 260 := sound _ _ [6, 79531, 6, 31, 6, 781, 6, 305175781, 6, 31, 6, 8325671, 6, 12207031, 6, 31, 6, 0, 6, 19531] rfl (by decide +kernel)
theorem s260 : span 260 280 := sound _ _ [6, 31, 6, 0, 6, 781, 6, 31, 6, 3229, 6, 64993931, 6, 31, 6, 781, 6, 37095841, 6, 31] rfl (by decide +kernel)
theorem s280 : span 280 300 := sound _ _ [6, 0, 6, 1699, 6, 31, 6, 19531, 6, 190734863281, 6, 31, 6, 1759, 6, 781, 6, 31, 6, 305175781] rfl (by decide +kernel)
theorem s300 : span 300 320 := sound _ _ [6, 19531, 6, 31, 6, 781, 6, 0, 6, 31, 6, 263729, 6, 229651231, 6, 31, 6, 34871, 6, 12207031] rfl (by decide +kernel)
theorem range0 : span 0 320 := (combine (combine (combine (combine s0 s20) (combine s40 s60)) (combine (combine s80 s100) (combine s120 s140))) (combine (combine (combine s160 s180) (combine s200 s220)) (combine (combine s240 s260) (combine s280 s300))))
#print axioms range0
end VerifiedTen
