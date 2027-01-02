import ScopedBridge
namespace CubicScoped1024
open CubicForbiddenGroupBit CubicForbiddenBatch CubicPeriodicComposite CubicInitPhaseBlock
set_option maxRecDepth 25000
set_option maxHeartbeats 30000000
def pack5 : CompactPack := ⟨5,.bits 0xc,[⟨1,120,1,[2,4,8,10,14,16,20,22,26,28,32,34,38,40,44,46,50,52,56,58,62,64,68,70,74,76,80,82,86,88,92,94,98,100,104,106,110,112,116,118]⟩,⟨2,120,1,[4,8,16,20,28,32,40,44,52,56,64,68,76,80,88,92,100,104,112,116]⟩,⟨3,120,1,[2,10,14,22,26,34,38,46,50,58,62,70,74,82,86,94,98,106,110,118]⟩]⟩
theorem packet5_ok : verifyGrouped pack5=true := by decide +kernel
def pack7 : CompactPack := ⟨7,.bits 0x24,[⟨0,120,1,[2,8,14,20,26,32,38,44,50,56,62,68,74,80,86,92,98,104,110,116]⟩,⟨3,120,1,[2,4,8,10,14,16,20,22,26,28,32,34,38,40,44,46,50,52,56,58,62,64,68,70,74,76,80,82,86,88,92,94,98,100,104,106,110,112,116,118]⟩,⟨4,120,1,[2,8,14,20,26,32,38,44,50,56,62,68,74,80,86,92,98,104,110,116]⟩]⟩
theorem packet7_ok : verifyGrouped pack7=true := by decide +kernel
def pack11 : CompactPack := ⟨11,.bits 0x198,[⟨1,120,1,[4,10,14,20,34,40,44,50,64,70,74,80,94,100,104,110]⟩,⟨2,120,1,[4,14,16,26,34,44,46,56,64,74,76,86,94,104,106,116]⟩,⟨3,120,1,[4,10,14,20,34,40,44,50,64,70,74,80,94,100,104,110]⟩,⟨5,120,1,[4,14,16,26,34,44,46,56,64,74,76,86,94,104,106,116]⟩,⟨6,120,1,[10,20,40,50,70,80,100,110]⟩,⟨7,120,1,[2,4,14,22,32,34,44,52,62,64,74,82,92,94,104,112]⟩,⟨8,120,1,[4,8,10,14,20,28,34,38,40,44,50,58,64,68,70,74,80,88,94,98,100,104,110,118]⟩]⟩
theorem packet11_ok : verifyGrouped pack11=true := by decide +kernel
def pack13 : CompactPack := ⟨13,.bits 0x1212,[⟨1,120,1,[2,8,14,20,26,32,38,44,50,56,62,68,74,80,86,92,98,104,110,116]⟩,⟨2,120,1,[2,10,14,22,26,34,38,46,50,58,62,70,74,82,86,94,98,106,110,118]⟩,⟨3,120,1,[2,14,26,38,50,62,74,86,98,110]⟩,⟨4,120,1,[2,8,14,20,26,32,38,44,50,56,62,68,74,80,86,92,98,104,110,116]⟩,⟨5,120,1,[4,16,28,40,52,64,76,88,100,112]⟩,⟨7,120,1,[10,22,34,46,58,70,82,94,106,118]⟩,⟨9,120,1,[8,20,32,44,56,68,80,92,104,116]⟩,⟨10,120,1,[4,8,16,20,28,32,40,44,52,56,64,68,76,80,88,92,100,104,112,116]⟩]⟩
theorem packet13_ok : verifyGrouped pack13=true := by decide +kernel
def pack17 : CompactPack := ⟨17,.bits 0xd02c,[⟨0,120,1,[2,10,26,34,50,58,74,82,98,106]⟩,⟨1,120,1,[8,14,16,22,32,38,40,46,56,62,64,70,80,86,88,94,110,112,118]⟩,⟨4,120,1,[2,4,10,20,26,28,34,44,50,52,58,68,74,76,82,92,98,100,106,116]⟩,⟨5,120,1,[14,22,38,46,62,70,86,94,110,118]⟩,⟨6,120,1,[2,4,8,10,14,16,20,22,26,28,32,34,38,40,46,50,52,58,62,64,68,70,74,76,80,82,86,88,92,94,98,100,106,110,112,118]⟩,⟨7,120,2,[14,22,38,46,62,70,86,94,110,118]⟩,⟨8,120,1,[2,4,8,10,14,16,20,26,28,32,38,40,44,46,50,52,56,58,62,64,68,70,74,76,80,86,88,92,98,100,104,106,110,112,116,118]⟩,⟨14,120,1,[2,4,8,10,14,16,20,22,26,28,32,34,38,40,44,46,50,52,56,58,62,64,68,70,74,76,80,82,86,88,92,94,98,100,104,106,110,112,116,118]⟩,⟨15,120,2,[14,22,38,46,62,70,86,94,110,118]⟩]⟩
theorem packet17_ok : verifyGrouped pack17=true := by decide +kernel
def pack19 : CompactPack := ⟨19,.bits 0x8190,[⟨1,120,1,[2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116]⟩,⟨4,120,1,[2,14,26,32,38,50,56,62,74,86,92,98,110,116]⟩,⟨12,120,3,[2,8,20,26,32,38,44,50,56,62,68,80,86,92,98,104,110,116]⟩]⟩
theorem packet19_ok : verifyGrouped pack19=true := by decide +kernel
def pack29 : CompactPack := ⟨29,.listed [13,16],[⟨19,120,1,[4,8,16,28,32,40,44,52,56,64,68,76,88,92,100,104,112,116]⟩,⟨20,120,1,[22,46,70,82,94,106,118]⟩]⟩
theorem packet29_ok : verifyGrouped pack29=true := by decide +kernel
def pack31 : CompactPack := ⟨31,.bits 0x5061860a,[⟨1,120,1,[22,26,52,56,74,82,86,112,116]⟩,⟨2,120,1,[16,28,46,58,76,88,106,118]⟩,⟨3,120,1,[10,40,50,100]⟩,⟨4,120,1,[10,26,28,34,40,58,70,86,88,100,118]⟩,⟨5,120,1,[10,22,34,52,70,82,94,112]⟩,⟨6,120,1,[20,50,80,110]⟩,⟨7,120,1,[8,22,38,52,68,82,98,112]⟩,⟨9,120,1,[4,10,34,40,44,64,70,94,100,104]⟩,⟨10,120,1,[8,16,44,68,76,98,104]⟩,⟨11,120,1,[20,22,28,32,52,58,80,82,88,92,112,118]⟩,⟨12,120,1,[26,34,56,116]⟩,⟨14,120,1,[28,58,88,118]⟩,⟨15,120,1,[4,32,34,56,64,92,94,116]⟩,⟨16,120,1,[8,20,32,44,56,68,80,92,104,116]⟩,⟨18,120,1,[2,16,22,26,32,40,46,52,56,62,76,82,86,92,100,106,112,116]⟩,⟨19,120,1,[10,20,50,100]⟩,⟨21,120,1,[10,20,40,70,80,100]⟩,⟨22,120,1,[16,22,28,38,40,46,52,58,62,70,76,82,88,100,106,110,112,118]⟩,⟨23,120,1,[4,8,14,26,32,38,44,56,62,64,68,86,92,94,98,104,116]⟩,⟨24,120,1,[8,68]⟩,⟨26,120,1,[10,28,40,50,58,88,98,100,118]⟩,⟨27,120,1,[2,32,50,74,80,92,104]⟩,⟨28,120,1,[16,46,76,106,116]⟩]⟩
theorem packet31_ok : verifyGrouped pack31=true := by decide +kernel
def pack37 : CompactPack := ⟨37,.bits 0xa046d8814,[⟨2,120,1,[2,16,22,26,34,46,52,62,74,76,82,86,98,106,112]⟩,⟨3,120,1,[10,22,34,46,58,70,82,94,106,118]⟩,⟨4,120,1,[8,20,32,56,68,80,92,116]⟩,⟨7,120,1,[8,16,28,32,52,56,68,76,88,92,112,116]⟩,⟨9,120,3,[10,22,34,58,82,94,106]⟩,⟨21,120,1,[16,28,46,52,76,88,106,112]⟩,⟨29,120,3,[16,28,52,76,88,112]⟩,⟨31,120,1,[2,8,10,22,32,34,46,50,56,58,68,70,82,92,94,106,116,118]⟩,⟨35,120,1,[16,28,76,88]⟩]⟩
theorem packet37_ok : verifyGrouped pack37=true := by decide +kernel
def pack41 : CompactPack := ⟨41,.bits 0x1219a016612,[⟨0,120,1,[16,26,46,56,76,86,106,116]⟩,⟨1,120,1,[52,112]⟩,⟨2,120,1,[20,28,32,52,56,68,92,100,112,116]⟩,⟨4,120,1,[10,46,50,70,106,110]⟩,⟨5,120,1,[4,10,22,52,58,64,70,92]⟩,⟨6,120,1,[8,16,28,56,68,76,88,116]⟩,⟨7,120,1,[22,40,52,58,112,118]⟩,⟨8,120,1,[20,32,34,52,58,82,92,100,112]⟩,⟨9,120,1,[10,16,38,46,50,58,70,76,98,106,110,118]⟩,⟨10,120,1,[32,64,106,118]⟩,⟨11,120,1,[4,16,20,56,64,76,80,116]⟩,⟨12,120,1,[20,38,52,80,106,112,118]⟩,⟨13,120,1,[58,82]⟩,⟨14,120,1,[2,22,62,82]⟩,⟨17,120,1,[8,28,32,52,68,88,92,112]⟩,⟨18,120,1,[22,28,34,58,62,88,98,106,112]⟩,⟨19,120,1,[76,88,100]⟩,⟨20,120,1,[10,52,76,92]⟩,⟨21,120,1,[34,94]⟩,⟨22,120,1,[16,52,76,112]⟩,⟨23,120,1,[4,20,28,44,68,76,100]⟩,⟨24,120,1,[28,52,76,100]⟩,⟨25,120,1,[10,34,70,94]⟩,⟨26,120,1,[10,76,106]⟩,⟨27,120,1,[8,40,76,80,88,118]⟩,⟨29,120,1,[16,28,46,52,56,58,64,68,92,98,100]⟩,⟨30,120,1,[16,46,82,106]⟩,⟨31,120,1,[52,112]⟩,⟨32,120,1,[8,16,32,40,56,64,80,88,104,112]⟩,⟨33,120,1,[16,64,88,112]⟩,⟨34,120,1,[2,22,28,68,82,106]⟩,⟨35,120,1,[8,28,58,68,88,98,118]⟩,⟨36,120,1,[16,32,40,56,70,80,110,112]⟩,⟨37,120,1,[16,22,28,58,82,118]⟩,⟨38,120,1,[2,14,38,46,52,82,94,118]⟩]⟩
theorem packet41_ok : verifyGrouped pack41=true := by decide +kernel
def pack43 : CompactPack := ⟨43,.listed [2,29],[⟨10,120,1,[4,10,16,28,34,40,46,58,64,70,76,88,94,100,106,118]⟩,⟨24,120,1,[8,32,76,88,112,116]⟩]⟩
theorem packet43_ok : verifyGrouped pack43=true := by decide +kernel
def pack47 : CompactPack := ⟨47,.listed [2],[⟨42,120,1,[2,8,26,38,46,56,62,68,70,86,98,110,116]⟩]⟩
theorem packet47_ok : verifyGrouped pack47=true := by decide +kernel
def pack61 : CompactPack := ⟨61,.bits 0x619124a14922618,[⟨0,120,1,[22]⟩,⟨1,120,1,[98]⟩,⟨2,120,1,[32,40,44,56,92,100,104,116]⟩,⟨3,120,1,[8,68]⟩,⟨5,120,1,[58,74,88,98]⟩,⟨7,120,1,[22,58,70,82,98,110,118]⟩,⟨8,120,1,[20,50,100]⟩,⟨11,120,1,[34,94]⟩,⟨12,120,1,[16]⟩,⟨14,120,1,[20,80]⟩,⟨15,120,1,[8,10,16,22,40,52,68,70,82,100,112]⟩,⟨17,120,1,[4,112,118]⟩,⟨18,120,1,[8,58,74]⟩,⟨19,120,1,[16,40,46,76,100]⟩,⟨23,120,1,[14,74]⟩,⟨24,120,1,[20,100]⟩,⟨25,120,1,[4,64]⟩,⟨26,120,1,[26,52,76]⟩,⟨27,120,1,[26,82]⟩,⟨31,120,1,[46]⟩,⟨34,120,1,[16,22,46,76,82,106]⟩,⟨36,120,1,[28]⟩,⟨38,120,1,[8,32,56,68,116]⟩,⟨39,120,1,[2,100]⟩,⟨42,120,1,[2,10,40,62,98]⟩,⟨46,120,1,[10]⟩,⟨47,120,1,[82,94]⟩,⟨48,120,1,[34]⟩,⟨52,120,1,[40,100,106]⟩,⟨53,120,1,[14,38,62,70]⟩,⟨55,120,1,[4,34,64]⟩,⟨56,120,1,[40,100]⟩,⟨57,120,1,[112]⟩,⟨58,120,1,[28,88,100]⟩,⟨59,120,1,[2,82]⟩]⟩
theorem packet61_ok : verifyGrouped pack61=true := by decide +kernel
def pack71 : CompactPack := ⟨71,.listed [2,18,30,50,62],[⟨16,120,1,[40,50,80,110]⟩,⟨52,120,1,[34,82,94]⟩,⟨63,120,1,[76,88,98]⟩,⟨64,120,1,[58,118]⟩]⟩
theorem packet71_ok : verifyGrouped pack71=true := by decide +kernel
def pack73 : CompactPack := ⟨73,.bits 0x10005a120081033c002,[⟨3,120,1,[46,106]⟩,⟨10,120,1,[28,52,88,112]⟩,⟨23,120,1,[64]⟩,⟨26,120,1,[2,58,74,82,98]⟩,⟨29,120,1,[20,80]⟩,⟨32,120,1,[22,70,94,118]⟩,⟨46,120,3,[46]⟩,⟨48,120,1,[8,22,34,64,82,88,94]⟩,⟨50,120,3,[2,20,26,32,44,50,56,62,80,86,92,104,110,116]⟩,⟨54,120,1,[28,40,52,88,112]⟩,⟨59,120,3,[40,64,112]⟩,⟨65,120,1,[10,82]⟩,⟨67,120,1,[2,50,82]⟩,⟨68,120,1,[28,52,92]⟩]⟩
theorem packet73_ok : verifyGrouped pack73=true := by decide +kernel
def pack89 : CompactPack := ⟨89,.listed [36,38,71],[⟨79,120,1,[16,20,28,58,68,82,106]⟩]⟩
theorem packet89_ok : verifyGrouped pack89=true := by decide +kernel
def pack97 : CompactPack := ⟨97,.bits 0x2000440681048180401800,[⟨1,120,2,[106]⟩,⟨2,120,1,[112]⟩,⟨4,120,1,[8,32]⟩,⟨19,120,1,[28,38,40,62,88,100,110,112]⟩,⟨38,120,1,[20,28,58,92]⟩,⟨46,120,1,[46,58]⟩,⟨65,120,1,[118]⟩,⟨68,120,2,[22,46,118]⟩,⟨69,120,2,[2]⟩,⟨84,120,1,[26,40,76,88]⟩,⟨94,120,1,[112]⟩]⟩
theorem packet97_ok : verifyGrouped pack97=true := by decide +kernel
def pack101 : CompactPack := ⟨101,.listed [45,67,70,72,76,90,96],[⟨9,120,1,[46,106]⟩,⟨12,120,1,[10,70,82]⟩,⟨35,120,1,[40,80]⟩,⟨67,120,1,[32,106]⟩,⟨69,120,1,[16,76]⟩,⟨96,120,1,[10,70]⟩]⟩
theorem packet101_ok : verifyGrouped pack101=true := by decide +kernel
def pack109 : CompactPack := ⟨109,.bits 0x110000800404000000320004,[⟨8,120,1,[34,58,82,94,118]⟩,⟨36,120,3,[32,92]⟩,⟨69,120,1,[22,70,118]⟩,⟨83,120,3,[52]⟩,⟨94,120,1,[28,88,100]⟩]⟩
theorem packet109_ok : verifyGrouped pack109=true := by decide +kernel
def pack113 : CompactPack := ⟨113,.listed [22,55,58,91],[⟨2,120,2,[10]⟩,⟨43,120,2,[10,58,82]⟩]⟩
theorem packet113_ok : verifyGrouped pack113=true := by decide +kernel
def pack127 : CompactPack := ⟨127,.listed [59,74,105],[⟨8,120,3,[4,28,40,46,52,64,106,112]⟩]⟩
theorem packet127_ok : verifyGrouped pack127=true := by decide +kernel
def pack131 : CompactPack := ⟨131,.listed [54],[⟨95,120,1,[40,100]⟩]⟩
theorem packet131_ok : verifyGrouped pack131=true := by decide +kernel
def pack137 : CompactPack := ⟨137,.listed [59,78],[⟨92,120,1,[22,46]⟩,⟨100,120,1,[106]⟩]⟩
theorem packet137_ok : verifyGrouped pack137=true := by decide +kernel
def pack139 : CompactPack := ⟨139,.listed [2,138],[⟨80,120,1,[16,28,58,76,82,88]⟩,⟨105,120,1,[8,68,92]⟩]⟩
theorem packet139_ok : verifyGrouped pack139=true := by decide +kernel
def pack149 : CompactPack := ⟨149,.listed [106],[⟨7,120,1,[28,52,76,88]⟩]⟩
theorem packet149_ok : verifyGrouped pack149=true := by decide +kernel
def pack151 : CompactPack := ⟨151,.listed [20,54,101,123,144,146],[⟨68,120,1,[62]⟩,⟨72,120,1,[4,34,64]⟩,⟨96,120,1,[4]⟩,⟨143,120,1,[14,22,38,58,74,82,98,118]⟩]⟩
theorem packet151_ok : verifyGrouped pack151=true := by decide +kernel
def pack173 : CompactPack := ⟨173,.listed [92],[⟨96,120,1,[2,50,58,74,98]⟩]⟩
theorem packet173_ok : verifyGrouped pack173=true := by decide +kernel
def pack181 : CompactPack := ⟨181,.bits 0x5000064011000000120000400000000000100200000,[⟨8,120,1,[74]⟩,⟨25,120,1,[118]⟩,⟨27,120,1,[16]⟩,⟨52,120,1,[34,58]⟩,⟨64,120,1,[22,118]⟩,⟨87,120,1,[22,82]⟩,⟨114,120,1,[70]⟩,⟨146,120,3,[38,98]⟩,⟨147,120,1,[22]⟩]⟩
theorem packet181_ok : verifyGrouped pack181=true := by decide +kernel
def pack191 : CompactPack := ⟨191,.listed [32,158],[⟨61,120,1,[32]⟩,⟨172,120,1,[22,82]⟩]⟩
theorem packet191_ok : verifyGrouped pack191=true := by decide +kernel
def pack193 : CompactPack := ⟨193,.listed [54,82,106,129,137,139],[⟨61,120,1,[112]⟩,⟨63,120,1,[22,46,118]⟩,⟨76,120,1,[8,28,32,40,52,68,88,92,100,112]⟩,⟨146,120,1,[52]⟩,⟨175,120,2,[16,112]⟩]⟩
theorem packet193_ok : verifyGrouped pack193=true := by decide +kernel
def pack199 : CompactPack := ⟨199,.listed [13],[⟨36,120,1,[4,76,88,112]⟩]⟩
theorem packet199_ok : verifyGrouped pack199=true := by decide +kernel
def pack211 : CompactPack := ⟨211,.listed [42,158],[⟨86,120,1,[16,76,112]⟩]⟩
theorem packet211_ok : verifyGrouped pack211=true := by decide +kernel
def pack223 : CompactPack := ⟨223,.listed [2],[⟨129,120,1,[16,38,52,76,98,112]⟩]⟩
theorem packet223_ok : verifyGrouped pack223=true := by decide +kernel
def pack229 : CompactPack := ⟨229,.listed [45,76,153],[⟨65,120,1,[10,58,70,118]⟩,⟨79,120,1,[16,52,76,112]⟩,⟨181,120,1,[88]⟩]⟩
theorem packet229_ok : verifyGrouped pack229=true := by decide +kernel
def pack241 : CompactPack := ⟨241,.bits 0x2001c18102082101040001142840220a208002304000160c02310000,[⟨12,120,1,[50,52,70,118]⟩,⟨14,120,1,[112]⟩,⟨16,120,2,[28]⟩,⟨25,120,1,[58,118]⟩,⟨29,120,1,[58,82]⟩,⟨71,120,2,[22]⟩,⟨82,120,2,[32]⟩,⟨83,120,2,[16]⟩,⟨87,120,2,[22]⟩,⟨103,120,1,[4,44]⟩,⟨108,120,2,[52]⟩,⟨111,120,2,[52]⟩,⟨117,120,1,[28]⟩,⟨137,120,1,[112]⟩,⟨148,120,2,[4,28,52,76]⟩,⟨175,120,1,[22,46,118]⟩,⟨185,120,2,[52,112]⟩,⟨188,120,2,[76]⟩,⟨193,120,2,[8,56]⟩,⟨216,120,2,[44]⟩,⟨223,120,1,[112]⟩,⟨227,120,2,[28]⟩,⟨231,120,2,[82,106]⟩,⟨236,120,2,[10]⟩]⟩
theorem packet241_ok : verifyGrouped pack241=true := by decide +kernel
def pack251 : CompactPack := ⟨251,.listed [70],[⟨47,120,1,[34,94]⟩]⟩
theorem packet251_ok : verifyGrouped pack251=true := by decide +kernel
def pack257 : CompactPack := ⟨257,.listed [17,237],[⟨9,120,1,[88]⟩,⟨224,120,1,[118]⟩]⟩
theorem packet257_ok : verifyGrouped pack257=true := by decide +kernel
def pack271 : CompactPack := ⟨271,.listed [83,155,235],[⟨158,120,3,[80]⟩]⟩
theorem packet271_ok : verifyGrouped pack271=true := by decide +kernel
def pack277 : CompactPack := ⟨277,.listed [43,61],[⟨8,120,1,[16,28,40,88,100]⟩,⟨50,120,1,[46,106]⟩]⟩
theorem packet277_ok : verifyGrouped pack277=true := by decide +kernel
def pack307 : CompactPack := ⟨307,.listed [271],[⟨166,120,1,[22,70]⟩]⟩
theorem packet307_ok : verifyGrouped pack307=true := by decide +kernel
def pack313 : CompactPack := ⟨313,.listed [2],[⟨25,120,1,[20,80,104]⟩]⟩
theorem packet313_ok : verifyGrouped pack313=true := by decide +kernel
def pack331 : CompactPack := ⟨331,.listed [62,169,330],[⟨108,120,1,[8,28,52,68,88,112]⟩,⟨316,120,1,[52]⟩]⟩
theorem packet331_ok : verifyGrouped pack331=true := by decide +kernel
def pack349 : CompactPack := ⟨349,.listed [104,251],[⟨164,120,1,[104]⟩,⟨187,120,1,[2,38,62,98]⟩]⟩
theorem packet349_ok : verifyGrouped pack349=true := by decide +kernel
def pack353 : CompactPack := ⟨353,.listed [48,50],[⟨144,120,2,[64]⟩]⟩
theorem packet353_ok : verifyGrouped pack353=true := by decide +kernel
def pack373 : CompactPack := ⟨373,.listed [158],[⟨338,120,1,[46,118]⟩]⟩
theorem packet373_ok : verifyGrouped pack373=true := by decide +kernel
def pack379 : CompactPack := ⟨379,.listed [102],[⟨60,120,1,[106]⟩]⟩
theorem packet379_ok : verifyGrouped pack379=true := by decide +kernel
def pack401 : CompactPack := ⟨401,.listed [25,61,71,135,332,353],[⟨31,120,2,[118]⟩,⟨115,120,1,[76]⟩,⟨225,120,2,[52]⟩,⟨306,120,1,[58]⟩]⟩
theorem packet401_ok : verifyGrouped pack401=true := by decide +kernel
def pack409 : CompactPack := ⟨409,.listed [11,408],[⟨188,120,1,[82,106]⟩,⟨325,120,1,[2]⟩]⟩
theorem packet409_ok : verifyGrouped pack409=true := by decide +kernel
def pack421 : CompactPack := ⟨421,.listed [229,303],[⟨23,120,1,[82]⟩,⟨115,120,1,[106]⟩]⟩
theorem packet421_ok : verifyGrouped pack421=true := by decide +kernel
def pack431 : CompactPack := ⟨431,.listed [69],[⟨426,120,1,[22]⟩]⟩
theorem packet431_ok : verifyGrouped pack431=true := by decide +kernel
def pack433 : CompactPack := ⟨433,.listed [9,59,68,404,420],[⟨72,120,2,[2]⟩,⟨400,120,3,[38,110]⟩]⟩
theorem packet433_ok : verifyGrouped pack433=true := by decide +kernel
def pack449 : CompactPack := ⟨449,.listed [68],[⟨71,120,1,[88]⟩]⟩
theorem packet449_ok : verifyGrouped pack449=true := by decide +kernel
def pack457 : CompactPack := ⟨457,.listed [261],[⟨146,120,1,[110]⟩]⟩
theorem packet457_ok : verifyGrouped pack457=true := by decide +kernel
def pack461 : CompactPack := ⟨461,.listed [319],[⟨336,120,1,[106]⟩]⟩
theorem packet461_ok : verifyGrouped pack461=true := by decide +kernel
def pack463 : CompactPack := ⟨463,.listed [42],[⟨191,120,1,[58]⟩]⟩
theorem packet463_ok : verifyGrouped pack463=true := by decide +kernel
def pack521 : CompactPack := ⟨521,.listed [34],[⟨41,120,1,[40]⟩]⟩
theorem packet521_ok : verifyGrouped pack521=true := by decide +kernel
def pack557 : CompactPack := ⟨557,.listed [119],[⟨435,120,1,[28,52,68,76,92,116]⟩]⟩
theorem packet557_ok : verifyGrouped pack557=true := by decide +kernel
def pack571 : CompactPack := ⟨571,.listed [431],[⟨97,120,1,[28,88]⟩]⟩
theorem packet571_ok : verifyGrouped pack571=true := by decide +kernel
def pack601 : CompactPack := ⟨601,.listed [201,460],[⟨392,120,1,[26,86,88]⟩]⟩
theorem packet601_ok : verifyGrouped pack601=true := by decide +kernel
def pack641 : CompactPack := ⟨641,.listed [318],[⟨146,120,1,[40]⟩]⟩
theorem packet641_ok : verifyGrouped pack641=true := by decide +kernel
def pack761 : CompactPack := ⟨761,.listed [218,220],[⟨115,120,1,[26,50]⟩]⟩
theorem packet761_ok : verifyGrouped pack761=true := by decide +kernel
def pack937 : CompactPack := ⟨937,.listed [145],[⟨631,120,1,[88]⟩]⟩
theorem packet937_ok : verifyGrouped pack937=true := by decide +kernel
def pack991 : CompactPack := ⟨991,.listed [742],[⟨591,120,1,[58]⟩]⟩
theorem packet991_ok : verifyGrouped pack991=true := by decide +kernel
def pack1009 : CompactPack := ⟨1009,.listed [804,806],[⟨554,120,2,[88]⟩]⟩
theorem packet1009_ok : verifyGrouped pack1009=true := by decide +kernel
def pack1129 : CompactPack := ⟨1129,.listed [685,1050],[⟨504,120,1,[92]⟩,⟨724,120,1,[28,88]⟩]⟩
theorem packet1129_ok : verifyGrouped pack1129=true := by decide +kernel
def pack1171 : CompactPack := ⟨1171,.listed [185],[⟨528,120,1,[10]⟩]⟩
theorem packet1171_ok : verifyGrouped pack1171=true := by decide +kernel
def pack1321 : CompactPack := ⟨1321,.listed [614],[⟨1234,120,1,[22]⟩]⟩
theorem packet1321_ok : verifyGrouped pack1321=true := by decide +kernel
def pack1657 : CompactPack := ⟨1657,.listed [635],[⟨147,120,1,[62,70]⟩]⟩
theorem packet1657_ok : verifyGrouped pack1657=true := by decide +kernel
def pack1907 : CompactPack := ⟨1907,.listed [2],[⟨1747,120,1,[46]⟩]⟩
theorem packet1907_ok : verifyGrouped pack1907=true := by decide +kernel
def pack2011 : CompactPack := ⟨2011,.listed [1090],[⟨1594,120,1,[2,62,92]⟩]⟩
theorem packet2011_ok : verifyGrouped pack2011=true := by decide +kernel
def pack2129 : CompactPack := ⟨2129,.listed [1748],[⟨1168,120,1,[68]⟩]⟩
theorem packet2129_ok : verifyGrouped pack2129=true := by decide +kernel
def pack2137 : CompactPack := ⟨2137,.listed [97],[⟨1428,120,1,[100]⟩]⟩
theorem packet2137_ok : verifyGrouped pack2137=true := by decide +kernel
def pack2161 : CompactPack := ⟨2161,.listed [1992],[⟨1699,120,1,[2]⟩]⟩
theorem packet2161_ok : verifyGrouped pack2161=true := by decide +kernel
def pack2221 : CompactPack := ⟨2221,.listed [799],[⟨954,120,1,[46]⟩]⟩
theorem packet2221_ok : verifyGrouped pack2221=true := by decide +kernel
def pack2273 : CompactPack := ⟨2273,.listed [71,858],[⟨1637,120,2,[98]⟩]⟩
theorem packet2273_ok : verifyGrouped pack2273=true := by decide +kernel
def pack2441 : CompactPack := ⟨2441,.listed [1735],[⟨1582,120,1,[10]⟩]⟩
theorem packet2441_ok : verifyGrouped pack2441=true := by decide +kernel
def pack2791 : CompactPack := ⟨2791,.listed [408],[⟨1699,120,1,[82]⟩]⟩
theorem packet2791_ok : verifyGrouped pack2791=true := by decide +kernel
def pack2801 : CompactPack := ⟨2801,.listed [2774],[⟨1517,120,1,[118]⟩]⟩
theorem packet2801_ok : verifyGrouped pack2801=true := by decide +kernel
def pack3041 : CompactPack := ⟨3041,.listed [578,2126],[⟨1083,120,2,[100]⟩]⟩
theorem packet3041_ok : verifyGrouped pack3041=true := by decide +kernel
def pack3889 : CompactPack := ⟨3889,.listed [3881],[⟨1703,120,1,[4]⟩]⟩
theorem packet3889_ok : verifyGrouped pack3889=true := by decide +kernel
def pack4273 : CompactPack := ⟨4273,.listed [1759,1761],[⟨1528,120,2,[88,112]⟩]⟩
theorem packet4273_ok : verifyGrouped pack4273=true := by decide +kernel
def pack4337 : CompactPack := ⟨4337,.listed [885],[⟨1227,120,1,[34,74]⟩]⟩
theorem packet4337_ok : verifyGrouped pack4337=true := by decide +kernel
def checkedPeriods : List CheckedPeriod := [checked pack5 packet5_ok,checked pack7 packet7_ok,checked pack11 packet11_ok,checked pack13 packet13_ok,checked pack17 packet17_ok,checked pack19 packet19_ok,checked pack29 packet29_ok,checked pack31 packet31_ok,checked pack37 packet37_ok,checked pack41 packet41_ok,checked pack43 packet43_ok,checked pack47 packet47_ok,checked pack61 packet61_ok,checked pack71 packet71_ok,checked pack73 packet73_ok,checked pack89 packet89_ok,checked pack97 packet97_ok,checked pack101 packet101_ok,checked pack109 packet109_ok,checked pack113 packet113_ok,checked pack127 packet127_ok,checked pack131 packet131_ok,checked pack137 packet137_ok,checked pack139 packet139_ok,checked pack149 packet149_ok,checked pack151 packet151_ok,checked pack173 packet173_ok,checked pack181 packet181_ok,checked pack191 packet191_ok,checked pack193 packet193_ok,checked pack199 packet199_ok,checked pack211 packet211_ok,checked pack223 packet223_ok,checked pack229 packet229_ok,checked pack241 packet241_ok,checked pack251 packet251_ok,checked pack257 packet257_ok,checked pack271 packet271_ok,checked pack277 packet277_ok,checked pack307 packet307_ok,checked pack313 packet313_ok,checked pack331 packet331_ok,checked pack349 packet349_ok,checked pack353 packet353_ok,checked pack373 packet373_ok,checked pack379 packet379_ok,checked pack401 packet401_ok,checked pack409 packet409_ok,checked pack421 packet421_ok,checked pack431 packet431_ok,checked pack433 packet433_ok,checked pack449 packet449_ok,checked pack457 packet457_ok,checked pack461 packet461_ok,checked pack463 packet463_ok,checked pack521 packet521_ok,checked pack557 packet557_ok,checked pack571 packet571_ok,checked pack601 packet601_ok,checked pack641 packet641_ok,checked pack761 packet761_ok,checked pack937 packet937_ok,checked pack991 packet991_ok,checked pack1009 packet1009_ok,checked pack1129 packet1129_ok,checked pack1171 packet1171_ok,checked pack1321 packet1321_ok,checked pack1657 packet1657_ok,checked pack1907 packet1907_ok,checked pack2011 packet2011_ok,checked pack2129 packet2129_ok,checked pack2137 packet2137_ok,checked pack2161 packet2161_ok,checked pack2221 packet2221_ok,checked pack2273 packet2273_ok,checked pack2441 packet2441_ok,checked pack2791 packet2791_ok,checked pack2801 packet2801_ok,checked pack3041 packet3041_ok,checked pack3889 packet3889_ok,checked pack4273 packet4273_ok,checked pack4337 packet4337_ok]
def compositeSeeds : List FactorSeed := [⟨5,0⟩,⟨7,1⟩,⟨11,4⟩,⟨13,6⟩,⟨17,11⟩,⟨19,14⟩,⟨23,21⟩,⟨29,5⟩,⟨31,8⟩,⟨37,19⟩,⟨41,28⟩,⟨43,33⟩,⟨47,44⟩,⟨53,10⟩,⟨59,26⟩,⟨61,32⟩,⟨67,52⟩,⟨71,67⟩,⟨73,2⟩,⟨79,22⟩,⟨83,37⟩,⟨89,62⟩,⟨97,3⟩,⟨101,20⟩,⟨103,29⟩,⟨107,48⟩,⟨109,58⟩,⟨113,79⟩,⟨127,36⟩,⟨131,59⟩,⟨137,96⟩,⟨139,109⟩,⟨149,30⟩,⟨151,43⟩,⟨157,84⟩,⟨163,128⟩,⟨167,159⟩,⟨173,35⟩,⟨179,81⟩,⟨181,97⟩,⟨191,182⟩,⟨193,7⟩,⟨197,40⟩,⟨199,57⟩,⟨211,166⟩]
def tailPacket : List CoverCert := [⟨3,#[⟨181,3⟩,⟨73,3⟩,⟨433,3⟩]⟩,
⟨3,#[⟨271,3⟩,⟨73,3⟩,⟨181,3⟩]⟩,
⟨2,#[⟨17,2⟩,⟨193,4⟩]⟩,
⟨2,#[⟨257,8⟩,⟨1153,8⟩]⟩,
⟨2,#[⟨17,2⟩,⟨193,2⟩]⟩,
⟨2,#[⟨353,2⟩,⟨673,4⟩]⟩,
⟨2,#[⟨4561,2⟩,⟨241,2⟩]⟩,
⟨7,#[⟨29,7⟩,⟨1471,7⟩,⟨337,14⟩,⟨491,7⟩,⟨29,7⟩,⟨1471,7⟩,⟨281,7⟩]⟩,
⟨3,#[⟨2521,3⟩,⟨19,3⟩,⟨19,3⟩]⟩,
⟨3,#[⟨19,3⟩,⟨37,3⟩,⟨73,3⟩]⟩,
⟨7,#[⟨127,7⟩,⟨113,7⟩,⟨71,7⟩,⟨43,7⟩,⟨113,7⟩,⟨43,7⟩,⟨43,7⟩]⟩,
⟨3,#[⟨271,3⟩,⟨37,3⟩,⟨271,3⟩]⟩,
⟨3,#[⟨433,3⟩,⟨181,3⟩,⟨109,9⟩]⟩,
⟨3,#[⟨109,9⟩,⟨73,3⟩,⟨433,3⟩]⟩,
⟨3,#[⟨19,3⟩,⟨19,3⟩,⟨37,3⟩]⟩,
⟨2,#[⟨97,4⟩,⟨3761,2⟩]⟩,
⟨3,#[⟨811,3⟩,⟨181,3⟩,⟨37,3⟩]⟩,
⟨3,#[⟨19,3⟩,⟨37,3⟩,⟨181,3⟩]⟩,
⟨3,#[⟨433,3⟩,⟨433,3⟩,⟨73,3⟩]⟩,
⟨3,#[⟨37,3⟩,⟨73,3⟩,⟨19,3⟩]⟩,
⟨3,#[⟨433,3⟩,⟨109,9⟩,⟨181,3⟩]⟩]
#print axioms packet5_ok
#print axioms packet7_ok
#print axioms packet11_ok
#print axioms packet13_ok
#print axioms packet17_ok
#print axioms packet19_ok
#print axioms packet29_ok
#print axioms packet31_ok
#print axioms packet37_ok
#print axioms packet41_ok
#print axioms packet43_ok
#print axioms packet47_ok
#print axioms packet61_ok
#print axioms packet71_ok
#print axioms packet73_ok
#print axioms packet89_ok
#print axioms packet97_ok
#print axioms packet101_ok
#print axioms packet109_ok
#print axioms packet113_ok
#print axioms packet127_ok
#print axioms packet131_ok
#print axioms packet137_ok
#print axioms packet139_ok
#print axioms packet149_ok
#print axioms packet151_ok
#print axioms packet173_ok
#print axioms packet181_ok
#print axioms packet191_ok
#print axioms packet193_ok
#print axioms packet199_ok
#print axioms packet211_ok
#print axioms packet223_ok
#print axioms packet229_ok
#print axioms packet241_ok
#print axioms packet251_ok
#print axioms packet257_ok
#print axioms packet271_ok
#print axioms packet277_ok
#print axioms packet307_ok
#print axioms packet313_ok
#print axioms packet331_ok
#print axioms packet349_ok
#print axioms packet353_ok
#print axioms packet373_ok
#print axioms packet379_ok
#print axioms packet401_ok
#print axioms packet409_ok
#print axioms packet421_ok
#print axioms packet431_ok
#print axioms packet433_ok
#print axioms packet449_ok
#print axioms packet457_ok
#print axioms packet461_ok
#print axioms packet463_ok
#print axioms packet521_ok
#print axioms packet557_ok
#print axioms packet571_ok
#print axioms packet601_ok
#print axioms packet641_ok
#print axioms packet761_ok
#print axioms packet937_ok
#print axioms packet991_ok
#print axioms packet1009_ok
#print axioms packet1129_ok
#print axioms packet1171_ok
#print axioms packet1321_ok
#print axioms packet1657_ok
#print axioms packet1907_ok
#print axioms packet2011_ok
#print axioms packet2129_ok
#print axioms packet2137_ok
#print axioms packet2161_ok
#print axioms packet2221_ok
#print axioms packet2273_ok
#print axioms packet2441_ok
#print axioms packet2791_ok
#print axioms packet2801_ok
#print axioms packet3041_ok
#print axioms packet3889_ok
#print axioms packet4273_ok
#print axioms packet4337_ok
end CubicScoped1024
