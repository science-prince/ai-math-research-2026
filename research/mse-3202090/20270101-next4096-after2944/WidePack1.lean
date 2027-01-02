import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
def pack7 : CompactPack := ⟨7,.listed [2,5],[⟨0,6,1,[2]⟩,
⟨3,6,1,[2,4]⟩,
⟨4,6,1,[2]⟩]⟩
theorem verified7 : verifyGrouped pack7=true := by decide +kernel
def item7 : CheckedPeriod := checked pack7 verified7
#print axioms verified7
def pack101 : CompactPack := ⟨101,.bits 0x40810480140280044000800,[⟨5,20,1,[4,10]⟩,
⟨9,20,1,[6,8,12,14]⟩,
⟨28,20,1,[4,8,12,16]⟩,
⟨29,20,1,[8,18]⟩,
⟨31,20,1,[18]⟩,
⟨35,20,1,[0]⟩,
⟨45,20,1,[4]⟩,
⟨55,20,1,[0,2]⟩,
⟨67,20,1,[2,6,12,16]⟩,
⟨68,20,1,[4,16]⟩,
⟨74,20,1,[4]⟩,
⟨96,20,1,[2]⟩]⟩
theorem verified101 : verifyGrouped pack101=true := by decide +kernel
def item101 : CheckedPeriod := checked pack101 verified101
#print axioms verified101
def pack109 : CompactPack := ⟨109,.bits 0x813005888280d004400720004,[⟨8,12,1,[10]⟩,
⟨11,36,1,[28]⟩,
⟨22,12,1,[10]⟩,
⟨37,12,1,[8]⟩,
⟨43,12,1,[4]⟩,
⟨69,12,1,[4,10]⟩,
⟨73,12,1,[10]⟩,
⟨80,12,3,[2]⟩,
⟨80,36,1,[22]⟩,
⟨83,12,3,[4]⟩,
⟨88,36,1,[22]⟩,
⟨94,12,1,[4]⟩,
⟨95,12,3,[2,8]⟩,
⟨100,36,1,[8,20]⟩,
⟨105,36,1,[16]⟩,
⟨107,36,1,[4]⟩]⟩
theorem verified109 : verifyGrouped pack109=true := by decide +kernel
def item109 : CheckedPeriod := checked pack109 verified109
#print axioms verified109
def pack131 : CompactPack := ⟨131,.bits 0x40400000000000040000000000004,[⟨51,10,1,[2]⟩,
⟨95,10,1,[0,6,8]⟩,
⟨119,10,1,[6]⟩]⟩
theorem verified131 : verifyGrouped pack131=true := by decide +kernel
def item131 : CheckedPeriod := checked pack131 verified131
#print axioms verified131
def pack229 : CompactPack := ⟨229,.listed [121],[⟨137,12,1,[10]⟩]⟩
theorem verified229 : verifyGrouped pack229=true := by decide +kernel
def item229 : CheckedPeriod := checked pack229 verified229
#print axioms verified229
def pack293 : CompactPack := ⟨293,.listed [2],[⟨121,4,1,[0,2]⟩]⟩
theorem verified293 : verifyGrouped pack293=true := by decide +kernel
def item293 : CheckedPeriod := checked pack293 verified293
#print axioms verified293
def pack337 : CompactPack := ⟨337,.bits 0x10000004000a0000000200000000080000000040800000410000000080080000080000040004,[⟨9,24,1,[20]⟩,
⟨134,24,1,[8]⟩,
⟨141,168,1,[70]⟩,
⟨155,24,2,[10]⟩,
⟨190,24,2,[10]⟩,
⟨192,24,1,[14,22]⟩,
⟨219,24,1,[10,16]⟩,
⟨268,24,1,[22]⟩,
⟨273,24,2,[14]⟩,
⟨328,24,2,[4]⟩]⟩
theorem verified337 : verifyGrouped pack337=true := by decide +kernel
def item337 : CheckedPeriod := checked pack337 verified337
#print axioms verified337
def pack349 : CompactPack := ⟨349,.bits 0x20000000000000000000000000000000000008000000000000000000000004,[⟨28,12,1,[4,8]⟩,
⟨52,12,1,[2]⟩,
⟨189,12,1,[10]⟩]⟩
theorem verified349 : verifyGrouped pack349=true := by decide +kernel
def item349 : CheckedPeriod := checked pack349 verified349
#print axioms verified349
def pack461 : CompactPack := ⟨461,.listed [323],[⟨336,20,1,[12]⟩]⟩
theorem verified461 : verifyGrouped pack461=true := by decide +kernel
def item461 : CheckedPeriod := checked pack461 verified461
#print axioms verified461
def pack541 : CompactPack := ⟨541,.bits 0x8000000000000000000000000000000022000200400000000210000000000000001000000000000000000000000000000000000001001000400010000000000,[⟨9,60,1,[22]⟩,
⟨52,60,1,[22]⟩,
⟨200,60,1,[22]⟩,
⟨227,180,3,[28]⟩,
⟨255,60,1,[28]⟩,
⟨349,60,3,[44]⟩,
⟨350,60,1,[52]⟩,
⟨384,60,1,[46]⟩,
⟨445,60,1,[4]⟩]⟩
theorem verified541 : verifyGrouped pack541=true := by decide +kernel
def item541 : CheckedPeriod := checked pack541 verified541
#print axioms verified541
def pack673 : CompactPack := ⟨673,.bits 0x10000000000000000000000000000000000000008400000000000000000000000000080000000000000000000000000,[⟨197,24,1,[2,10]⟩,
⟨497,24,2,[4,20]⟩]⟩
theorem verified673 : verifyGrouped pack673=true := by decide +kernel
def item673 : CheckedPeriod := checked pack673 verified673
#print axioms verified673
def pack761 : CompactPack := ⟨761,.listed [125,345],[⟨211,40,1,[18]⟩,
⟨394,40,1,[36]⟩]⟩
theorem verified761 : verifyGrouped pack761=true := by decide +kernel
def item761 : CheckedPeriod := checked pack761 verified761
#print axioms verified761
def pack859 : CompactPack := ⟨859,.listed [337],[⟨153,6,1,[4]⟩]⟩
theorem verified859 : verifyGrouped pack859=true := by decide +kernel
def item859 : CheckedPeriod := checked pack859 verified859
#print axioms verified859
def pack1009 : CompactPack := ⟨1009,.bits 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000002000,[⟨6,24,1,[16]⟩,
⟨14,24,1,[8]⟩,
⟨512,504,1,[316]⟩]⟩
theorem verified1009 : verifyGrouped pack1009=true := by decide +kernel
def item1009 : CheckedPeriod := checked pack1009 verified1009
#print axioms verified1009
def pack1181 : CompactPack := ⟨1181,.listed [552],[⟨982,20,1,[6]⟩]⟩
theorem verified1181 : verifyGrouped pack1181=true := by decide +kernel
def item1181 : CheckedPeriod := checked pack1181 verified1181
#print axioms verified1181
def pack1409 : CompactPack := ⟨1409,.listed [138],[⟨1050,8,1,[0]⟩]⟩
theorem verified1409 : verifyGrouped pack1409=true := by decide +kernel
def item1409 : CheckedPeriod := checked pack1409 verified1409
#print axioms verified1409
def pack1657 : CompactPack := ⟨1657,.listed [1646],[⟨928,24,1,[22]⟩]⟩
theorem verified1657 : verifyGrouped pack1657=true := by decide +kernel
def item1657 : CheckedPeriod := checked pack1657 verified1657
#print axioms verified1657
def pack1753 : CompactPack := ⟨1753,.listed [714,1655],[⟨945,24,1,[20]⟩,
⟨1284,24,1,[16]⟩]⟩
theorem verified1753 : verifyGrouped pack1753=true := by decide +kernel
def item1753 : CheckedPeriod := checked pack1753 verified1753
#print axioms verified1753
def pack2083 : CompactPack := ⟨2083,.listed [2082],[⟨1146,6,1,[2]⟩]⟩
theorem verified2083 : verifyGrouped pack2083=true := by decide +kernel
def item2083 : CheckedPeriod := checked pack2083 verified2083
#print axioms verified2083
def pack2221 : CompactPack := ⟨2221,.listed [2220],[⟨1457,60,1,[2,26,38]⟩]⟩
theorem verified2221 : verifyGrouped pack2221=true := by decide +kernel
def item2221 : CheckedPeriod := checked pack2221 verified2221
#print axioms verified2221
def pack2657 : CompactPack := ⟨2657,.listed [2493],[⟨670,8,1,[2,6]⟩]⟩
theorem verified2657 : verifyGrouped pack2657=true := by decide +kernel
def item2657 : CheckedPeriod := checked pack2657 verified2657
#print axioms verified2657
def pack3301 : CompactPack := ⟨3301,.listed [2101],[⟨1221,60,1,[46]⟩]⟩
theorem verified3301 : verifyGrouped pack3301=true := by decide +kernel
def item3301 : CheckedPeriod := checked pack3301 verified3301
#print axioms verified3301
def pack4721 : CompactPack := ⟨4721,.listed [3145,3306],[⟨1402,40,1,[28,36]⟩]⟩
theorem verified4721 : verifyGrouped pack4721=true := by decide +kernel
def item4721 : CheckedPeriod := checked pack4721 verified4721
#print axioms verified4721
end CubicGridPost2944
