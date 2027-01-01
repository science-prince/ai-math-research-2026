import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
def pack43 : CompactPack := ⟨43,.bits 0x20020100004,[⟨6,42,1,[4]⟩,
⟨10,6,1,[4]⟩,
⟨24,6,1,[2,4]⟩,
⟨41,42,1,[4]⟩]⟩
theorem verified43 : verifyGrouped pack43=true := by decide +kernel
def item43 : CheckedPeriod := checked pack43 verified43
#print axioms verified43
def pack89 : CompactPack := ⟨89,.bits 0x800000405000000000,[⟨17,8,1,[6]⟩,
⟨79,8,1,[0,2,4]⟩]⟩
theorem verified89 : verifyGrouped pack89=true := by decide +kernel
def item89 : CheckedPeriod := checked pack89 verified89
#print axioms verified89
def pack163 : CompactPack := ⟨163,.listed [117,162],[⟨78,6,1,[2]⟩,
⟨112,6,1,[2]⟩]⟩
theorem verified163 : verifyGrouped pack163=true := by decide +kernel
def item163 : CheckedPeriod := checked pack163 verified163
#print axioms verified163
def pack173 : CompactPack := ⟨173,.bits 0x500200000000000000000000,[⟨96,4,1,[0,2]⟩,
⟨147,4,1,[0]⟩]⟩
theorem verified173 : verifyGrouped pack173=true := by decide +kernel
def item173 : CheckedPeriod := checked pack173 verified173
#print axioms verified173
def pack193 : CompactPack := ⟨193,.bits 0x400000001000040002080801404001008400030000000a0,[⟨1,24,1,[8,14,20]⟩,
⟨5,24,2,[10]⟩,
⟨72,24,1,[8,16]⟩,
⟨76,24,1,[4,16]⟩,
⟨79,24,1,[10]⟩,
⟨104,24,1,[14]⟩,
⟨117,24,2,[14]⟩,
⟨131,24,1,[10]⟩,
⟨146,24,1,[4]⟩,
⟨175,24,2,[14]⟩,
⟨186,24,2,[10]⟩]⟩
theorem verified193 : verifyGrouped pack193=true := by decide +kernel
def item193 : CheckedPeriod := checked pack193 verified193
#print axioms verified193
def pack251 : CompactPack := ⟨251,.bits 0x400000000000002000040000000000000000000400000010000000000,[⟨47,10,1,[4]⟩,
⟨57,10,1,[6]⟩,
⟨155,10,1,[2,6]⟩,
⟨181,10,1,[0]⟩]⟩
theorem verified251 : verifyGrouped pack251=true := by decide +kernel
def item251 : CheckedPeriod := checked pack251 verified251
#print axioms verified251
def pack347 : CompactPack := ⟨347,.listed [2],[⟨317,2,1,[0]⟩]⟩
theorem verified347 : verifyGrouped pack347=true := by decide +kernel
def item347 : CheckedPeriod := checked pack347 verified347
#print axioms verified347
def pack397 : CompactPack := ⟨397,.bits 0x200000000000000000000000000008008000000000004000000000000000,[⟨201,36,1,[16,34]⟩,
⟨224,12,1,[10]⟩,
⟨261,12,1,[2,10]⟩,
⟨295,36,1,[28]⟩]⟩
theorem verified397 : verifyGrouped pack397=true := by decide +kernel
def item397 : CheckedPeriod := checked pack397 verified397
#print axioms verified397
def pack421 : CompactPack := ⟨421,.bits 0x102800000000800200004009000040000818000008000000001004000094028000002000002000401010809020000000800,[⟨22,420,1,[8,68,188,248]⟩,
⟨23,60,1,[32,38]⟩,
⟨53,60,1,[4,28]⟩,
⟨115,60,1,[40]⟩,
⟨124,420,1,[76]⟩,
⟨136,420,1,[106,166]⟩,
⟨140,420,1,[314,374]⟩,
⟨151,420,1,[100,280]⟩,
⟨181,60,1,[28,52]⟩,
⟨185,420,1,[38,218]⟩,
⟨237,60,1,[58]⟩,
⟨282,420,1,[106]⟩,
⟨310,420,1,[196]⟩,
⟨313,420,1,[76,196]⟩,
⟨339,60,1,[16]⟩,
⟨363,420,1,[166,346]⟩,
⟨377,420,1,[208]⟩,
⟨405,420,1,[128,248]⟩,
⟨409,420,1,[88,148]⟩]⟩
theorem verified421 : verifyGrouped pack421=true := by decide +kernel
def item421 : CheckedPeriod := checked pack421 verified421
#print axioms verified421
def pack523 : CompactPack := ⟨523,.bits 0x4000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000080000000000000,[⟨295,6,3,[4]⟩]⟩
theorem verified523 : verifyGrouped pack523=true := by decide +kernel
def item523 : CheckedPeriod := checked pack523 verified523
#print axioms verified523
def pack661 : CompactPack := ⟨661,.listed [414,658],[⟨410,60,1,[40]⟩,
⟨533,60,1,[58]⟩]⟩
theorem verified661 : verifyGrouped pack661=true := by decide +kernel
def item661 : CheckedPeriod := checked pack661 verified661
#print axioms verified661
def pack769 : CompactPack := ⟨769,.bits 0x8000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000008000000000000000000000000000000000000000200000000000000000800000000,[⟨515,24,1,[4,14]⟩,
⟨542,24,1,[22]⟩,
⟨600,24,2,[4]⟩,
⟨705,24,2,[4]⟩]⟩
theorem verified769 : verifyGrouped pack769=true := by decide +kernel
def item769 : CheckedPeriod := checked pack769 verified769
#print axioms verified769
def pack823 : CompactPack := ⟨823,.listed [473],[⟨212,6,1,[4]⟩]⟩
theorem verified823 : verifyGrouped pack823=true := by decide +kernel
def item823 : CheckedPeriod := checked pack823 verified823
#print axioms verified823
def pack1091 : CompactPack := ⟨1091,.listed [1076],[⟨739,10,1,[2]⟩]⟩
theorem verified1091 : verifyGrouped pack1091=true := by decide +kernel
def item1091 : CheckedPeriod := checked pack1091 verified1091
#print axioms verified1091
def pack1129 : CompactPack := ⟨1129,.listed [350],[⟨862,24,1,[16]⟩]⟩
theorem verified1129 : verifyGrouped pack1129=true := by decide +kernel
def item1129 : CheckedPeriod := checked pack1129 verified1129
#print axioms verified1129
def pack1453 : CompactPack := ⟨1453,.listed [498],[⟨1068,12,1,[4]⟩]⟩
theorem verified1453 : verifyGrouped pack1453=true := by decide +kernel
def item1453 : CheckedPeriod := checked pack1453 verified1453
#print axioms verified1453
def pack1621 : CompactPack := ⟨1621,.bits 0x2000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨21,180,3,[154]⟩]⟩
theorem verified1621 : verifyGrouped pack1621=true := by decide +kernel
def item1621 : CheckedPeriod := checked pack1621 verified1621
#print axioms verified1621
def pack1801 : CompactPack := ⟨1801,.bits 0x800000008400400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000021000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨295,120,1,[16,76]⟩,
⟨360,120,1,[112]⟩,
⟨801,360,1,[112,136,172,256,316,352]⟩,
⟨1523,360,1,[148]⟩,
⟨1762,120,1,[10]⟩]⟩
theorem verified1801 : verifyGrouped pack1801=true := by decide +kernel
def item1801 : CheckedPeriod := checked pack1801 verified1801
#print axioms verified1801
def pack2017 : CompactPack := ⟨2017,.listed [728],[⟨1301,24,1,[4,16]⟩]⟩
theorem verified2017 : verifyGrouped pack2017=true := by decide +kernel
def item2017 : CheckedPeriod := checked pack2017 verified2017
#print axioms verified2017
def pack2251 : CompactPack := ⟨2251,.bits 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨1216,30,1,[22]⟩,
⟨1261,30,1,[10]⟩,
⟨1688,30,1,[22]⟩]⟩
theorem verified2251 : verifyGrouped pack2251=true := by decide +kernel
def item2251 : CheckedPeriod := checked pack2251 verified2251
#print axioms verified2251
def pack2663 : CompactPack := ⟨2663,.listed [2],[⟨2440,2,1,[0]⟩]⟩
theorem verified2663 : verifyGrouped pack2663=true := by decide +kernel
def item2663 : CheckedPeriod := checked pack2663 verified2663
#print axioms verified2663
def pack3181 : CompactPack := ⟨3181,.listed [2299],[⟨2138,60,1,[4,28]⟩]⟩
theorem verified3181 : verifyGrouped pack3181=true := by decide +kernel
def item3181 : CheckedPeriod := checked pack3181 verified3181
#print axioms verified3181
def pack4801 : CompactPack := ⟨4801,.listed [3734],[⟨1743,120,1,[106]⟩]⟩
theorem verified4801 : verifyGrouped pack4801=true := by decide +kernel
def item4801 : CheckedPeriod := checked pack4801 verified4801
#print axioms verified4801
end CubicGridPost2944
