import PostPack0
import PostPack1
import PostPack2
import PostPack3
import PostPack4
namespace CubicGridPost1920
open CubicPeriodicComposite CubicForbiddenBatch CubicGridRefineSparse
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
def factorSeeds : List FactorSeed := [⟨5,0⟩,⟨7,1⟩,⟨11,4⟩,⟨13,6⟩,⟨17,11⟩,⟨19,14⟩,⟨23,21⟩,⟨29,5⟩,⟨31,8⟩,⟨37,19⟩,⟨41,28⟩,⟨43,33⟩,⟨47,44⟩,⟨53,10⟩,⟨59,26⟩,⟨61,32⟩,⟨67,52⟩,⟨71,67⟩,⟨73,2⟩,⟨79,22⟩,⟨83,37⟩,⟨89,62⟩,⟨97,3⟩,⟨101,20⟩,⟨103,29⟩,⟨107,48⟩,⟨109,58⟩,⟨113,79⟩,⟨127,36⟩,⟨131,59⟩,⟨137,96⟩,⟨139,109⟩,⟨149,30⟩,⟨151,43⟩,⟨157,84⟩,⟨163,128⟩,⟨167,159⟩,⟨173,35⟩,⟨179,81⟩,⟨181,97⟩,⟨191,182⟩,⟨193,7⟩,⟨197,40⟩,⟨199,57⟩,⟨211,166⟩,⟨223,64⟩,⟨227,103⟩,⟨229,123⟩,⟨233,164⟩,⟨239,228⟩,⟨241,9⟩,⟨251,114⟩,⟨257,181⟩,⟨263,251⟩]
def periods : List CheckedPeriod := [item5,item7,item11,item13,item17,item19,item29,item31,item37,item41,item43,item47,item61,item71,item73,item89,item97,item101,item103,item109,item127,item131,item137,item139,item151,item157,item173,item179,item181,item193,item197,item211,item229,item233,item241,item251,item271,item277,item281,item313,item331,item337,item401,item409,item421,item433,item449,item521,item541,item577,item601,item631,item641,item661,item673,item691,item809,item881,item911,item941,item977,item1033,item1087,item1249,item1291,item1361,item1481,item1489,item1543,item1657,item1801,item1933,item1951,item1993,item2161,item2281,item2341,item2437,item2521,item3001,item3061,item3181,item3361,item3881,item4561,item4951]
theorem actual_candidates : lastCandidates 1920 10 factorSeeds periods=[(1928,249)] := by decide +kernel
#print axioms actual_candidates
end CubicGridPost1920
