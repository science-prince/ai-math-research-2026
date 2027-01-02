import WidePack0
import WidePack1
import WidePack2
import WidePack3
import WidePack4
import WidePack5
import WidePack6
namespace CubicGridPost2944
open CubicPeriodicComposite CubicForbiddenBatch CubicGridRefineSparse
set_option maxRecDepth 60000
set_option maxHeartbeats 85000000
def factorSeeds : List FactorSeed := [⟨5,0⟩,⟨7,1⟩,⟨11,4⟩,⟨13,6⟩,⟨17,11⟩,⟨19,14⟩,⟨23,21⟩,⟨29,5⟩,⟨31,8⟩,⟨37,19⟩,⟨41,28⟩,⟨43,33⟩,⟨47,44⟩,⟨53,10⟩,⟨59,26⟩,⟨61,32⟩,⟨67,52⟩,⟨71,67⟩,⟨73,2⟩,⟨79,22⟩,⟨83,37⟩,⟨89,62⟩,⟨97,3⟩,⟨101,20⟩,⟨103,29⟩,⟨107,48⟩,⟨109,58⟩,⟨113,79⟩,⟨127,36⟩,⟨131,59⟩,⟨137,96⟩,⟨139,109⟩,⟨149,30⟩,⟨151,43⟩,⟨157,84⟩,⟨163,128⟩,⟨167,159⟩,⟨173,35⟩,⟨179,81⟩,⟨181,97⟩,⟨191,182⟩,⟨193,7⟩,⟨197,40⟩,⟨199,57⟩,⟨211,166⟩,⟨223,64⟩,⟨227,103⟩,⟨229,123⟩,⟨233,164⟩,⟨239,228⟩,⟨241,9⟩,⟨251,114⟩,⟨257,181⟩,⟨263,251⟩,⟨269,55⟩,⟨271,78⟩,⟨277,149⟩,⟨281,198⟩,⟨283,223⟩,⟨293,60⟩,⟨307,242⟩,⟨311,297⟩,⟨313,12⟩,⟨317,65⟩,⟨331,261⟩,⟨337,13⟩,⟨347,158⟩,⟨349,188⟩,⟨353,249⟩,⟨359,343⟩,⟨367,106⟩,⟨373,201⟩,⟨379,299⟩,⟨383,366⟩,⟨389,80⟩,⟨397,214⟩,⟨401,283⟩,⟨409,16⟩]
def periods : List CheckedPeriod := [item5,item7,item11,item13,item17,item19,item29,item31,item37,item41,item43,item47,item61,item71,item73,item89,item97,item101,item103,item109,item113,item127,item131,item137,item139,item149,item151,item157,item163,item173,item179,item181,item191,item193,item197,item199,item211,item223,item229,item239,item241,item251,item257,item271,item281,item283,item293,item307,item311,item313,item331,item337,item347,item349,item379,item397,item401,item409,item421,item431,item433,item449,item457,item461,item479,item521,item523,item541,item547,item557,item577,item601,item631,item641,item643,item661,item673,item677,item691,item701,item751,item757,item761,item769,item809,item811,item823,item829,item853,item859,item881,item911,item929,item937,item971,item1009,item1021,item1033,item1091,item1129,item1171,item1181,item1201,item1249,item1291,item1297,item1301,item1321,item1381,item1409,item1453,item1471,item1481,item1489,item1531,item1621,item1657,item1693,item1699,item1721,item1741,item1753,item1777,item1801,item1861,item1873,item1877,item1933,item1973,item2017,item2083,item2087,item2131,item2161,item2221,item2251,item2281,item2341,item2441,item2521,item2609,item2657,item2663,item2677,item2833,item3001,item3049,item3121,item3181,item3301,item3391,item3457,item3511,item3541,item3559,item3673,item3769,item4001,item4153,item4241,item4721,item4801]
theorem actual_candidates : lastCandidates 2944 12 factorSeeds periods=[] := by decide +kernel
#print axioms actual_candidates
end CubicGridPost2944
