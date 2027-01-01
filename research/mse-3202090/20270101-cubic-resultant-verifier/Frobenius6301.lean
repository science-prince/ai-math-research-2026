import Frobenius
namespace CubicFrobenius
open CubicForbiddenGroupBit
set_option maxRecDepth 9000
set_option maxHeartbeats 9000000
def ys6301 : List Nat := [46,103,177,283,508,606,608,635,707,750,829,1048,1050,1490,1556,1596,1623,1791,1833,1928,2106,2113,2208,2326,2568,2810,2920,3139,3177,3330,3340,3390,3544,3553,3663,3684,3747,3773,3853,3955,4061,4252,4431,4619,4684,4740,4859,4865,4929,4945,5026,5183,5214,5228,5278,5536,5650,5809,5912,5935,5941,5986,6003,6112,6278,6291]
#time theorem prime6301 : Nat.Prime 6301 := by norm_num
#time theorem fast6301 : ys6301.all (reject 6301)=true := by decide +kernel
theorem ready6301 : readyCompact 6301 (.listed ys6301)=true :=
  ready_by_resultant 6301 ys6301 prime6301 fast6301
#print axioms prime6301
#print axioms fast6301
#print axioms ready6301
end CubicFrobenius
