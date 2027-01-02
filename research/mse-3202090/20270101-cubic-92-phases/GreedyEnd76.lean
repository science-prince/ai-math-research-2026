import GreedyCover76
import GreedyCert76_0
import GreedyCert76_1
import GreedyCert76_2
import GreedyCert76_3
import GreedyCert76_4
import GreedyCert76_5
import GreedyCert76_6
import GreedyCert76_7
import GreedyCert76_8
import GreedyCert76_9
import GreedyCert76_10
import GreedyCert76_11
import GreedyCert76_12
import GreedyCert76_13
import GreedyCert76_14
import GreedyCert76_15
import GreedyCert76_16
import GreedyCert76_17
import GreedyCert76_18
import GreedyCert76_19
import GreedyCert76_20
import GreedyCert76_21
import GreedyCert76_22
import GreedyCert76_23
import PrefixEntire2944
import RemainingH1
namespace GreedyCoarse76
open CubicBalancedCover CubicSevenFinePhases CubicGreedyFactorData CubicPacked360Fixture CubicInitPhaseBlock
set_option maxRecDepth 75000
set_option maxHeartbeats 85000000
def packages : List (CheckedCoarse 2944 76) := [obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,obj12,obj13,obj14,obj15,obj16,obj17,obj18,obj19,obj20,obj21,obj22,obj23,obj24,obj25,obj26,obj27,obj28,obj29,obj30,obj31,obj32,obj33,obj34,obj35,obj36,obj37,obj38,obj39,obj40,obj41,obj42,obj43,obj44,obj45,obj46,obj47,obj48,obj49,obj50,obj51,obj52,obj53,obj54,obj55,obj56,obj57,obj58,obj59,obj60,obj61,obj62,obj63,obj64,obj65,obj66,obj67,obj68,obj69,obj70,obj71,obj72,obj73,obj74,obj75,obj76,obj77,obj78,obj79,obj80,obj81,obj82,obj83,obj84,obj85,obj86,obj87,obj88,obj89,obj90,obj91,obj92,obj93,obj94,obj95,obj96,obj97,obj98,obj99,obj100,obj101,obj102,obj103,obj104,obj105,obj106,obj107,obj108,obj109,obj110,obj111,obj112,obj113,obj114,obj115]
theorem exactWordKeyLink : coverKeys.positions=packages.flatMap CheckedCoarse.keys := by decide +kernel
theorem wholeGrid (p m j : Nat) (hi : j<8557458) (phase : m%360=76)
    (hp : NoFactors (25+24*j)) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have fm : m%6=76%6 := by rw [←phase,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · let i := j-2944
    have z : qAt 2944 i=25+24*j := by unfold qAt; omega
    rw [←z] at hp ⊢
    exact CubicAugmentedCover.covered360 p m 2944 8554514 76 i groups601 atlas extras
      coverKeys packages (by omega) phase hp exactWordKeyLink coverage
theorem unbounded (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (phase : m%360=76) :
    p^3≠q^m+(p-q) := by
  intro eqn
  have m0 : m%360≤m := Nat.mod_le _ _
  have hm : 14≤m := by omega
  have ev : m%2=0 := by rw [←Nat.mod_mod_of_dvd m (show 2∣360 by decide),phase]
  obtain ⟨j,hj⟩ := DeeperExactCubicH1.even_base_grid hq op oq qp ev eqn
  have upper := Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn
  have bound : j<8557458 := by omega
  have pn : CubicInitPhaseBlock.NoFactors (25+24*j) :=
    CubicRemainingH1.prime_noFactors _ (hj ▸ hq)
  apply wholeGrid p m j bound phase pn
  rw [←hj]
  omega
#print axioms exactWordKeyLink
#print axioms wholeGrid
#print axioms unbounded
end GreedyCoarse76
