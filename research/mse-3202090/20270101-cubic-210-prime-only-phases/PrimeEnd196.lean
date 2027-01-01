import PrimeCover196
import PrimeCert196_0
import PrimeCert196_1
import PrimeCert196_2
import PrimeCert196_3
import PrimeCert196_4
import PrimeCert196_5
import PrimeCert196_6
import PrimeCert196_7
import PrimeCert196_8
import PrimeCert196_9
import PrimeCert196_10
import PrimeCert196_11
import PrimeCert196_12
import PrimeCert196_13
import PrimeCert196_14
import PrimeCert196_15
import PrefixEntire2944
import RemainingH1
namespace PrimeCoarse196
open CubicBalancedCover CubicSevenFinePhases CubicPrimeStrips CubicPacked360Fixture CubicInitPhaseBlock
set_option maxRecDepth 75000
set_option maxHeartbeats 85000000
def packages : List (CheckedCoarse 2944 196) := [obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,obj12,obj13,obj14,obj15,obj16,obj17,obj18,obj19,obj20,obj21,obj22,obj23,obj24,obj25,obj26,obj27,obj28,obj29,obj30,obj31,obj32,obj33,obj34,obj35,obj36,obj37,obj38,obj39,obj40,obj41,obj42,obj43,obj44,obj45,obj46,obj47,obj48,obj49,obj50,obj51,obj52,obj53,obj54,obj55,obj56,obj57,obj58,obj59,obj60,obj61,obj62,obj63,obj64,obj65,obj66,obj67,obj68,obj69,obj70,obj71,obj72,obj73,obj74,obj75,obj76]
theorem exactWordKeyLink : coverKeys.positions=packages.flatMap CheckedCoarse.keys := by decide +kernel
theorem wholeGrid (p m j : Nat) (hi : j<8557458) (phase : m%360=196)
    (hp : NoFactors (25+24*j)) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have fm : m%6=196%6 := by rw [←phase,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · let i := j-2944
    have z : qAt 2944 i=25+24*j := by unfold qAt; omega
    rw [←z] at hp ⊢
    exact CubicSavedPrimeScreen.screened_closed p m 2944 8554514 196 i primeScreenFull atlas extras
      coverKeys packages (by omega) phase hp exactWordKeyLink coverage
theorem unbounded (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (phase : m%360=196) :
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
end PrimeCoarse196
