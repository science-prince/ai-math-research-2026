import WideSplitFinal
import PrefixEntire2944

namespace CubicContiguous7040
open CubicInitPhaseBlock

theorem first7040 (p m j : Nat) (hj : j<7040)
    (hm : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · exact CubicCompletePrefix.first2944 p m j h hm hp
  · exact CubicGridPost2944.absolute_range p m j (by omega) hj hm hp

theorem last_grid_q_exact : (25+24*(7040-1):Nat)=168961 := by decide +kernel

#print axioms first7040
#print axioms last_grid_q_exact
end CubicContiguous7040

