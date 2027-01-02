import WholeTerminal
import PrefixEntire2944
namespace CubicPhase2480
open CubicInitPhaseBlock
theorem phase_entire_grid (p m j : Nat) (hj : j<8557458)
    (hm : m%2520=2480) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have md : m%6=2480%6 := by rw [←hm,Nat.mod_mod_of_dvd m (show 6∣2520 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · exact phase_remaining p m j (by omega) hj hm hp
#print axioms phase_entire_grid
end CubicPhase2480
