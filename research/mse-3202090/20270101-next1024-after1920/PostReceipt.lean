import PostTerminal
import ScopedTerminal1024

namespace CubicGridCombinedReceipt
open CubicInitPhaseBlock

theorem continuous_after896 (p m j : Nat) (lo : 896≤j) (hi : j<2944)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases small : j<1920
  · let a := j-896
    have eq : 896+a=j := by omega
    have h : a<1024 := by omega
    have hP : NoFactors (25+24*(896+a)) := by rwa [eq]
    have fact := CubicScoped1024.next1024_after896 p m a h hP he
    simpa only [eq] using fact
  · exact CubicGridPost1920.absolute_range p m j (by omega) hi he hp

theorem grid_end_exact : (25+24*(2944-1):Nat)=70657 := by decide +kernel

#print axioms continuous_after896
#print axioms grid_end_exact
end CubicGridCombinedReceipt

