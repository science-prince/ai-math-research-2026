import PrefixA0
import PrefixA256
import PrefixA512
import PrefixA576
import PrefixA640
import PostReceipt

namespace CubicCompletePrefix
open CubicInitPhaseBlock

theorem first2944 (p m j : Nat) (hj : j<2944)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h0 : j<256
  · exact CubicReplayA0.CubicInitCertified256.first256 p m j h0 hp he
  by_cases h1 : j<512
  · let i := j-256
    have h : 256+i=j := by omega
    have f := CubicReplayA256.CubicInitSparsePhaseBlock.next256 p m i (by omega)
      (by rw [h]; exact hp) he
    simpa only [h] using f
  by_cases h2 : j<576
  · let i := j-512
    have h : 512+i=j := by omega
    have f := CubicReplayA512.CubicInitSparsePhaseBlock.next64_after512 p m i (by omega)
      (by rw [h]; exact hp) he
    simpa only [h] using f
  by_cases h3 : j<640
  · let i := j-576
    have h : 576+i=j := by omega
    have f := CubicReplayA576.CubicInitSparsePhaseBlock.next64_after576 p m i (by omega)
      (by rw [h]; exact hp) he
    simpa only [h] using f
  by_cases h4 : j<896
  · let i := j-640
    have h : 640+i=j := by omega
    have f := CubicReplayA640.CubicInitSparsePhaseBlock.next256_after640 p m i (by omega)
      (by rw [h]; exact hp) he
    simpa only [h] using f
  exact CubicGridCombinedReceipt.continuous_after896 p m j (by omega) hj he hp

#print axioms first2944
end CubicCompletePrefix

