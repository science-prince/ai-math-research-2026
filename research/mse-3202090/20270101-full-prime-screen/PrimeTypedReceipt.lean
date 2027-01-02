import FullPrimeScreen
import RemainingH1

namespace IndependentPrimeScreenReceipt

theorem everyPrimeKept (j : ℕ) (inWindow : j<8554514)
    (prime : (25+24*(2944+j)).Prime) :
    CubicPrimeStrips.primeScreenFull.bits.testBit j=true := by
  exact CubicPrimeStrips.primeRetained j inWindow (CubicRemainingH1.prime_noFactors _ prime)

#print axioms everyPrimeKept
end IndependentPrimeScreenReceipt
