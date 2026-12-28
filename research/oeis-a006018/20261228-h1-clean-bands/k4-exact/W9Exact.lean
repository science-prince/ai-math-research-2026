import W9Join
import W9Semantics

namespace WiderTripodBand

theorem exact_finite_k4 {C : Nat → Nat → Nat} (chart : LiteralArray C) :
    ∃ J, ∀ j, J≤j → C 31 (j+32) = C 31 j+32 :=
  k4_period_of_certificate chart k4_strip

#print axioms exact_finite_k4

end WiderTripodBand
