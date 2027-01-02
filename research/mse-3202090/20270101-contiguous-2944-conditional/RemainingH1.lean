import PrefixEntire2944
import ExactCubicH1

namespace CubicRemainingH1
open DeeperExactCubicH1 CubicInitPhaseBlock

def RemainingGridClosed : Prop :=
  ∀ j p m : ℕ, 2944≤j → j<8557458 → (25+24*j).Prime → (m%6=2∨m%6=4) →
    p^3+(25+24*j)≠(25+24*j)^m+p

theorem prime_noFactors (q : Nat) (p : q.Prime) : NoFactors q := by
  intro a b eq
  have d : a∣q := ⟨b,eq.symm⟩
  rcases (Nat.dvd_prime p).mp d with h|h
  · exact Or.inl h
  · subst a
    refine Or.inr (Nat.eq_of_mul_eq_mul_left p.pos ?_)
    rwa [Nat.mul_one]

theorem exactH1_of_remaining (rem : RemainingGridClosed) : H1 := by
  apply exactH1_of_finite
  intro j p m hj hq hm
  by_cases hsmall : j<2944
  · exact CubicCompletePrefix.first2944 p m j hsmall hm (prime_noFactors _ hq)
  · exact rem j p m (by omega) hj hq hm

#print axioms prime_noFactors
#print axioms exactH1_of_remaining
end CubicRemainingH1

