import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PrimeCounting
import Lean.Elab.Tactic.Omega

namespace BrocardStrengthening

theorem nth_prime_succ_gap_at_least_two (n : ℕ) (hn : 1 ≤ n) :
    n.nth Nat.Prime + 2 ≤ (n + 1).nth Nat.Prime := by
  have hp : (n.nth Nat.Prime).Prime := Nat.prime_nth_prime n
  have hq : ((n + 1).nth Nat.Prime).Prime := Nat.prime_nth_prime (n + 1)
  have hp3 : 3 ≤ n.nth Nat.Prime := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hq3 : 3 ≤ (n + 1).nth Nat.Prime := by
    exact le_trans hp3 (Nat.le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (Nat.lt_succ_self n)))
  have hlt : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
  have hop : Odd (n.nth Nat.Prime) := (Nat.Prime.odd_iff hp).2 hp3
  have hoq : Odd ((n + 1).nth Nat.Prime) := (Nat.Prime.odd_iff hq).2 hq3
  rcases hop with ⟨a, ha⟩
  rcases hoq with ⟨b, hb⟩
  omega

#print axioms nth_prime_succ_gap_at_least_two

end BrocardStrengthening
