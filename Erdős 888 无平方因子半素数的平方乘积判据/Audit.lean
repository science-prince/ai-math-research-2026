import Proof

example {a b c d : ℕ}
    (ha : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p*q)
    (hb : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ b = p*q)
    (hc : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ c = p*q)
    (hd : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p*q) :
    IsSquare (a*b*c*d) ↔ a*b = c*d ∨ a*c = b*d ∨ a*d = b*c :=
  _root_.Erdos888.SquarefreeSemiprimes.square_product_iff_pairing ha hb hc hd

example {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Finset.Ioc 0 n)
    (hSP : ∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ a = p*q) :
    A ⊆ Finset.Ioc 0 n ∧ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → b ≤ c → c ≤ d → IsSquare (a*b*c*d) → a*d = b*c :=
  _root_.Erdos888.SquarefreeSemiprimes.requiredCondition hA hSP

-- The source target is mentioned only through its type, never its proof value.
example : (type_of% @_root_.Erdos888.erdos_888.variants.semiprimes) →
    (type_of% @_root_.Erdos888.erdos_888.variants.semiprimes) := fun h => h

#print axioms Erdos888.SquarefreeSemiprimes.square_product_iff_pairing
#print axioms Erdos888.SquarefreeSemiprimes.ordered_product
#print axioms Erdos888.SquarefreeSemiprimes.requiredCondition
