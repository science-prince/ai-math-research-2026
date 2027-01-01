import ExactCubicH1
namespace DeeperH1ImportReceipt
open DeeperExactCubicH1

theorem _root_.DeeperH1ImportReceipt.checked_exact_h1
    (finite : ∀ j p m : ℕ, j<8557458 → (25+24*j).Prime → (m%6=2 ∨ m%6=4) →
      p^3+(25+24*j)≠(25+24*j)^m+p) : H1 := exactH1_of_finite finite

#print axioms checked_exact_h1
end DeeperH1ImportReceipt
