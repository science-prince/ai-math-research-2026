import Main
example : _root_.OMA.R_oeis_a004277_R1.H1 := _root_.OMA.solution
example : ∀ k : ℕ, 0 < k → Even k → k ≤ 100 →
    ∃ n : ℕ, Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n = k := _root_.OMA.solution
#print axioms OMA.solution
