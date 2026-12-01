import OMAReductions.R_Erdos888_erdos_888_variants_semiprimes_R1
import Proof

theorem OMA.solution : _root_.OMA.R_Erdos888_erdos_888_variants_semiprimes_R1.H2 := by
  intro p q r s t u v w hp hq hpq hr hs hrs ht hu htu hv hw hvw hab hbc hcd hsq
  exact Erdos888.SquarefreeSemiprimes.ordered_product
    ⟨p,q,hp,hq,hpq.ne,rfl⟩ ⟨r,s,hr,hs,hrs.ne,rfl⟩
    ⟨t,u,ht,hu,htu.ne,rfl⟩ ⟨v,w,hv,hw,hvw.ne,rfl⟩ hab hbc hcd hsq

example : _root_.OMA.R_Erdos888_erdos_888_variants_semiprimes_R1.H2 := _root_.OMA.solution

example : ∀ p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℕ,
    p₁.Prime → q₁.Prime → p₁ < q₁ → p₂.Prime → q₂.Prime → p₂ < q₂ →
    p₃.Prime → q₃.Prime → p₃ < q₃ → p₄.Prime → q₄.Prime → p₄ < q₄ →
    p₁*q₁ ≤ p₂*q₂ → p₂*q₂ ≤ p₃*q₃ → p₃*q₃ ≤ p₄*q₄ →
    IsSquare (p₁*q₁*(p₂*q₂)*(p₃*q₃)*(p₄*q₄)) → p₁*q₁*(p₄*q₄) = p₂*q₂*(p₃*q₃) :=
  _root_.OMA.solution

#print axioms OMA.solution
