import Progress
import ForestCertificate

/-!
A rank-directed certificate on actual unordered graph edges gives the exact
Erdős 151 bound. Constructing such a certificate from the subcubic Hall
condition is a separate, written argument in scout-combinatorics/report.md;
the hypotheses below are explicit data, not asserted for arbitrary graphs.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Topic14

/-- An acyclic choice of two differently colored edges in each triangle
suffices for the original bound, with no K₄-freeness assumption needed. -/
theorem transversal_of_triangle_forest_certificate {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n)))
    (parent : Sym2 (Fin n) → Sym2 (Fin n)) (rank : Sym2 (Fin n) → ℕ)
    (hdecrease : ∀ e ∈ A, rank (parent e) < rank e)
    (howned : ∀ x y z : Fin n, G.Adj x y → G.Adj x z → G.Adj y z →
      ∃ e ∈ A, e ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))) ∧
        parent e ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n)))) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨q, hq⟩ := Erdos151Scout.forest_coloring A parent rank hdecrease
  apply transversal_of_edge_coloring G (fun x y => q s(x, y))
    (fun x y => congrArg q (Sym2.eq_swap))
  intro x y z hxy hxz hyz b hmono
  obtain ⟨e, heA, he, hp⟩ := howned x y z hxy hxz hyz
  have hsame : ∀ f ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))),
      q f = b := by
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact hmono.1
    · exact hmono.2.1
    · exact hmono.2.2
  exact hq e heA ((hsame e he).trans (hsame (parent e) hp).symm)

end Erdos151Topic14
