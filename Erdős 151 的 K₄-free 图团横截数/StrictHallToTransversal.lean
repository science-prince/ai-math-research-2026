import Progress
import StrictHall

/-!
An explicit Hall surplus condition on the triangle incidence hypergraph
implies the exact Erdős 151 inequality. The surplus condition is a sufficient
condition; it is not asserted for every K₄-free graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Topic14

/-- Each graph triangle contributes its three unordered edges as a clause. -/
noncomputable def triangleClauses {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)).image
    (fun t => {s(t.1, t.2.1), s(t.1, t.2.2), s(t.2.1, t.2.2)})

theorem triangleClause_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (x y z : Fin n) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))) ∈ triangleClauses G := by
  classical
  apply mem_image.mpr
  exact ⟨(x, y, z), mem_filter.mpr ⟨mem_univ _, hxy, hxz, hyz⟩, rfl⟩

/-- Every nonempty family of triangles has more participating graph edges
than triangles. This explicit finite hypothesis suffices for the root bound. -/
theorem transversal_of_triangle_strict_hall {n : ℕ} (G : SimpleGraph (Fin n))
    (hstrict : ∀ S : Finset (Finset (Sym2 (Fin n))),
      S ⊆ triangleClauses G → S.Nonempty → S.card < (S.biUnion id).card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  obtain ⟨q, hq⟩ := Erdos151Scout.coloring_of_strict_hall (triangleClauses G) hstrict
  apply transversal_of_edge_coloring G (fun x y => q s(x, y))
    (fun x y => congrArg q Sym2.eq_swap)
  intro x y z hxy hxz hyz b hmono
  obtain ⟨e, he, f, hf, hne⟩ := hq _ (triangleClause_mem G x y z hxy hxz hyz)
  have hsame : ∀ a ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 (Fin n))),
      q a = b := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hmono.1
    · exact hmono.2.1
    · exact hmono.2.2
  exact hne ((hsame e he).trans (hsame f hf).symm)

end Erdos151Topic14
