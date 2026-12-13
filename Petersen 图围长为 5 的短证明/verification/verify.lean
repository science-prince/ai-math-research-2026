import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fintype.Powerset

namespace SimpleGraph

abbrev PetersenVertex : Type := {s : Finset (Fin 5) // s.card = 2}

def petersenGraph : SimpleGraph PetersenVertex where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hc := s.2
    rw [disjoint_self.mp h] at hc
    simp at hc⟩

instance : DecidableRel petersenGraph.Adj := fun s t =>
  inferInstanceAs (Decidable (Disjoint s.1 t.1))

def petersenVertex01 : PetersenVertex := ⟨{0, 1}, by decide⟩

instance : Nonempty PetersenVertex := ⟨petersenVertex01⟩

theorem card_petersenVertex : Fintype.card PetersenVertex = 10 := by decide

theorem petersenGraph_degree (v : PetersenVertex) : petersenGraph.degree v = 3 := by
  revert v; decide

end SimpleGraph

namespace WrittenOnTheWallII.Test
open SimpleGraph
abbrev PetersenGraph : SimpleGraph PetersenVertex := petersenGraph
end WrittenOnTheWallII.Test

open SimpleGraph Walk

theorem OMA.solution : WrittenOnTheWallII.Test.PetersenGraph.girth = 5 :=
  congrArg (·.toNat) <| le_antisymm
    (let ⟨_, ⟨_, u⟩, h⟩ := (by decide :
      ∃ a, ∃ p : {p : petersenGraph.Walk a a | p.length = 5}, p.1.edges.Nodup)
    u ▸ IsCircuit.egirth_le_length ⟨⟨h⟩, by grind⟩)
    (le_egirth.2 fun a w h => not_lt.1 fun l => h.1.2
      ((by decide : ∀ a (p : {p : petersenGraph.Walk a a | p.length < 5}),
        p.1.edges.Nodup → p.1 = nil) a ⟨w, by simp_all⟩ h.1.1.1))

#print axioms OMA.solution
