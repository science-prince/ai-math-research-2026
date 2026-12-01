import FormalConjectures.ErdosProblems.«554»

open SimpleGraph

theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five := by
  unfold multicolourGraphRamsey
  refine IsLeast.csInf_eq ⟨fun C ↦ ⟨0, .of_le fun _ _ h ↦ ?_⟩, ?_⟩
  · simp [h.ne, Fin.eq_zero]
  · intro n hn
    obtain ⟨_, ⟨⟨f, hf⟩⟩⟩ := hn fun _ ↦ 0
    exact Fin.le_of_injective _ hf


example : type_of% @_root_.Erdos554.multicolourGraphRamsey_one_cycleGraph_five := _root_.OMA.solution
#print axioms OMA.solution
