import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Set
import Lean.Elab.Tactic.Omega

open Function

/-- Local palette lemma for the separator collapse: if every old colour is
    represented on the partly coloured boundary, retain one representative
    per colour and use fresh colours for the rest. -/
theorem rainbow_completion {B : Type*} {t d : ℕ}
    (p : Fin t → Prop) (cS : {s // p s} → Fin d) (cB : B → Fin d)
    (cross : Fin t → B → Prop) (allOld : Surjective cS)
    (valid : ∀ s : {s // p s}, ∀ b, cross s.val b → cS s ≠ cB b) :
    ∃ C : Fin t → ℕ, Injective C ∧ (∀ s, C s < t) ∧
      ∀ s b, cross s b → C s ≠ (cB b).val := by
  classical
  choose rep hr using allOld
  let q : Fin d → Fin t := fun j => (rep j).val
  have hq : Injective q := by
    intro i j h
    have u : rep i = rep j := Subtype.ext h
    calc
      i = cS (rep i) := (hr i).symm
      _ = cS (rep j) := congrArg cS u
      _ = j := hr j
  let e : Fin d ≃ {s // s ∈ Set.range q} := Equiv.ofInjective q hq
  have hc : Fintype.card {s // s ∈ Set.range q} = d := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  let g : {s // s ∉ Set.range q} ≃ Fin (t-d) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (fun s => s ∈ Set.range q), Fintype.card_fin, hc])
  have hdt : d ≤ t := by
    simpa using Fintype.card_le_of_injective q hq
  let C : Fin t → ℕ := fun s =>
    if h : s ∈ Set.range q then (e.symm ⟨s,h⟩).val else d + (g ⟨s,h⟩).val
  refine ⟨C, ?_, ?_, ?_⟩
  · intro s v h
    by_cases hs : s ∈ Set.range q <;> by_cases hv : v ∈ Set.range q
    · simp only [C, dif_pos hs, dif_pos hv] at h
      exact congrArg Subtype.val (e.symm.injective (Fin.ext h))
    · simp only [C, dif_pos hs, dif_neg hv] at h
      have hi := (e.symm ⟨s,hs⟩).isLt
      omega
    · simp only [C, dif_neg hs, dif_pos hv] at h
      have hi := (e.symm ⟨v,hv⟩).isLt
      omega
    · simp only [C, dif_neg hs, dif_neg hv] at h
      have hg : (g ⟨s,hs⟩).val = (g ⟨v,hv⟩).val := by omega
      exact congrArg Subtype.val (g.injective (Fin.ext hg))
  · intro s
    by_cases hs : s ∈ Set.range q
    · simp only [C, dif_pos hs]
      exact lt_of_lt_of_le (e.symm ⟨s,hs⟩).isLt hdt
    · simp only [C, dif_neg hs]
      have hi := (g ⟨s,hs⟩).isLt
      omega
  · intro s b edge
    by_cases hs : s ∈ Set.range q
    · simp only [C, dif_pos hs]
      have he : q (e.symm ⟨s,hs⟩) = s := by
        exact congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩)
      let j := e.symm ⟨s,hs⟩
      have hed : cross (rep j).val b := by
        change cross (q j) b
        rw [show q j = s from he]
        exact edge
      intro heq
      apply valid (rep j) b hed
      exact (hr j).trans (Fin.ext heq)
    · simp only [C, dif_neg hs]
      have hi := (cB b).isLt
      omega

#print axioms rainbow_completion
/-- No rainbow extension implies that every locally legal partial colouring
    leaves at least one colour for the new apex on that part. -/
theorem absent_apex_colour {B : Type*} {t d : ℕ} (hdt : d ≤ t)
    (p : Fin t → Prop) (cS : {s // p s} → Fin d) (cB : B → Fin d)
    (inside : B → B → Prop) (cross : Fin t → B → Prop)
    (proper : ∀ u v, inside u v → cB u ≠ cB v)
    (valid : ∀ s : {s // p s}, ∀ b, cross s.val b → cS s ≠ cB b)
    (noRainbow : ¬ ∃ (C : Fin t → Fin t) (D : B → Fin t),
      Injective C ∧ (∀ u v, inside u v → D u ≠ D v) ∧
      ∀ s b, cross s b → C s ≠ D b) :
    ∃ j : Fin d, ∀ s, cS s ≠ j := by
  classical
  by_contra h
  have allOld : Surjective cS := by
    intro j
    by_contra hj
    exact h ⟨j, fun s hs => hj ⟨s, hs⟩⟩
  obtain ⟨C, he, hC, reset⟩ := rainbow_completion p cS cB cross allOld valid
  apply noRainbow
  refine ⟨fun s => ⟨C s, hC s⟩, fun b => Fin.castLE hdt (cB b), ?_, ?_, ?_⟩
  · intro s v hh
    exact he (congrArg Fin.val hh)
  · intro u v edge hh
    have hh' := congrArg (fun z : Fin t => z.val) hh
    exact proper u v edge (Fin.ext (by exact hh'))
  · intro s b edge hh
    exact reset s b edge (congrArg Fin.val hh)

/-- If no colour is available for a universal hub adjacent to all ports,
    every colour has a distinct port forced to that colour. -/
theorem forced_port_per_label {W C : Type*} (allowed : W → C → Prop)
    (nonempty : ∀ w, ∃ c, allowed w c)
    (noHub : ¬ ∃ (c : C) (f : W → C), ∀ w, allowed w (f w) ∧ f w ≠ c) :
    ∃ rep : C → W, Injective rep ∧ ∀ c d, allowed (rep c) d ↔ d = c := by
  classical
  have hex (c : C) : ∃ w : W, ∀ d, allowed w d ↔ d = c := by
    by_contra h
    have hother (w : W) : ∃ d, allowed w d ∧ d ≠ c := by
      by_contra hw
      have hone (d : C) (hd : allowed w d) : d = c := by
        by_contra hc
        exact hw ⟨d, hd, hc⟩
      obtain ⟨d, hd⟩ := nonempty w
      exact h ⟨w, fun i => ⟨hone i, fun hi => by rwa [hi, ← hone d hd]⟩⟩
    choose f hf using hother
    exact noHub ⟨c, f, hf⟩
  choose rep hr using hex
  refine ⟨rep, ?_, hr⟩
  intro c d e
  have ha : allowed (rep c) c := (hr c c).mpr rfl
  have hb : allowed (rep d) c := e ▸ ha
  exact (hr d c).mp hb

#print axioms absent_apex_colour
#print axioms forced_port_per_label
