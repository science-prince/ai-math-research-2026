import FormalConjectures.ErdosProblems.«1171»

/-!
Uses the universe transport of the accepted proof; compare PR #251800.
Set.Pairwise.image transports both homogeneous sets, and an actual edge
in the three-point set forces the returned color into the smaller palette.
-/
open Ordinal Cardinal
abbrev W := (ω₁ ^ 2).ToType

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k l h c
  let ⟨r⟩ := (@lift_type_eq.{_, _, 0} W W LT.lt LT.lt).1 (by simp [sq])
  obtain ⟨A, m, t⟩ | ⟨i, A, m, t⟩ := h fun p => ⟨c (p.map r), by omega⟩
  refine .inl ⟨r '' A, ?_, ?_⟩
  on_goal 3 => refine .inr ⟨⟨i, ?_⟩, r '' A, ?_, ?_⟩
  any_goals
    apply Set.Pairwise.image
    intro
    simp at m
    grind
  · rw [← Ordinal.lift_inj.{u_1}, ← lift_type_eq (r := LT.lt) |>.2 ⟨⟨r.1.image A, r.2⟩⟩]
    simp [t]
  · have ⟨⟨x,a⟩,⟨y,b⟩,n⟩ := two_le_iff.1 (by simp [t] : 2 ≤ #A)
    grind [m x a y b (by grind)]
  · simpa [t] using mk_image_eq_lift r A r.injective

