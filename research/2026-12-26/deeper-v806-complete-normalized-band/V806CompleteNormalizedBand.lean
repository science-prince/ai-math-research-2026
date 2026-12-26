import V806Residual0
import V806Residual1
import V806Residual2
import V806Residual3
import Mathlib.Tactic.IntervalCases
namespace A023393CoarseComplete
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory

theorem all_31_closed {m θ : Nat→ℝ} : Handler m θ := by
  intro i e E P
  have ilt : i < 31 := by
    by_contra! h
    have Z : residuals[i]?=none := Array.getElem?_eq_none_iff.mpr (by simpa only [inventory_sizes.2.2] using h)
    rw [Z] at E
    contradiction
  interval_cases i
  · change some (residueAt 0)=some e at E
    have M := Option.some.inj E
    exact residue_closed0 (M.symm ▸ P)
  · change some (residueAt 1)=some e at E
    have M := Option.some.inj E
    exact residue_closed1 (M.symm ▸ P)
  · change some (residueAt 2)=some e at E
    have M := Option.some.inj E
    exact residue_closed2 (M.symm ▸ P)
  · change some (residueAt 3)=some e at E
    have M := Option.some.inj E
    exact residue_closed3 (M.symm ▸ P)
  · change some (residueAt 4)=some e at E
    have M := Option.some.inj E
    exact residue_closed4 (M.symm ▸ P)
  · change some (residueAt 5)=some e at E
    have M := Option.some.inj E
    exact residue_closed5 (M.symm ▸ P)
  · change some (residueAt 6)=some e at E
    have M := Option.some.inj E
    exact residue_closed6 (M.symm ▸ P)
  · change some (residueAt 7)=some e at E
    have M := Option.some.inj E
    exact residue_closed7 (M.symm ▸ P)
  · change some (residueAt 8)=some e at E
    have M := Option.some.inj E
    exact residue_closed8 (M.symm ▸ P)
  · change some (residueAt 9)=some e at E
    have M := Option.some.inj E
    exact residue_closed9 (M.symm ▸ P)
  · change some (residueAt 10)=some e at E
    have M := Option.some.inj E
    exact residue_closed10 (M.symm ▸ P)
  · change some (residueAt 11)=some e at E
    have M := Option.some.inj E
    exact residue_closed11 (M.symm ▸ P)
  · change some (residueAt 12)=some e at E
    have M := Option.some.inj E
    exact residue_closed12 (M.symm ▸ P)
  · change some (residueAt 13)=some e at E
    have M := Option.some.inj E
    exact residue_closed13 (M.symm ▸ P)
  · change some (residueAt 14)=some e at E
    have M := Option.some.inj E
    exact residue_closed14 (M.symm ▸ P)
  · change some (residueAt 15)=some e at E
    have M := Option.some.inj E
    exact residue_closed15 (M.symm ▸ P)
  · change some (residueAt 16)=some e at E
    have M := Option.some.inj E
    exact residue_closed16 (M.symm ▸ P)
  · change some (residueAt 17)=some e at E
    have M := Option.some.inj E
    exact residue_closed17 (M.symm ▸ P)
  · change some (residueAt 18)=some e at E
    have M := Option.some.inj E
    exact residue_closed18 (M.symm ▸ P)
  · change some (residueAt 19)=some e at E
    have M := Option.some.inj E
    exact residue_closed19 (M.symm ▸ P)
  · change some (residueAt 20)=some e at E
    have M := Option.some.inj E
    exact residue_closed20 (M.symm ▸ P)
  · change some (residueAt 21)=some e at E
    have M := Option.some.inj E
    exact residue_closed21 (M.symm ▸ P)
  · change some (residueAt 22)=some e at E
    have M := Option.some.inj E
    exact residue_closed22 (M.symm ▸ P)
  · change some (residueAt 23)=some e at E
    have M := Option.some.inj E
    exact residue_closed23 (M.symm ▸ P)
  · change some (residueAt 24)=some e at E
    have M := Option.some.inj E
    exact residue_closed24 (M.symm ▸ P)
  · change some (residueAt 25)=some e at E
    have M := Option.some.inj E
    exact residue_closed25 (M.symm ▸ P)
  · change some (residueAt 26)=some e at E
    have M := Option.some.inj E
    exact residue_closed26 (M.symm ▸ P)
  · change some (residueAt 27)=some e at E
    have M := Option.some.inj E
    exact residue_closed27 (M.symm ▸ P)
  · change some (residueAt 28)=some e at E
    have M := Option.some.inj E
    exact residue_closed28 (M.symm ▸ P)
  · change some (residueAt 29)=some e at E
    have M := Option.some.inj E
    exact residue_closed29 (M.symm ▸ P)
  · change some (residueAt 30)=some e at E
    have M := Option.some.inj E
    exact residue_closed30 (M.symm ▸ P)

theorem normalized_first_band_all_charts {m θ : Nat→ℝ} (b : Fin 6) (q : Fin 36)
    (p : Pose (rawAt b) (phaseAt q) m θ) : False := initial_216_cover all_31_closed b q p

def broadFirst : RadiusBox := fromArrays #[1000,1414,2193,2635,2828,3113,3740] #[1420,1850,3034,3107,3195,3195,3785]
theorem broad_first_cover {m θ : Nat→ℝ} (q : Fin 36) (p : Pose broadFirst (phaseAt q) m θ) : False := by
  rcases closed_pose_split p 0 1200 with A | B
  · rcases closed_pose_split A 1 1550 with A₀ | A₁
    · exact normalized_first_band_all_charts 0 q (pose_box A₀ (in_same_box (by decide +kernel) A₀.box))
    · rcases closed_pose_split A₁ 1 1700 with A₁₀ | A₁₁
      · exact normalized_first_band_all_charts 1 q (pose_box A₁₀ (in_same_box (by decide +kernel) A₁₀.box))
      · exact normalized_first_band_all_charts 2 q (pose_box A₁₁ (in_same_box (by decide +kernel) A₁₁.box))
  · rcases closed_pose_split B 1 1550 with B₀ | B₁
    · exact normalized_first_band_all_charts 3 q (pose_box B₀ (in_same_box (by decide +kernel) B₀.box))
    · rcases closed_pose_split B₁ 1 1700 with B₁₀ | B₁₁
      · exact normalized_first_band_all_charts 4 q (pose_box B₁₀ (in_same_box (by decide +kernel) B₁₀.box))
      · exact normalized_first_band_all_charts 5 q (pose_box B₁₁ (in_same_box (by decide +kernel) B₁₁.box))

end A023393CoarseComplete
#print axioms A023393CoarseComplete.all_31_closed
#print axioms A023393CoarseComplete.normalized_first_band_all_charts
#print axioms A023393CoarseComplete.broad_first_cover
