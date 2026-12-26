import V821MiddlePhysical
import V820Band1Box0
import V820Band1Box1
import V820Band1Box2
import V820Band1Box3
import V820Band1Box4
import V820Band1Box5
import V825M64
import V825M65
import V825M70
import V825M71

namespace A023393OriginalMiddleBand
open A023393CompactMixed A023393CompactUniform A023393MiddlePhysical
open A023393CoarseInventory A023393CoarseCycles A023393CoarseRefinement A023393LiteralCover
open V815A023393PriorProjectionSmall V815A023393M5
noncomputable section

theorem all_middle_roots (b : Fin 6) (q : Fin 36) {m θ : Nat → ℝ}
    (P : Pose (middleAt b) (phaseAt q) m θ) : False := by
  by_cases E : b=1 ∧ q.val∈([28,29,34,35]:List Nat)
  · obtain ⟨rfl,D⟩ := E
    simp only [List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with h|h|h|h
    · have Q : q=(28:Fin 36) := Fin.ext h
      subst q
      exact final_1_64 P
    · have Q : q=(29:Fin 36) := Fin.ext h
      subst q
      exact final_1_65 P
    · have Q : q=(34:Fin 36) := Fin.ext h
      subst q
      exact final_1_70 P
    · have Q : q=(35:Fin 36) := Fin.ext h
      subst q
      exact final_1_71 P
  · have F : almostFull b q=false := decide_eq_false E
    fin_cases b
    · exact close1_0 q F P
    · exact close1_1 q F P
    · exact close1_2 q F P
    · exact close1_3 q F P
    · exact close1_4 q F P
    · exact close1_5 q F P

theorem all_middle_poses (q : Fin 36) {m θ : Nat → ℝ} (P : Pose broadMiddle (phaseAt q) m θ) :
    False := by
  rcases closed_pose_split P 0 1200 with A|B
  · rcases closed_pose_split A 1 1550 with A₀|A₁
    · exact all_middle_roots 0 q (pose_box A₀ (in_same_box (by decide +kernel) A₀.box))
    · rcases closed_pose_split A₁ 1 1700 with A₁₀|A₁₁
      · exact all_middle_roots 1 q (pose_box A₁₀ (in_same_box (by decide +kernel) A₁₀.box))
      · exact all_middle_roots 2 q (pose_box A₁₁ (in_same_box (by decide +kernel) A₁₁.box))
  · rcases closed_pose_split B 1 1550 with B₀|B₁
    · exact all_middle_roots 3 q (pose_box B₀ (in_same_box (by decide +kernel) B₀.box))
    · rcases closed_pose_split B₁ 1 1700 with B₁₀|B₁₁
      · exact all_middle_roots 4 q (pose_box B₁₀ (in_same_box (by decide +kernel) B₁₀.box))
      · exact all_middle_roots 5 q (pose_box B₁₁ (in_same_box (by decide +kernel) B₁₁.box))

theorem physical_middle_radial_band {r θ : Fin 14 → ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (R : rad 3785 ≤ r 6 ∧ r 6 ≤ rad 3793) : False := by
  obtain ⟨q,m,a,Y⟩ := middle_physics_yields_pose P outerRadius R
  exact all_middle_poses q Y

end
end A023393OriginalMiddleBand
#print axioms A023393OriginalMiddleBand.all_middle_roots
#print axioms A023393OriginalMiddleBand.all_middle_poses
#print axioms A023393OriginalMiddleBand.physical_middle_radial_band
