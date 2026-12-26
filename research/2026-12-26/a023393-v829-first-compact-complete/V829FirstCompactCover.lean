import V814RelabelAndJoin
import V820Band0Box0
import V820Band0Box1
import V820Band0Box2
import V820Band0Box3
import V820Band0Box4
import V820Band0Box5
import V825F64
import V825F65
import V825F70
import V825F71

namespace A023393OriginalFirstCompact
open A023393CompactMixed A023393CompactUniform
open A023393CoarseInventory A023393CoarseCycles A023393CoarseRefinement A023393LiteralCover
noncomputable section

theorem all_first_roots (b : Fin 6) (q : Fin 36) {m θ : Nat → ℝ}
    (P : Pose (rawAt b) (phaseAt q) m θ) : False := by
  by_cases E : b=1 ∧ q.val∈([28,29,34,35]:List Nat)
  · obtain ⟨rfl,D⟩ := E
    simp only [List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with h|h|h|h
    · have Q : q=(28:Fin 36) := Fin.ext h
      subst q
      exact final_0_64 P
    · have Q : q=(29:Fin 36) := Fin.ext h
      subst q
      exact final_0_65 P
    · have Q : q=(34:Fin 36) := Fin.ext h
      subst q
      exact final_0_70 P
    · have Q : q=(35:Fin 36) := Fin.ext h
      subst q
      exact final_0_71 P
  · have F : almostFull b q=false := decide_eq_false E
    fin_cases b
    · exact close0_0 q F P
    · exact close0_1 q F P
    · exact close0_2 q F P
    · exact close0_3 q F P
    · exact close0_4 q F P
    · exact close0_5 q F P

def broadFirstCompact : RadiusBox := fromArrays #[1000,1414,2193,2635,2828,3113,3740]
  #[1420,1850,3034,3107,3195,3195,3785]

theorem all_first_poses (q : Fin 36) {m θ : Nat → ℝ} (P : Pose broadFirstCompact (phaseAt q) m θ) :
    False := by
  rcases closed_pose_split P 0 1200 with A|B
  · rcases closed_pose_split A 1 1550 with A₀|A₁
    · exact all_first_roots 0 q (pose_box A₀ (in_same_box (by decide +kernel) A₀.box))
    · rcases closed_pose_split A₁ 1 1700 with A₁₀|A₁₁
      · exact all_first_roots 1 q (pose_box A₁₀ (in_same_box (by decide +kernel) A₁₀.box))
      · exact all_first_roots 2 q (pose_box A₁₁ (in_same_box (by decide +kernel) A₁₁.box))
  · rcases closed_pose_split B 1 1550 with B₀|B₁
    · exact all_first_roots 3 q (pose_box B₀ (in_same_box (by decide +kernel) B₀.box))
    · rcases closed_pose_split B₁ 1 1700 with B₁₀|B₁₁
      · exact all_first_roots 4 q (pose_box B₁₀ (in_same_box (by decide +kernel) B₁₀.box))
      · exact all_first_roots 5 q (pose_box B₁₁ (in_same_box (by decide +kernel) B₁₁.box))

end
end A023393OriginalFirstCompact
#print axioms A023393OriginalFirstCompact.all_first_roots
#print axioms A023393OriginalFirstCompact.all_first_poses
