import V825F71Part0
import V825F71Part1
import V825F71Part2
import V825F71Part3
import V825F71Part4
import V825F71Part5
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

theorem x0_71_27 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1649, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 3018 with L|R
  · exact x0_71_28 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_29 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_26 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1654, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1649 with L|R
  · exact x0_71_27 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_30 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_25 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1663, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1654 with L|R
  · exact x0_71_26 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_31 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_23 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 5 3154 with L|R
  · exact x0_71_24 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_25 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_21 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1645 with L|R
  · exact x0_71_22 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_23 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_20 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3114, 3113, 3740] #[1163, 1700, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1663 with L|R
  · exact x0_71_21 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_32 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_18 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3114 with L|R
  · exact x0_71_19 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_20 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_16 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3048, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2981 with L|R
  · exact x0_71_17 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_18 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_15 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 3048 with L|R
  · exact x0_71_16 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_33 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_13 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2928 with L|R
  · exact x0_71_14 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_15 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_11 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2823, 2871, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2989 with L|R
  · exact x0_71_12 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_13 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_10 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1163 with L|R
  · exact x0_71_11 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_34 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_8 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1126 with L|R
  · exact x0_71_9 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_10 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_6 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3033 with L|R
  · exact x0_71_7 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_8 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_4 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2823 with L|R
  · exact x0_71_5 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_6 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_2 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2871 with L|R
  · exact x0_71_3 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_4 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_71_0 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 35) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2613 with L|R
  · exact x0_71_1 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_71_2 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem final_0_71 {m θ : Nat → ℝ} (p : Pose (rawAt 1) (phaseAt 35) m θ) : False :=
  x0_71_0 (pose_box p (in_same_box (by decide +kernel) p.box))
end A023393CompactMixed
#print axioms A023393CompactMixed.final_0_71
