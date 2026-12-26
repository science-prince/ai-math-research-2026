import V825F64Part0
import V825F64Part1
import V825F64Part2
import V825F64Part3
import V825F64Part4
import V825F64Part5
import V825F64Part6
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

theorem x0_64_21 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3114, 3114, 3740] #[1163, 1645, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 3007 with L|R
  · exact x0_64_22 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_23 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_29 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1649, 3034, 3048, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 3018 with L|R
  · exact x0_64_30 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_31 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_28 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3154, 3740] #[1163, 1654, 3034, 3048, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1649 with L|R
  · exact x0_64_29 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_32 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_26 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1654, 3034, 3048, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 5 3154 with L|R
  · exact x0_64_27 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_28 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_25 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1654, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 3048 with L|R
  · exact x0_64_26 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_33 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_24 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2981, 2989, 3114, 3114, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1654 with L|R
  · exact x0_64_25 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_34 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_20 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3114, 3113, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1645 with L|R
  · exact x0_64_21 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_24 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_18 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2981, 2989, 3033, 3113, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3114 with L|R
  · exact x0_64_19 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_20 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_16 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1663, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2981 with L|R
  · exact x0_64_17 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_18 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_15 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2928, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1663 with L|R
  · exact x0_64_16 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_35 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_13 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2823, 2989, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2928 with L|R
  · exact x0_64_14 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_15 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_11 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2823, 2871, 3033, 3113, 3740] #[1163, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2989 with L|R
  · exact x0_64_12 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_13 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_10 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1163 with L|R
  · exact x0_64_11 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_36 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_8 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 3033, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1126 with L|R
  · exact x0_64_9 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_10 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_6 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2823, 2871, 2871, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3033 with L|R
  · exact x0_64_7 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_8 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_4 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2871, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2823 with L|R
  · exact x0_64_5 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_6 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_2 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2871 with L|R
  · exact x0_64_3 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_4 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x0_64_0 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2613 with L|R
  · exact x0_64_1 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x0_64_2 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem final_0_64 {m θ : Nat → ℝ} (p : Pose (rawAt 1) (phaseAt 28) m θ) : False :=
  x0_64_0 (pose_box p (in_same_box (by decide +kernel) p.box))
end A023393CompactMixed
#print axioms A023393CompactMixed.final_0_64
