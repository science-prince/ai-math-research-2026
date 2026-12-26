import V825M65Part0
import V825M65Part1
import V825M65Part2
import V825M65Part3
import V825M65Part4
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

theorem x1_65_22 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2978, 2978, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 5 3148 with L|R
  · exact x1_65_23 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_24 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_20 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2978, 2976, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1645 with L|R
  · exact x1_65_21 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_22 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_18 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2978 with L|R
  · exact x1_65_19 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_20 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_17 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1663 with L|R
  · exact x1_65_18 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_25 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_15 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2926, 2976, 3022, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3102 with L|R
  · exact x1_65_16 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_17 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_14 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2926, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1163 with L|R
  · exact x1_65_15 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_26 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_12 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2926 with L|R
  · exact x1_65_13 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_14 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_10 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2976 with L|R
  · exact x1_65_11 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_12 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_8 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1126 with L|R
  · exact x1_65_9 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_10 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_6 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 2862, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3022 with L|R
  · exact x1_65_7 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_8 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_4 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2862, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2821 with L|R
  · exact x1_65_5 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_6 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_2 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2862 with L|R
  · exact x1_65_3 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_4 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_65_0 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 29) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2612 with L|R
  · exact x1_65_1 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_65_2 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem final_1_65 {m θ : Nat → ℝ} (p : Pose (middleAt 1) (phaseAt 29) m θ) : False :=
  x1_65_0 (pose_box p (in_same_box (by decide +kernel) p.box))
end A023393CompactMixed
#print axioms A023393CompactMixed.final_1_65
