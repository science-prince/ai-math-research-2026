import V825M64Part0
import V825M64Part1
import V825M64Part2
import V825M64Part3
import V825M64Part4
namespace A023393CompactMixed
open A023393CoarseInventory A023393CoarseCycles
open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover

theorem x1_64_22 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1645, 2978, 2978, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 5 3148 with L|R
  · exact x1_64_23 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_24 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_20 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2978, 2976, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1645 with L|R
  · exact x1_64_21 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_22 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_18 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1663, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2978 with L|R
  · exact x1_64_19 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_20 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_17 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1627, 2926, 2976, 3102, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 1 1663 with L|R
  · exact x1_64_18 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_25 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_15 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2926, 2976, 3022, 3113, 3785] #[1163, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3102 with L|R
  · exact x1_64_16 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_17 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_14 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2926, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1163 with L|R
  · exact x1_64_15 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_26 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_12 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2976, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2926 with L|R
  · exact x1_64_13 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_14 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_10 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1126, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2976 with L|R
  · exact x1_64_11 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_12 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_8 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 3022, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 0 1126 with L|R
  · exact x1_64_9 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_10 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_6 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2821, 2862, 2862, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 4 3022 with L|R
  · exact x1_64_7 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_8 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_4 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2862, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2821 with L|R
  · exact x1_64_5 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_6 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_2 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1053, 1600, 2612, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 3 2862 with L|R
  · exact x1_64_3 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_4 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem x1_64_0 {m θ : Nat → ℝ} (p : Pose (fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3785] #[1200, 1700, 3031, 3090, 3183, 3183, 3793]) (phaseAt 28) m θ) : False := by
  rcases closed_pose_split (normalized_pose p) 2 2612 with L|R
  · exact x1_64_1 (pose_box L (in_same_box (by decide +kernel) L.box))
  · exact x1_64_2 (pose_box R (in_same_box (by decide +kernel) R.box))

theorem final_1_64 {m θ : Nat → ℝ} (p : Pose (middleAt 1) (phaseAt 28) m θ) : False :=
  x1_64_0 (pose_box p (in_same_box (by decide +kernel) p.box))
end A023393CompactMixed
#print axioms A023393CompactMixed.final_1_64
