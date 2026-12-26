import V806CoarseCore
import V805Refit00
import V805Refit01
import V805Refit02
import V805Refit03
import V805Refit04
import V805Refit05
import V805Refit06
import V805Refit07
import V805Refit08
import V805Refit09
import V805Refit10
import V805Refit11
import V805Refit12
import V805Refit13
import V805Refit14
import V805Refit15
namespace A023393CoarseComplete
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory A023393CoarseRefits

theorem residue_closed24 {m θ : Nat→ℝ} (p : Pose (residueAt 24).box (residueAt 24).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source17 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))) (by decide +kernel) root

theorem residue_closed25 {m θ : Nat→ℝ} (p : Pose (residueAt 25).box (residueAt 25).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source18 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))) (by decide +kernel) root

theorem residue_closed26 {m θ : Nat→ℝ} (p : Pose (residueAt 26).box (residueAt 26).chart m θ) : False := by
  exact close4 (matched_pose p (by decide +kernel))

theorem residue_closed27 {m θ : Nat→ℝ} (p : Pose (residueAt 27).box (residueAt 27).chart m θ) : False := by
  have root := ordered_pose p
  exact close13 (matched_pose root (by decide +kernel))

theorem residue_closed28 {m θ : Nat→ℝ} (p : Pose (residueAt 28).box (residueAt 28).chart m θ) : False := by
  have root := ordered_pose p
  exact close14 (matched_pose root (by decide +kernel))

theorem residue_closed29 {m θ : Nat→ℝ} (p : Pose (residueAt 29).box (residueAt 29).chart m θ) : False := by
  have root := ordered_pose p
  exact close15 (matched_pose root (by decide +kernel))

theorem residue_closed30 {m θ : Nat→ℝ} (p : Pose (residueAt 30).box (residueAt 30).chart m θ) : False := by
  exact close5 (matched_pose p (by decide +kernel))

end A023393CoarseComplete
#print axioms A023393CoarseComplete.residue_closed24
#print axioms A023393CoarseComplete.residue_closed30
