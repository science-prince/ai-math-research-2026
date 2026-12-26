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

theorem residue_closed8 {m θ : Nat→ℝ} (p : Pose (residueAt 8).box (residueAt 8).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source8 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))) (by decide +kernel) root

theorem residue_closed9 {m θ : Nat→ℝ} (p : Pose (residueAt 9).box (residueAt 9).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source9 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))) (by decide +kernel) root

theorem residue_closed10 {m θ : Nat→ℝ} (p : Pose (residueAt 10).box (residueAt 10).chart m θ) : False := by
  have cut := keep_low p 4 3050 (fun q=>close8 (matched_pose q (by decide +kernel)))
  have root := ordered_pose cut
  exact close10 (matched_pose root (by decide +kernel))

theorem residue_closed11 {m θ : Nat→ℝ} (p : Pose (residueAt 11).box (residueAt 11).chart m θ) : False := by
  exact close0 (matched_pose p (by decide +kernel))

theorem residue_closed12 {m θ : Nat→ℝ} (p : Pose (residueAt 12).box (residueAt 12).chart m θ) : False := by
  have cut := keep_low p 4 3050 (fun q=>close9 (matched_pose q (by decide +kernel)))
  have root := ordered_pose cut
  exact close11 (matched_pose root (by decide +kernel))

theorem residue_closed13 {m θ : Nat→ℝ} (p : Pose (residueAt 13).box (residueAt 13).chart m θ) : False := by
  exact close1 (matched_pose p (by decide +kernel))

theorem residue_closed14 {m θ : Nat→ℝ} (p : Pose (residueAt 14).box (residueAt 14).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source10 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))) (by decide +kernel) root

theorem residue_closed15 {m θ : Nat→ℝ} (p : Pose (residueAt 15).box (residueAt 15).chart m θ) : False := by
  have root := ordered_pose p
  exact close12 (matched_pose root (by decide +kernel))

end A023393CoarseComplete
#print axioms A023393CoarseComplete.residue_closed8
#print axioms A023393CoarseComplete.residue_closed15
