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

theorem residue_closed16 {m θ : Nat→ℝ} (p : Pose (residueAt 16).box (residueAt 16).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source11 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))) (by decide +kernel) root

theorem residue_closed17 {m θ : Nat→ℝ} (p : Pose (residueAt 17).box (residueAt 17).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source12 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))) (by decide +kernel) root

theorem residue_closed18 {m θ : Nat→ℝ} (p : Pose (residueAt 18).box (residueAt 18).chart m θ) : False := by
  exact close2 (matched_pose p (by decide +kernel))

theorem residue_closed19 {m θ : Nat→ℝ} (p : Pose (residueAt 19).box (residueAt 19).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source13 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))) (by decide +kernel) root

theorem residue_closed20 {m θ : Nat→ℝ} (p : Pose (residueAt 20).box (residueAt 20).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source14 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))) (by decide +kernel) root

theorem residue_closed21 {m θ : Nat→ℝ} (p : Pose (residueAt 21).box (residueAt 21).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source15 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))) (by decide +kernel) root

theorem residue_closed22 {m θ : Nat→ℝ} (p : Pose (residueAt 22).box (residueAt 22).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source16 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))) (by decide +kernel) root

theorem residue_closed23 {m θ : Nat→ℝ} (p : Pose (residueAt 23).box (residueAt 23).chart m θ) : False := by
  exact close3 (matched_pose p (by decide +kernel))

end A023393CoarseComplete
#print axioms A023393CoarseComplete.residue_closed16
#print axioms A023393CoarseComplete.residue_closed23
