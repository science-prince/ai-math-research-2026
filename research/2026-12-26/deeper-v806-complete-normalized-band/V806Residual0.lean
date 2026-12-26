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

theorem residue_closed0 {m θ : Nat→ℝ} (p : Pose (residueAt 0).box (residueAt 0).chart m θ) : False := by
  have cut := keep_high p 2 2750 (fun q=>close6 (matched_pose q (by decide +kernel)))
  have root := ordered_pose cut
  exact last_case A023393OriginalKinkRoots.source0 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_self) (by decide +kernel) root

theorem residue_closed1 {m θ : Nat→ℝ} (p : Pose (residueAt 1).box (residueAt 1).chart m θ) : False := by
  have cut := keep_high p 2 2750 (fun q=>close7 (matched_pose q (by decide +kernel)))
  have root := ordered_pose cut
  exact last_case A023393OriginalKinkRoots.source1 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_self)) (by decide +kernel) root

theorem residue_closed2 {m θ : Nat→ℝ} (p : Pose (residueAt 2).box (residueAt 2).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source2 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (by decide +kernel) root

theorem residue_closed3 {m θ : Nat→ℝ} (p : Pose (residueAt 3).box (residueAt 3).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source3 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (by decide +kernel) root

theorem residue_closed4 {m θ : Nat→ℝ} (p : Pose (residueAt 4).box (residueAt 4).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source4 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (by decide +kernel) root

theorem residue_closed5 {m θ : Nat→ℝ} (p : Pose (residueAt 5).box (residueAt 5).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source5 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (by decide +kernel) root

theorem residue_closed6 {m θ : Nat→ℝ} (p : Pose (residueAt 6).box (residueAt 6).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source6 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))) (by decide +kernel) root

theorem residue_closed7 {m θ : Nat→ℝ} (p : Pose (residueAt 7).box (residueAt 7).chart m θ) : False := by
  have root := ordered_pose p
  exact last_case A023393OriginalKinkRoots.source7 (by unfold A023393OriginalKinkRoots.readyRoots; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))) (by decide +kernel) root

end A023393CoarseComplete
#print axioms A023393CoarseComplete.residue_closed0
#print axioms A023393CoarseComplete.residue_closed7
