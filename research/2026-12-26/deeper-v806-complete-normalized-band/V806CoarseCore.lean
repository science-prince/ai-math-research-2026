import V804CoarseAll
import V799AllOriginalKinkRoots
namespace A023393CoarseComplete
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory
open A023393KinkCover (norm ordered_box_normalization)

theorem ordered_pose {B C m θ} (p : Pose B C m θ) : Pose (norm B) C m θ :=
  pose_box p (ordered_box_normalization p.box (fun _ _ h=>p.increasing h))

theorem keep_low {B C m θ} (P : Pose B C m θ) (i : Fin 7) (k : Nat)
    (bad : Pose (rightBox B i k) C m θ→False) : Pose (leftBox B i k) C m θ := by
  rcases closed_pose_split P i k with l | r
  · exact l
  · exact (bad r).elim

theorem keep_high {B C m θ} (P : Pose B C m θ) (i : Fin 7) (k : Nat)
    (bad : Pose (leftBox B i k) C m θ→False) : Pose (rightBox B i k) C m θ := by
  rcases closed_pose_split P i k with l | r
  · exact (bad l).elim
  · exact r

theorem last_case {B C m θ} (s : A023393OriginalKinkRoots.Source)
    (S : s∈A023393OriginalKinkRoots.readyRoots) (M : cellEqual B C ⟨s.root.b,s.chart⟩=true)
    (P : Pose B C m θ) : False := by
  have Q := matched_pose P M
  exact A023393OriginalKinkRoots.nineteen_normalized_original_boxes_infeasible S
    Q.box Q.positive Q.range Q.outer Q.increasing Q.separated Q.innerSorted Q.outerSorted

def residueAt (i : Nat) : Cell :=
  residuals[i]?.getD ⟨fromArrays #[] #[],⟨[],[]⟩⟩

end A023393CoarseComplete
#print axioms A023393CoarseComplete.last_case
