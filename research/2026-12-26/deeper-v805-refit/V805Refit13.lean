import V804CoarseInventory
namespace A023393CoarseRefits
open A023393CoarseInventory A023393LiteralCover A023393CoarseRefinement A023393CoarseCycles

def cell13 : Cell := ⟨(fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]), (phaseAt 28)⟩
def proofTree13 : Route := (.split 4 3033 (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3033, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 3033, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3033, 3033, 3033, 3195, 3785]) (.fixed ⟨(fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3033, 3033, 3033, 3195, 3785]), (phaseAt 28), 4, [⟨⟨4,2,false⟩,⟨2613,3033,3033,213899⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3033,134488⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3033,134488⟩⟩, ⟨⟨3,5,false⟩,⟨2871,3033,3195,207488⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,4,false⟩,⟨2871,3033,3785,173930⟩⟩]⟩)) (.fixed ⟨(fromArrays #[1200, 1550, 2613, 2871, 3033, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]), (phaseAt 28), 4, [⟨⟨4,2,false⟩,⟨2613,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2871,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,4,false⟩,⟨3033,3195,3785,176352⟩⟩]⟩))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 17000000 in
private theorem check13 : verified #[] cell13.chart cell13.box proofTree13=true := by decide +kernel
theorem close13 {m θ : Nat→ℝ} (h : Pose cell13.box cell13.chart m θ) : False := by
  apply verified_exhausts_or_routes (t:=proofTree13) ?_ h check13
  intro i e z _
  simp at z

end A023393CoarseRefits
#print axioms A023393CoarseRefits.close13
