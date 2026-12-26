import V804CoarseInventory
namespace A023393CoarseRefits
open A023393CoarseInventory A023393LiteralCover A023393CoarseRefinement A023393CoarseCycles

def cell14 : Cell := ⟨(fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]), (phaseAt 29)⟩
def proofTree14 : Route := (.split 4 3033 (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3033, 3195, 3785]) (fromArrays #[1200, 1550, 2613, 2871, 3033, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3033, 3033, 3033, 3195, 3785]) (.fixed ⟨(fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3033, 3033, 3033, 3195, 3785]), (phaseAt 29), 4, [⟨⟨4,2,false⟩,⟨2613,3033,3033,213899⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3033,134488⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3033,134488⟩⟩, ⟨⟨3,5,false⟩,⟨2871,3033,3195,207488⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,4,false⟩,⟨2871,3033,3785,173930⟩⟩]⟩)) (.fixed ⟨(fromArrays #[1200, 1550, 2613, 2871, 3033, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785]), (phaseAt 29), 4, [⟨⟨4,2,false⟩,⟨2613,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2871,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,4,false⟩,⟨3033,3195,3785,176352⟩⟩]⟩))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 17000000 in
private theorem check14 : verified #[] cell14.chart cell14.box proofTree14=true := by decide +kernel
theorem close14 {m θ : Nat→ℝ} (h : Pose cell14.box cell14.chart m θ) : False := by
  apply verified_exhausts_or_routes (t:=proofTree14) ?_ h check14
  intro i e z _
  simp at z

end A023393CoarseRefits
#print axioms A023393CoarseRefits.close14
