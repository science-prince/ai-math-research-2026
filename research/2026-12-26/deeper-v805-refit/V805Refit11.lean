import V804CoarseInventory
namespace A023393CoarseRefits
open A023393CoarseInventory A023393LiteralCover A023393CoarseRefinement A023393CoarseCycles

def cell11 : Cell := ⟨(fromArrays #[1000, 1700, 2613, 2871, 2871, 3113, 3740] #[1200, 1850, 3034, 3050, 3050, 3195, 3785]), (phaseAt 34)⟩
def proofTree11 : Route := (.fixed ⟨(fromArrays #[1000, 1700, 2613, 2871, 2871, 3113, 3740] #[1200, 1850, 3034, 3050, 3050, 3195, 3785]), (phaseAt 34), 4, [⟨⟨4,3,false⟩,⟨2871,3050,3050,212660⟩⟩, ⟨⟨3,2,false⟩,⟨2613,3034,3050,213235⟩⟩, ⟨⟨2,5,false⟩,⟨2613,3034,3195,207462⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3050,210070⟩⟩]⟩)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 17000000 in
private theorem check11 : verified #[] cell11.chart cell11.box proofTree11=true := by decide +kernel
theorem close11 {m θ : Nat→ℝ} (h : Pose cell11.box cell11.chart m θ) : False := by
  apply verified_exhausts_or_routes (t:=proofTree11) ?_ h check11
  intro i e z _
  simp at z

end A023393CoarseRefits
#print axioms A023393CoarseRefits.close11
