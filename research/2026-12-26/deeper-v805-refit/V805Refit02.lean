import V804CoarseInventory
namespace A023393CoarseRefits
open A023393CoarseInventory A023393LiteralCover A023393CoarseRefinement A023393CoarseCycles

def cell2 : Cell := ⟨(fromArrays #[1263, 1483, 2193, 2871, 2871, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785]), (phaseAt 25)⟩
def proofTree2 : Route := (.split 0 1302 (fromArrays #[1263, 1483, 2193, 2871, 2871, 3113, 3740] #[1302, 1550, 3034, 3107, 3195, 3195, 3785]) (fromArrays #[1302, 1483, 2193, 2871, 2871, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785]) (.narrow (fromArrays #[1263, 1518, 2193, 2871, 2871, 3113, 3740] #[1302, 1550, 3034, 3107, 3195, 3195, 3785]) (.fixed ⟨(fromArrays #[1263, 1518, 2193, 2871, 2871, 3113, 3740] #[1302, 1550, 3034, 3107, 3195, 3195, 3785]), (phaseAt 25), 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1518,1550,3195,159169⟩⟩, ⟨⟨1,0,true⟩,⟨1263,1302,1550,492043⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1302,3034,152563⟩⟩]⟩)) (.fixed ⟨(fromArrays #[1302, 1483, 2193, 2871, 2871, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785]), (phaseAt 25), 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1483,1550,3195,152656⟩⟩, ⟨⟨1,0,true⟩,⟨1302,1341,1550,484398⟩⟩, ⟨⟨0,2,false⟩,⟨1302,1341,3034,161907⟩⟩]⟩))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 17000000 in
private theorem check2 : verified #[] cell2.chart cell2.box proofTree2=true := by decide +kernel
theorem close2 {m θ : Nat→ℝ} (h : Pose cell2.box cell2.chart m θ) : False := by
  apply verified_exhausts_or_routes (t:=proofTree2) ?_ h check2
  intro i e z _
  simp at z

end A023393CoarseRefits
#print axioms A023393CoarseRefits.close2
