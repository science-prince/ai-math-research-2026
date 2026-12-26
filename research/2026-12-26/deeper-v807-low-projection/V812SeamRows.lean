import V812SeamCore
namespace A023393LowProjection

def seamRow0 : Row := ⟨1263,1420,1414,1550,82163,137337,469489,2690,2740,190515,245689,167930,169639⟩
def seamRow1 : Row := ⟨1000,1420,1550,1700,0,164534,439779,2690,2000,193028,0,167930,102097⟩
def seamRow2 : Row := ⟨1000,1420,1700,1850,0,184002,411633,2690,2000,201706,0,167930,102097⟩
def seamRow3 : Row := ⟨1000,1200,1850,1960,0,196922,412102,2690,2000,188317,0,167930,102097⟩
def seamRow4 : Row := ⟨1200,1420,1850,1960,22980,196922,391629,2690,2000,208790,0,167930,102097⟩
def changedInterior10 : Program := ⟨[6, 2, 0, 3, 4, 1, 5],[(3,⟨0,[⟨⟨0,3,false⟩,.aNear 3⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,1,false⟩,.bMed 4⟩, ⟨⟨1,0,true⟩,.two⟩]⟩), (2,⟨1,[⟨⟨1,5,false⟩,.bMed 5⟩, ⟨⟨5,2,true⟩,.mid⟩, ⟨⟨2,0,false⟩,.aNear 2⟩, ⟨⟨0,1,false⟩,.two⟩]⟩)],[(4,⟨0,[⟨⟨0,3,false⟩,.aMed 3⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,1,false⟩,.bNear 4⟩, ⟨⟨1,0,true⟩,.two⟩]⟩), (5,⟨1,[⟨⟨1,5,false⟩,.bNear 5⟩, ⟨⟨5,2,true⟩,.mid⟩, ⟨⟨2,0,false⟩,.aMed 2⟩, ⟨⟨0,1,false⟩,.two⟩]⟩)],⟨6,[⟨⟨6,2,false⟩,.aToHigh 2⟩, ⟨⟨2,3,false⟩,.mid⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,1,false⟩,.bMed 4⟩, ⟨⟨1,5,false⟩,.bMed 5⟩, ⟨⟨5,6,true⟩,.bToHigh 5⟩]⟩⟩
def changedInterior19 : Program := ⟨[6, 2, 1, 3, 4, 0, 5],[(5,⟨0,[⟨⟨0,5,false⟩,.aNear 5⟩, ⟨⟨5,2,true⟩,.mid⟩, ⟨⟨2,1,false⟩,.bMed 2⟩, ⟨⟨1,0,false⟩,.two⟩]⟩), (4,⟨1,[⟨⟨1,3,false⟩,.bMed 3⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,0,false⟩,.aNear 4⟩, ⟨⟨0,1,true⟩,.two⟩]⟩)],[(2,⟨0,[⟨⟨0,5,false⟩,.aMed 5⟩, ⟨⟨5,2,true⟩,.mid⟩, ⟨⟨2,1,false⟩,.bNear 2⟩, ⟨⟨1,0,false⟩,.two⟩]⟩), (3,⟨1,[⟨⟨1,3,false⟩,.bNear 3⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,0,false⟩,.aMed 4⟩, ⟨⟨0,1,true⟩,.two⟩]⟩)],⟨6,[⟨⟨6,2,false⟩,.bToHigh 2⟩, ⟨⟨2,1,false⟩,.bMed 2⟩, ⟨⟨1,3,false⟩,.bMed 3⟩, ⟨⟨3,4,false⟩,.mid⟩, ⟨⟨4,5,false⟩,.mid⟩, ⟨⟨5,6,true⟩,.aToHigh 5⟩]⟩⟩

def wrongPrograms : List Program := [projectedPlan0,projectedPlan1,projectedPlan2,projectedPlan3,projectedPlan4,projectedPlan5,projectedPlan6,projectedPlan7,projectedPlan8,projectedPlan9,changedInterior10,projectedPlan11,projectedPlan13,projectedPlan14,projectedPlan15,projectedPlan16,projectedPlan18,changedInterior19,projectedPlan20,projectedPlan21,projectedPlan22,projectedPlan23,projectedPlan24,projectedPlan25,projectedPlan26,projectedPlan27,projectedPlan28,projectedPlan29]
theorem wrong_word_inventory : wrongPrograms.map Program.word=sevenWords.filter (fun w=>!admittedSeam w) := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8500000 in
theorem ruling_out_seam_0 : Ready seamRow0 ∧ wrongPrograms.all (programReady seamRow0)=true := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 8500000 in
theorem ruling_out_seam_1 : Ready seamRow1 ∧ wrongPrograms.all (withBroadB seamRow1)=true := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 8500000 in
theorem ruling_out_seam_2 : Ready seamRow2 ∧ wrongPrograms.all (withBroadB seamRow2)=true := by decide +kernel
end A023393LowProjection
#print axioms A023393LowProjection.wrong_word_inventory
#print axioms A023393LowProjection.ruling_out_seam_0
