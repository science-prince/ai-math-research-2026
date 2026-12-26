import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness152 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1263,1420,3107,125238⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok152 : witnessOK witness152=true := by decide +kernel
theorem infeasible152 {m θ : Nat→ℝ} (h : Pose witness152.box witness152.chart m θ) : False := literal_witness_infeasible ok152 h

def witness153 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 3, [⟨⟨3,0,false⟩,⟨1263,1341,3107,125238⟩⟩, ⟨⟨0,1,false⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨1,2,true⟩,⟨1483,1550,3034,192398⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok153 : witnessOK witness153=true := by decide +kernel
theorem infeasible153 {m θ : Nat→ℝ} (h : Pose witness153.box witness153.chart m θ) : False := literal_witness_infeasible ok153 h

def witness154 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1483,1550,3034,192398⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,0,false⟩,⟨1263,1341,3107,125238⟩⟩, ⟨⟨0,1,true⟩,⟨1263,1341,1550,484398⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok154 : witnessOK witness154=true := by decide +kernel
theorem infeasible154 {m θ : Nat→ℝ} (h : Pose witness154.box witness154.chart m θ) : False := literal_witness_infeasible ok154 h

def witness155 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,true⟩,⟨1483,1550,3034,192398⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,0,false⟩,⟨1263,1341,3107,125238⟩⟩, ⟨⟨0,1,false⟩,⟨1263,1341,1550,484398⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok155 : witnessOK witness155=true := by decide +kernel
theorem infeasible155 {m θ : Nat→ℝ} (h : Pose witness155.box witness155.chart m θ) : False := literal_witness_infeasible ok155 h

def witness156 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 0, [⟨⟨0,1,false⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨1,2,true⟩,⟨1483,1550,3034,192398⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,0,false⟩,⟨1263,1341,3107,125238⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok156 : witnessOK witness156=true := by decide +kernel
theorem infeasible156 {m θ : Nat→ℝ} (h : Pose witness156.box witness156.chart m θ) : False := literal_witness_infeasible ok156 h

def witness157 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1483,1550,3107,175307⟩⟩, ⟨⟨1,6,true⟩,⟨1483,1550,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok157 : witnessOK witness157=true := by decide +kernel
theorem infeasible157 {m θ : Nat→ℝ} (h : Pose witness157.box witness157.chart m θ) : False := literal_witness_infeasible ok157 h

def witness158 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,3,false⟩,⟨1483,1550,3107,175307⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,0,false⟩,⟨1263,1341,3034,152563⟩⟩, ⟨⟨0,1,true⟩,⟨1263,1341,1550,484398⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok158 : witnessOK witness158=true := by decide +kernel
theorem infeasible158 {m θ : Nat→ℝ} (h : Pose witness158.box witness158.chart m θ) : False := literal_witness_infeasible ok158 h

def witness159 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1263,1341,3034,152563⟩⟩, ⟨⟨0,1,false⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨1,6,true⟩,⟨1483,1550,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok159 : witnessOK witness159=true := by decide +kernel
theorem infeasible159 {m θ : Nat→ℝ} (h : Pose witness159.box witness159.chart m θ) : False := literal_witness_infeasible ok159 h

def witness160 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,true⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,0,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨0,1,false⟩,⟨1341,1420,1550,469489⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok160 : witnessOK witness160=true := by decide +kernel
theorem infeasible160 {m θ : Nat→ℝ} (h : Pose witness160.box witness160.chart m θ) : False := literal_witness_infeasible ok160 h

def witness161 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok161 : witnessOK witness161=true := by decide +kernel
theorem infeasible161 {m θ : Nat→ℝ} (h : Pose witness161.box witness161.chart m θ) : False := literal_witness_infeasible ok161 h

def witness162 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 3, [⟨⟨3,0,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok162 : witnessOK witness162=true := by decide +kernel
theorem infeasible162 {m θ : Nat→ℝ} (h : Pose witness162.box witness162.chart m θ) : False := literal_witness_infeasible ok162 h

def witness163 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 0, [⟨⟨0,1,false⟩,⟨1341,1420,1550,469489⟩⟩, ⟨⟨1,2,true⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,0,false⟩,⟨1341,1420,3107,147712⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok163 : witnessOK witness163=true := by decide +kernel
theorem infeasible163 {m θ : Nat→ℝ} (h : Pose witness163.box witness163.chart m θ) : False := literal_witness_infeasible ok163 h

def witness164 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,3,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok164 : witnessOK witness164=true := by decide +kernel
theorem infeasible164 {m θ : Nat→ℝ} (h : Pose witness164.box witness164.chart m θ) : False := literal_witness_infeasible ok164 h

def witness165 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,3,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok165 : witnessOK witness165=true := by decide +kernel
theorem infeasible165 {m θ : Nat→ℝ} (h : Pose witness165.box witness165.chart m θ) : False := literal_witness_infeasible ok165 h

def witness166 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,6,true⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok166 : witnessOK witness166=true := by decide +kernel
theorem infeasible166 {m θ : Nat→ℝ} (h : Pose witness166.box witness166.chart m θ) : False := literal_witness_infeasible ok166 h

def witness167 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 9, [⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,6,true⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok167 : witnessOK witness167=true := by decide +kernel
theorem infeasible167 {m θ : Nat→ℝ} (h : Pose witness167.box witness167.chart m θ) : False := literal_witness_infeasible ok167 h

def witness168 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1341,1420,3034,170044⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok168 : witnessOK witness168=true := by decide +kernel
theorem infeasible168 {m θ : Nat→ℝ} (h : Pose witness168.box witness168.chart m θ) : False := literal_witness_infeasible ok168 h

def witness169 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1341,1420,3034,170044⟩⟩, ⟨⟨0,4,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok169 : witnessOK witness169=true := by decide +kernel
theorem infeasible169 {m θ : Nat→ℝ} (h : Pose witness169.box witness169.chart m θ) : False := literal_witness_infeasible ok169 h

def witness170 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 6, [⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,2,false⟩,⟨1341,1420,3034,170044⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok170 : witnessOK witness170=true := by decide +kernel
theorem infeasible170 {m θ : Nat→ℝ} (h : Pose witness170.box witness170.chart m θ) : False := literal_witness_infeasible ok170 h

def witness171 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,2,false⟩,⟨1341,1420,3034,170044⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok171 : witnessOK witness171=true := by decide +kernel
theorem infeasible171 {m θ : Nat→ℝ} (h : Pose witness171.box witness171.chart m θ) : False := literal_witness_infeasible ok171 h

def witness172 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,2613,276567⟩⟩, ⟨⟨2,3,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok172 : witnessOK witness172=true := by decide +kernel
theorem infeasible172 {m θ : Nat→ℝ} (h : Pose witness172.box witness172.chart m θ) : False := literal_witness_infeasible ok172 h

def witness173 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,2613,276567⟩⟩, ⟨⟨2,3,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok173 : witnessOK witness173=true := by decide +kernel
theorem infeasible173 {m θ : Nat→ℝ} (h : Pose witness173.box witness173.chart m θ) : False := literal_witness_infeasible ok173 h

def witness174 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,2613,276567⟩⟩, ⟨⟨2,3,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok174 : witnessOK witness174=true := by decide +kernel
theorem infeasible174 {m θ : Nat→ℝ} (h : Pose witness174.box witness174.chart m θ) : False := literal_witness_infeasible ok174 h

def witness175 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,2613,276567⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok175 : witnessOK witness175=true := by decide +kernel
theorem infeasible175 {m θ : Nat→ℝ} (h : Pose witness175.box witness175.chart m θ) : False := literal_witness_infeasible ok175 h

def witness176 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 4, [⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,2613,276567⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2613,3195,212043⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok176 : witnessOK witness176=true := by decide +kernel
theorem infeasible176 {m θ : Nat→ℝ} (h : Pose witness176.box witness176.chart m θ) : False := literal_witness_infeasible ok176 h

def witness177 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2613,261745⟩⟩, ⟨⟨0,4,false⟩,⟨1200,1420,3195,22980⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok177 : witnessOK witness177=true := by decide +kernel
theorem infeasible177 {m θ : Nat→ℝ} (h : Pose witness177.box witness177.chart m θ) : False := literal_witness_infeasible ok177 h

def witness178 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2613,261745⟩⟩, ⟨⟨0,1,false⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨1,6,true⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok178 : witnessOK witness178=true := by decide +kernel
theorem infeasible178 {m θ : Nat→ℝ} (h : Pose witness178.box witness178.chart m θ) : False := literal_witness_infeasible ok178 h

def witness179 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2613,261745⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok179 : witnessOK witness179=true := by decide +kernel
theorem infeasible179 {m θ : Nat→ℝ} (h : Pose witness179.box witness179.chart m θ) : False := literal_witness_infeasible ok179 h

def witness180 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,false⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2613,261745⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok180 : witnessOK witness180=true := by decide +kernel
theorem infeasible180 {m θ : Nat→ℝ} (h : Pose witness180.box witness180.chart m θ) : False := literal_witness_infeasible ok180 h

def witness181 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2613,261745⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok181 : witnessOK witness181=true := by decide +kernel
theorem infeasible181 {m θ : Nat→ℝ} (h : Pose witness181.box witness181.chart m θ) : False := literal_witness_infeasible ok181 h

def witness182 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2613,261745⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok182 : witnessOK witness182=true := by decide +kernel
theorem infeasible182 {m θ : Nat→ℝ} (h : Pose witness182.box witness182.chart m θ) : False := literal_witness_infeasible ok182 h

def witness183 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2613,261745⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok183 : witnessOK witness183=true := by decide +kernel
theorem infeasible183 {m θ : Nat→ℝ} (h : Pose witness183.box witness183.chart m θ) : False := literal_witness_infeasible ok183 h

def witness184 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2613,261745⟩⟩, ⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok184 : witnessOK witness184=true := by decide +kernel
theorem infeasible184 {m θ : Nat→ℝ} (h : Pose witness184.box witness184.chart m θ) : False := literal_witness_infeasible ok184 h

def witness185 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2613,261745⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok185 : witnessOK witness185=true := by decide +kernel
theorem infeasible185 {m θ : Nat→ℝ} (h : Pose witness185.box witness185.chart m θ) : False := literal_witness_infeasible ok185 h

def witness186 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,3,false⟩,⟨2613,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,2,false⟩,⟨2613,3034,3785,165903⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok186 : witnessOK witness186=true := by decide +kernel
theorem infeasible186 {m θ : Nat→ℝ} (h : Pose witness186.box witness186.chart m θ) : False := literal_witness_infeasible ok186 h

def witness187 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 0, [⟨⟨0,1,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨1,2,true⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨2,3,false⟩,⟨2613,2871,2871,226488⟩⟩, ⟨⟨3,0,false⟩,⟨1053,1200,2871,154107⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok187 : witnessOK witness187=true := by decide +kernel
theorem infeasible187 {m θ : Nat→ℝ} (h : Pose witness187.box witness187.chart m θ) : False := literal_witness_infeasible ok187 h

def witness188 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,2,true⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨2,4,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨4,3,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok188 : witnessOK witness188=true := by decide +kernel
theorem infeasible188 {m θ : Nat→ℝ} (h : Pose witness188.box witness188.chart m θ) : False := literal_witness_infeasible ok188 h

def witness189 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 0, [⟨⟨0,1,true⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨1,3,false⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨3,2,false⟩,⟨2613,2871,2871,226488⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2871,154107⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok189 : witnessOK witness189=true := by decide +kernel
theorem infeasible189 {m θ : Nat→ℝ} (h : Pose witness189.box witness189.chart m θ) : False := literal_witness_infeasible ok189 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible152
#print axioms A023393CoarseTable.infeasible189
