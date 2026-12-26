import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness38 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok38 : witnessOK witness38=true := by decide +kernel
theorem infeasible38 {m θ : Nat→ℝ} (h : Pose witness38.box witness38.chart m θ) : False := literal_witness_infeasible ok38 h

def witness39 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok39 : witnessOK witness39=true := by decide +kernel
theorem infeasible39 {m θ : Nat→ℝ} (h : Pose witness39.box witness39.chart m θ) : False := literal_witness_infeasible ok39 h

def witness40 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok40 : witnessOK witness40=true := by decide +kernel
theorem infeasible40 {m θ : Nat→ℝ} (h : Pose witness40.box witness40.chart m θ) : False := literal_witness_infeasible ok40 h

def witness41 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 2, [⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok41 : witnessOK witness41=true := by decide +kernel
theorem infeasible41 {m θ : Nat→ℝ} (h : Pose witness41.box witness41.chart m θ) : False := literal_witness_infeasible ok41 h

def witness42 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 5, 4],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok42 : witnessOK witness42=true := by decide +kernel
theorem infeasible42 {m θ : Nat→ℝ} (h : Pose witness42.box witness42.chart m θ) : False := literal_witness_infeasible ok42 h

def witness43 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 5, 4, 1],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok43 : witnessOK witness43=true := by decide +kernel
theorem infeasible43 {m θ : Nat→ℝ} (h : Pose witness43.box witness43.chart m θ) : False := literal_witness_infeasible ok43 h

def witness44 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok44 : witnessOK witness44=true := by decide +kernel
theorem infeasible44 {m θ : Nat→ℝ} (h : Pose witness44.box witness44.chart m θ) : False := literal_witness_infeasible ok44 h

def witness45 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok45 : witnessOK witness45=true := by decide +kernel
theorem infeasible45 {m θ : Nat→ℝ} (h : Pose witness45.box witness45.chart m θ) : False := literal_witness_infeasible ok45 h

def witness46 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok46 : witnessOK witness46=true := by decide +kernel
theorem infeasible46 {m θ : Nat→ℝ} (h : Pose witness46.box witness46.chart m θ) : False := literal_witness_infeasible ok46 h

def witness47 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok47 : witnessOK witness47=true := by decide +kernel
theorem infeasible47 {m θ : Nat→ℝ} (h : Pose witness47.box witness47.chart m θ) : False := literal_witness_infeasible ok47 h

def witness48 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok48 : witnessOK witness48=true := by decide +kernel
theorem infeasible48 {m θ : Nat→ℝ} (h : Pose witness48.box witness48.chart m θ) : False := literal_witness_infeasible ok48 h

def witness49 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 2, [⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok49 : witnessOK witness49=true := by decide +kernel
theorem infeasible49 {m θ : Nat→ℝ} (h : Pose witness49.box witness49.chart m θ) : False := literal_witness_infeasible ok49 h

def witness50 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 5, 3],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok50 : witnessOK witness50=true := by decide +kernel
theorem infeasible50 {m θ : Nat→ℝ} (h : Pose witness50.box witness50.chart m θ) : False := literal_witness_infeasible ok50 h

def witness51 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 5, 3, 1],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok51 : witnessOK witness51=true := by decide +kernel
theorem infeasible51 {m θ : Nat→ℝ} (h : Pose witness51.box witness51.chart m θ) : False := literal_witness_infeasible ok51 h

def witness52 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok52 : witnessOK witness52=true := by decide +kernel
theorem infeasible52 {m θ : Nat→ℝ} (h : Pose witness52.box witness52.chart m θ) : False := literal_witness_infeasible ok52 h

def witness53 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 3, [⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok53 : witnessOK witness53=true := by decide +kernel
theorem infeasible53 {m θ : Nat→ℝ} (h : Pose witness53.box witness53.chart m θ) : False := literal_witness_infeasible ok53 h

def witness54 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok54 : witnessOK witness54=true := by decide +kernel
theorem infeasible54 {m θ : Nat→ℝ} (h : Pose witness54.box witness54.chart m θ) : False := literal_witness_infeasible ok54 h

def witness55 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 5, 4],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok55 : witnessOK witness55=true := by decide +kernel
theorem infeasible55 {m θ : Nat→ℝ} (h : Pose witness55.box witness55.chart m θ) : False := literal_witness_infeasible ok55 h

def witness56 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok56 : witnessOK witness56=true := by decide +kernel
theorem infeasible56 {m θ : Nat→ℝ} (h : Pose witness56.box witness56.chart m θ) : False := literal_witness_infeasible ok56 h

def witness57 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 5, 3],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1414,1550,3034,182744⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok57 : witnessOK witness57=true := by decide +kernel
theorem infeasible57 {m θ : Nat→ℝ} (h : Pose witness57.box witness57.chart m θ) : False := literal_witness_infeasible ok57 h

def witness58 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 3, 4],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 6, [⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok58 : witnessOK witness58=true := by decide +kernel
theorem infeasible58 {m θ : Nat→ℝ} (h : Pose witness58.box witness58.chart m θ) : False := literal_witness_infeasible ok58 h

def witness59 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 3, 4, 1],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok59 : witnessOK witness59=true := by decide +kernel
theorem infeasible59 {m θ : Nat→ℝ} (h : Pose witness59.box witness59.chart m θ) : False := literal_witness_infeasible ok59 h

def witness60 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok60 : witnessOK witness60=true := by decide +kernel
theorem infeasible60 {m θ : Nat→ℝ} (h : Pose witness60.box witness60.chart m θ) : False := literal_witness_infeasible ok60 h

def witness61 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok61 : witnessOK witness61=true := by decide +kernel
theorem infeasible61 {m θ : Nat→ℝ} (h : Pose witness61.box witness61.chart m θ) : False := literal_witness_infeasible ok61 h

def witness62 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 5, 4],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok62 : witnessOK witness62=true := by decide +kernel
theorem infeasible62 {m θ : Nat→ℝ} (h : Pose witness62.box witness62.chart m θ) : False := literal_witness_infeasible ok62 h

def witness63 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 5, 4, 1],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok63 : witnessOK witness63=true := by decide +kernel
theorem infeasible63 {m θ : Nat→ℝ} (h : Pose witness63.box witness63.chart m θ) : False := literal_witness_infeasible ok63 h

def witness64 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok64 : witnessOK witness64=true := by decide +kernel
theorem infeasible64 {m θ : Nat→ℝ} (h : Pose witness64.box witness64.chart m θ) : False := literal_witness_infeasible ok64 h

def witness65 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok65 : witnessOK witness65=true := by decide +kernel
theorem infeasible65 {m θ : Nat→ℝ} (h : Pose witness65.box witness65.chart m θ) : False := literal_witness_infeasible ok65 h

def witness66 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 5, 3],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok66 : witnessOK witness66=true := by decide +kernel
theorem infeasible66 {m θ : Nat→ℝ} (h : Pose witness66.box witness66.chart m θ) : False := literal_witness_infeasible ok66 h

def witness67 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 5, 3, 1],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok67 : witnessOK witness67=true := by decide +kernel
theorem infeasible67 {m θ : Nat→ℝ} (h : Pose witness67.box witness67.chart m θ) : False := literal_witness_infeasible ok67 h

def witness68 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok68 : witnessOK witness68=true := by decide +kernel
theorem infeasible68 {m θ : Nat→ℝ} (h : Pose witness68.box witness68.chart m θ) : False := literal_witness_infeasible ok68 h

def witness69 : Witness := ⟨fromArrays #[1200, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok69 : witnessOK witness69=true := by decide +kernel
theorem infeasible69 {m θ : Nat→ℝ} (h : Pose witness69.box witness69.chart m θ) : False := literal_witness_infeasible ok69 h

def witness70 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok70 : witnessOK witness70=true := by decide +kernel
theorem infeasible70 {m θ : Nat→ℝ} (h : Pose witness70.box witness70.chart m θ) : False := literal_witness_infeasible ok70 h

def witness71 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok71 : witnessOK witness71=true := by decide +kernel
theorem infeasible71 {m θ : Nat→ℝ} (h : Pose witness71.box witness71.chart m θ) : False := literal_witness_infeasible ok71 h

def witness72 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 5, 4],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok72 : witnessOK witness72=true := by decide +kernel
theorem infeasible72 {m θ : Nat→ℝ} (h : Pose witness72.box witness72.chart m θ) : False := literal_witness_infeasible ok72 h

def witness73 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok73 : witnessOK witness73=true := by decide +kernel
theorem infeasible73 {m θ : Nat→ℝ} (h : Pose witness73.box witness73.chart m θ) : False := literal_witness_infeasible ok73 h

def witness74 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok74 : witnessOK witness74=true := by decide +kernel
theorem infeasible74 {m θ : Nat→ℝ} (h : Pose witness74.box witness74.chart m θ) : False := literal_witness_infeasible ok74 h

def witness75 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 5, 3],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1550,1700,3107,184656⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok75 : witnessOK witness75=true := by decide +kernel
theorem infeasible75 {m θ : Nat→ℝ} (h : Pose witness75.box witness75.chart m θ) : False := literal_witness_infeasible ok75 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible38
#print axioms A023393CoarseTable.infeasible75
