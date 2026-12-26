import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness114 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok114 : witnessOK witness114=true := by decide +kernel
theorem infeasible114 {m θ : Nat→ℝ} (h : Pose witness114.box witness114.chart m θ) : False := literal_witness_infeasible ok114 h

def witness115 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok115 : witnessOK witness115=true := by decide +kernel
theorem infeasible115 {m θ : Nat→ℝ} (h : Pose witness115.box witness115.chart m θ) : False := literal_witness_infeasible ok115 h

def witness116 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok116 : witnessOK witness116=true := by decide +kernel
theorem infeasible116 {m θ : Nat→ℝ} (h : Pose witness116.box witness116.chart m θ) : False := literal_witness_infeasible ok116 h

def witness117 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok117 : witnessOK witness117=true := by decide +kernel
theorem infeasible117 {m θ : Nat→ℝ} (h : Pose witness117.box witness117.chart m θ) : False := literal_witness_infeasible ok117 h

def witness118 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 0, [⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok118 : witnessOK witness118=true := by decide +kernel
theorem infeasible118 {m θ : Nat→ℝ} (h : Pose witness118.box witness118.chart m θ) : False := literal_witness_infeasible ok118 h

def witness119 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 0, [⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok119 : witnessOK witness119=true := by decide +kernel
theorem infeasible119 {m θ : Nat→ℝ} (h : Pose witness119.box witness119.chart m θ) : False := literal_witness_infeasible ok119 h

def witness120 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 1, [⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok120 : witnessOK witness120=true := by decide +kernel
theorem infeasible120 {m θ : Nat→ℝ} (h : Pose witness120.box witness120.chart m θ) : False := literal_witness_infeasible ok120 h

def witness121 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok121 : witnessOK witness121=true := by decide +kernel
theorem infeasible121 {m θ : Nat→ℝ} (h : Pose witness121.box witness121.chart m θ) : False := literal_witness_infeasible ok121 h

def witness122 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 5, 3],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok122 : witnessOK witness122=true := by decide +kernel
theorem infeasible122 {m θ : Nat→ℝ} (h : Pose witness122.box witness122.chart m θ) : False := literal_witness_infeasible ok122 h

def witness123 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 5, 3, 1],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok123 : witnessOK witness123=true := by decide +kernel
theorem infeasible123 {m θ : Nat→ℝ} (h : Pose witness123.box witness123.chart m θ) : False := literal_witness_infeasible ok123 h

def witness124 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 0, [⟨⟨0,2,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,3107,99777⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok124 : witnessOK witness124=true := by decide +kernel
theorem infeasible124 {m θ : Nat→ℝ} (h : Pose witness124.box witness124.chart m θ) : False := literal_witness_infeasible ok124 h

def witness125 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 0, [⟨⟨0,2,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,3107,99777⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok125 : witnessOK witness125=true := by decide +kernel
theorem infeasible125 {m θ : Nat→ℝ} (h : Pose witness125.box witness125.chart m θ) : False := literal_witness_infeasible ok125 h

def witness126 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 1, [⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok126 : witnessOK witness126=true := by decide +kernel
theorem infeasible126 {m θ : Nat→ℝ} (h : Pose witness126.box witness126.chart m θ) : False := literal_witness_infeasible ok126 h

def witness127 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 4, [⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,3107,99777⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,3034,134074⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,4,true⟩,⟨1700,1850,3195,184002⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok127 : witnessOK witness127=true := by decide +kernel
theorem infeasible127 {m θ : Nat→ℝ} (h : Pose witness127.box witness127.chart m θ) : False := literal_witness_infeasible ok127 h

def witness128 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 6, [⟨⟨6,1,false⟩,⟨1600,1700,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1600,1700,3034,204935⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok128 : witnessOK witness128=true := by decide +kernel
theorem infeasible128 {m θ : Nat→ℝ} (h : Pose witness128.box witness128.chart m θ) : False := literal_witness_infeasible ok128 h

def witness129 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 6, [⟨⟨6,1,false⟩,⟨1600,1700,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1600,1700,3034,204935⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok129 : witnessOK witness129=true := by decide +kernel
theorem infeasible129 {m θ : Nat→ℝ} (h : Pose witness129.box witness129.chart m θ) : False := literal_witness_infeasible ok129 h

def witness130 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,3,true⟩,⟨1600,1700,3107,190552⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok130 : witnessOK witness130=true := by decide +kernel
theorem infeasible130 {m θ : Nat→ℝ} (h : Pose witness130.box witness130.chart m θ) : False := literal_witness_infeasible ok130 h

def witness131 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,2,true⟩,⟨1600,1700,2613,277126⟩⟩, ⟨⟨2,3,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok131 : witnessOK witness131=true := by decide +kernel
theorem infeasible131 {m θ : Nat→ℝ} (h : Pose witness131.box witness131.chart m θ) : False := literal_witness_infeasible ok131 h

def witness132 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,2,true⟩,⟨1600,1700,2613,277126⟩⟩, ⟨⟨2,3,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok132 : witnessOK witness132=true := by decide +kernel
theorem infeasible132 {m θ : Nat→ℝ} (h : Pose witness132.box witness132.chart m θ) : False := literal_witness_infeasible ok132 h

def witness133 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 4, [⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,2,true⟩,⟨1600,1700,2613,277126⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2613,3195,212043⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok133 : witnessOK witness133=true := by decide +kernel
theorem infeasible133 {m θ : Nat→ℝ} (h : Pose witness133.box witness133.chart m θ) : False := literal_witness_infeasible ok133 h

def witness134 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,3,false⟩,⟨1600,1700,3107,190552⟩⟩, ⟨⟨3,2,false⟩,⟨2193,2613,3107,220912⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2613,246263⟩⟩, ⟨⟨0,1,true⟩,⟨1053,1200,1700,474039⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok134 : witnessOK witness134=true := by decide +kernel
theorem infeasible134 {m θ : Nat→ℝ} (h : Pose witness134.box witness134.chart m θ) : False := literal_witness_infeasible ok134 h

def witness135 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2613,246263⟩⟩, ⟨⟨0,1,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨1,6,true⟩,⟨1600,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok135 : witnessOK witness135=true := by decide +kernel
theorem infeasible135 {m θ : Nat→ℝ} (h : Pose witness135.box witness135.chart m θ) : False := literal_witness_infeasible ok135 h

def witness136 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,true⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2613,246263⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok136 : witnessOK witness136=true := by decide +kernel
theorem infeasible136 {m θ : Nat→ℝ} (h : Pose witness136.box witness136.chart m θ) : False := literal_witness_infeasible ok136 h

def witness137 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,true⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2613,246263⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok137 : witnessOK witness137=true := by decide +kernel
theorem infeasible137 {m θ : Nat→ℝ} (h : Pose witness137.box witness137.chart m θ) : False := literal_witness_infeasible ok137 h

def witness138 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 1, [⟨⟨1,4,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨4,2,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2613,246263⟩⟩, ⟨⟨0,1,true⟩,⟨1053,1200,1700,474039⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok138 : witnessOK witness138=true := by decide +kernel
theorem infeasible138 {m θ : Nat→ℝ} (h : Pose witness138.box witness138.chart m θ) : False := literal_witness_infeasible ok138 h

def witness139 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2613,246263⟩⟩, ⟨⟨0,1,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨1,6,true⟩,⟨1600,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok139 : witnessOK witness139=true := by decide +kernel
theorem infeasible139 {m θ : Nat→ℝ} (h : Pose witness139.box witness139.chart m θ) : False := literal_witness_infeasible ok139 h

def witness140 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,true⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2613,246263⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok140 : witnessOK witness140=true := by decide +kernel
theorem infeasible140 {m θ : Nat→ℝ} (h : Pose witness140.box witness140.chart m θ) : False := literal_witness_infeasible ok140 h

def witness141 : Witness := ⟨fromArrays #[1053, 1600, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,true⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2613,246263⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok141 : witnessOK witness141=true := by decide +kernel
theorem infeasible141 {m θ : Nat→ℝ} (h : Pose witness141.box witness141.chart m θ) : False := literal_witness_infeasible ok141 h

def witness142 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,3,false⟩,⟨2613,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,2,false⟩,⟨2613,3034,3785,165903⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok142 : witnessOK witness142=true := by decide +kernel
theorem infeasible142 {m θ : Nat→ℝ} (h : Pose witness142.box witness142.chart m θ) : False := literal_witness_infeasible ok142 h

def witness143 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 1, [⟨⟨1,4,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨4,2,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨2,0,false⟩,⟨1000,1200,2613,238376⟩⟩, ⟨⟨0,1,true⟩,⟨1000,1200,1850,437669⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok143 : witnessOK witness143=true := by decide +kernel
theorem infeasible143 {m θ : Nat→ℝ} (h : Pose witness143.box witness143.chart m θ) : False := literal_witness_infeasible ok143 h

def witness144 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,2613,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1000,1200,2613,238376⟩⟩, ⟨⟨0,1,false⟩,⟨1000,1200,1850,437669⟩⟩, ⟨⟨1,6,true⟩,⟨1700,1850,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok144 : witnessOK witness144=true := by decide +kernel
theorem infeasible144 {m θ : Nat→ℝ} (h : Pose witness144.box witness144.chart m θ) : False := literal_witness_infeasible ok144 h

def witness145 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 2613, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,0,false⟩,⟨1000,1200,1850,437669⟩⟩, ⟨⟨0,2,false⟩,⟨1000,1200,2613,238376⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok145 : witnessOK witness145=true := by decide +kernel
theorem infeasible145 {m θ : Nat→ℝ} (h : Pose witness145.box witness145.chart m θ) : False := literal_witness_infeasible ok145 h

def witness146 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 2613, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,0,true⟩,⟨1000,1200,1850,437669⟩⟩, ⟨⟨0,2,false⟩,⟨1000,1200,2613,238376⟩⟩, ⟨⟨2,5,false⟩,⟨2193,2613,3195,212043⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok146 : witnessOK witness146=true := by decide +kernel
theorem infeasible146 {m θ : Nat→ℝ} (h : Pose witness146.box witness146.chart m θ) : False := literal_witness_infeasible ok146 h

def witness147 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,0,false⟩,⟨1263,1420,1550,469489⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok147 : witnessOK witness147=true := by decide +kernel
theorem infeasible147 {m θ : Nat→ℝ} (h : Pose witness147.box witness147.chart m θ) : False := literal_witness_infeasible ok147 h

def witness148 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,1,false⟩,⟨1414,1550,3785,0⟩⟩, ⟨⟨1,0,false⟩,⟨1263,1420,1550,469489⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok148 : witnessOK witness148=true := by decide +kernel
theorem infeasible148 {m θ : Nat→ℝ} (h : Pose witness148.box witness148.chart m θ) : False := literal_witness_infeasible ok148 h

def witness149 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨0,3,false⟩,⟨1263,1420,3107,125238⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok149 : witnessOK witness149=true := by decide +kernel
theorem infeasible149 {m θ : Nat→ℝ} (h : Pose witness149.box witness149.chart m θ) : False := literal_witness_infeasible ok149 h

def witness150 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨0,3,false⟩,⟨1263,1420,3107,125238⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok150 : witnessOK witness150=true := by decide +kernel
theorem infeasible150 {m θ : Nat→ℝ} (h : Pose witness150.box witness150.chart m θ) : False := literal_witness_infeasible ok150 h

def witness151 : Witness := ⟨fromArrays #[1263, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1263,1420,3107,125238⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1420,3034,152563⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok151 : witnessOK witness151=true := by decide +kernel
theorem infeasible151 {m θ : Nat→ℝ} (h : Pose witness151.box witness151.chart m θ) : False := literal_witness_infeasible ok151 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible114
#print axioms A023393CoarseTable.infeasible151
