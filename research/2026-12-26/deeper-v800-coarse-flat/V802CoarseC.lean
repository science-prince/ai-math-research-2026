import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness76 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok76 : witnessOK witness76=true := by decide +kernel
theorem infeasible76 {m θ : Nat→ℝ} (h : Pose witness76.box witness76.chart m θ) : False := literal_witness_infeasible ok76 h

def witness77 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 3, 4],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 6, [⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok77 : witnessOK witness77=true := by decide +kernel
theorem infeasible77 {m θ : Nat→ℝ} (h : Pose witness77.box witness77.chart m θ) : False := literal_witness_infeasible ok77 h

def witness78 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 3, 4, 1],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok78 : witnessOK witness78=true := by decide +kernel
theorem infeasible78 {m θ : Nat→ℝ} (h : Pose witness78.box witness78.chart m θ) : False := literal_witness_infeasible ok78 h

def witness79 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok79 : witnessOK witness79=true := by decide +kernel
theorem infeasible79 {m θ : Nat→ℝ} (h : Pose witness79.box witness79.chart m θ) : False := literal_witness_infeasible ok79 h

def witness80 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,6,true⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok80 : witnessOK witness80=true := by decide +kernel
theorem infeasible80 {m θ : Nat→ℝ} (h : Pose witness80.box witness80.chart m θ) : False := literal_witness_infeasible ok80 h

def witness81 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok81 : witnessOK witness81=true := by decide +kernel
theorem infeasible81 {m θ : Nat→ℝ} (h : Pose witness81.box witness81.chart m θ) : False := literal_witness_infeasible ok81 h

def witness82 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok82 : witnessOK witness82=true := by decide +kernel
theorem infeasible82 {m θ : Nat→ℝ} (h : Pose witness82.box witness82.chart m θ) : False := literal_witness_infeasible ok82 h

def witness83 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 5, 4],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok83 : witnessOK witness83=true := by decide +kernel
theorem infeasible83 {m θ : Nat→ℝ} (h : Pose witness83.box witness83.chart m θ) : False := literal_witness_infeasible ok83 h

def witness84 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 5, 4, 1],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok84 : witnessOK witness84=true := by decide +kernel
theorem infeasible84 {m θ : Nat→ℝ} (h : Pose witness84.box witness84.chart m θ) : False := literal_witness_infeasible ok84 h

def witness85 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok85 : witnessOK witness85=true := by decide +kernel
theorem infeasible85 {m θ : Nat→ℝ} (h : Pose witness85.box witness85.chart m θ) : False := literal_witness_infeasible ok85 h

def witness86 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok86 : witnessOK witness86=true := by decide +kernel
theorem infeasible86 {m θ : Nat→ℝ} (h : Pose witness86.box witness86.chart m θ) : False := literal_witness_infeasible ok86 h

def witness87 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok87 : witnessOK witness87=true := by decide +kernel
theorem infeasible87 {m θ : Nat→ℝ} (h : Pose witness87.box witness87.chart m θ) : False := literal_witness_infeasible ok87 h

def witness88 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 5, 3],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok88 : witnessOK witness88=true := by decide +kernel
theorem infeasible88 {m θ : Nat→ℝ} (h : Pose witness88.box witness88.chart m θ) : False := literal_witness_infeasible ok88 h

def witness89 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 5, 3, 1],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok89 : witnessOK witness89=true := by decide +kernel
theorem infeasible89 {m θ : Nat→ℝ} (h : Pose witness89.box witness89.chart m θ) : False := literal_witness_infeasible ok89 h

def witness90 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok90 : witnessOK witness90=true := by decide +kernel
theorem infeasible90 {m θ : Nat→ℝ} (h : Pose witness90.box witness90.chart m θ) : False := literal_witness_infeasible ok90 h

def witness91 : Witness := ⟨fromArrays #[1200, 1550, 2193, 2635, 2828, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok91 : witnessOK witness91=true := by decide +kernel
theorem infeasible91 {m θ : Nat→ℝ} (h : Pose witness91.box witness91.chart m θ) : False := literal_witness_infeasible ok91 h

def witness92 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok92 : witnessOK witness92=true := by decide +kernel
theorem infeasible92 {m θ : Nat→ℝ} (h : Pose witness92.box witness92.chart m θ) : False := literal_witness_infeasible ok92 h

def witness93 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok93 : witnessOK witness93=true := by decide +kernel
theorem infeasible93 {m θ : Nat→ℝ} (h : Pose witness93.box witness93.chart m θ) : False := literal_witness_infeasible ok93 h

def witness94 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok94 : witnessOK witness94=true := by decide +kernel
theorem infeasible94 {m θ : Nat→ℝ} (h : Pose witness94.box witness94.chart m θ) : False := literal_witness_infeasible ok94 h

def witness95 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok95 : witnessOK witness95=true := by decide +kernel
theorem infeasible95 {m θ : Nat→ℝ} (h : Pose witness95.box witness95.chart m θ) : False := literal_witness_infeasible ok95 h

def witness96 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 5, 4],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok96 : witnessOK witness96=true := by decide +kernel
theorem infeasible96 {m θ : Nat→ℝ} (h : Pose witness96.box witness96.chart m θ) : False := literal_witness_infeasible ok96 h

def witness97 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok97 : witnessOK witness97=true := by decide +kernel
theorem infeasible97 {m θ : Nat→ℝ} (h : Pose witness97.box witness97.chart m θ) : False := literal_witness_infeasible ok97 h

def witness98 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok98 : witnessOK witness98=true := by decide +kernel
theorem infeasible98 {m θ : Nat→ℝ} (h : Pose witness98.box witness98.chart m θ) : False := literal_witness_infeasible ok98 h

def witness99 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok99 : witnessOK witness99=true := by decide +kernel
theorem infeasible99 {m θ : Nat→ℝ} (h : Pose witness99.box witness99.chart m θ) : False := literal_witness_infeasible ok99 h

def witness100 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok100 : witnessOK witness100=true := by decide +kernel
theorem infeasible100 {m θ : Nat→ℝ} (h : Pose witness100.box witness100.chart m θ) : False := literal_witness_infeasible ok100 h

def witness101 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 4, [⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok101 : witnessOK witness101=true := by decide +kernel
theorem infeasible101 {m θ : Nat→ℝ} (h : Pose witness101.box witness101.chart m θ) : False := literal_witness_infeasible ok101 h

def witness102 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 5, 3],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok102 : witnessOK witness102=true := by decide +kernel
theorem infeasible102 {m θ : Nat→ℝ} (h : Pose witness102.box witness102.chart m θ) : False := literal_witness_infeasible ok102 h

def witness103 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok103 : witnessOK witness103=true := by decide +kernel
theorem infeasible103 {m θ : Nat→ℝ} (h : Pose witness103.box witness103.chart m θ) : False := literal_witness_infeasible ok103 h

def witness104 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 3, 4],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok104 : witnessOK witness104=true := by decide +kernel
theorem infeasible104 {m θ : Nat→ℝ} (h : Pose witness104.box witness104.chart m θ) : False := literal_witness_infeasible ok104 h

def witness105 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 3, 4, 1],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 5, [⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok105 : witnessOK witness105=true := by decide +kernel
theorem infeasible105 {m θ : Nat→ℝ} (h : Pose witness105.box witness105.chart m θ) : False := literal_witness_infeasible ok105 h

def witness106 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 3, [⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok106 : witnessOK witness106=true := by decide +kernel
theorem infeasible106 {m θ : Nat→ℝ} (h : Pose witness106.box witness106.chart m θ) : False := literal_witness_infeasible ok106 h

def witness107 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,6,true⟩,⟨1700,1850,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok107 : witnessOK witness107=true := by decide +kernel
theorem infeasible107 {m θ : Nat→ℝ} (h : Pose witness107.box witness107.chart m θ) : False := literal_witness_infeasible ok107 h

def witness108 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok108 : witnessOK witness108=true := by decide +kernel
theorem infeasible108 {m θ : Nat→ℝ} (h : Pose witness108.box witness108.chart m θ) : False := literal_witness_infeasible ok108 h

def witness109 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok109 : witnessOK witness109=true := by decide +kernel
theorem infeasible109 {m θ : Nat→ℝ} (h : Pose witness109.box witness109.chart m θ) : False := literal_witness_infeasible ok109 h

def witness110 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok110 : witnessOK witness110=true := by decide +kernel
theorem infeasible110 {m θ : Nat→ℝ} (h : Pose witness110.box witness110.chart m θ) : False := literal_witness_infeasible ok110 h

def witness111 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 2, [⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok111 : witnessOK witness111=true := by decide +kernel
theorem infeasible111 {m θ : Nat→ℝ} (h : Pose witness111.box witness111.chart m θ) : False := literal_witness_infeasible ok111 h

def witness112 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 5, 4],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok112 : witnessOK witness112=true := by decide +kernel
theorem infeasible112 {m θ : Nat→ℝ} (h : Pose witness112.box witness112.chart m θ) : False := literal_witness_infeasible ok112 h

def witness113 : Witness := ⟨fromArrays #[1200, 1700, 2193, 2635, 2828, 3113, 3740] #[1420, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 5, 4, 1],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,3,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok113 : witnessOK witness113=true := by decide +kernel
theorem infeasible113 {m θ : Nat→ℝ} (h : Pose witness113.box witness113.chart m θ) : False := literal_witness_infeasible ok113 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible76
#print axioms A023393CoarseTable.infeasible113
