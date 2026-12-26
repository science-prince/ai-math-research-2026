import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness0 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok0 : witnessOK witness0=true := by decide +kernel
theorem infeasible0 {m θ : Nat→ℝ} (h : Pose witness0.box witness0.chart m θ) : False := literal_witness_infeasible ok0 h

def witness1 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok1 : witnessOK witness1=true := by decide +kernel
theorem infeasible1 {m θ : Nat→ℝ} (h : Pose witness1.box witness1.chart m θ) : False := literal_witness_infeasible ok1 h

def witness2 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 5, 4],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok2 : witnessOK witness2=true := by decide +kernel
theorem infeasible2 {m θ : Nat→ℝ} (h : Pose witness2.box witness2.chart m θ) : False := literal_witness_infeasible ok2 h

def witness3 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok3 : witnessOK witness3=true := by decide +kernel
theorem infeasible3 {m θ : Nat→ℝ} (h : Pose witness3.box witness3.chart m θ) : False := literal_witness_infeasible ok3 h

def witness4 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok4 : witnessOK witness4=true := by decide +kernel
theorem infeasible4 {m θ : Nat→ℝ} (h : Pose witness4.box witness4.chart m θ) : False := literal_witness_infeasible ok4 h

def witness5 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 5, 3],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1550,1700,3107,184656⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok5 : witnessOK witness5=true := by decide +kernel
theorem infeasible5 {m θ : Nat→ℝ} (h : Pose witness5.box witness5.chart m θ) : False := literal_witness_infeasible ok5 h

def witness6 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,2,true⟩,⟨1550,1700,3034,200084⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok6 : witnessOK witness6=true := by decide +kernel
theorem infeasible6 {m θ : Nat→ℝ} (h : Pose witness6.box witness6.chart m θ) : False := literal_witness_infeasible ok6 h

def witness7 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 3, 4],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 6, [⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok7 : witnessOK witness7=true := by decide +kernel
theorem infeasible7 {m θ : Nat→ℝ} (h : Pose witness7.box witness7.chart m θ) : False := literal_witness_infeasible ok7 h

def witness8 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 3, 4, 1],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok8 : witnessOK witness8=true := by decide +kernel
theorem infeasible8 {m θ : Nat→ℝ} (h : Pose witness8.box witness8.chart m θ) : False := literal_witness_infeasible ok8 h

def witness9 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,2,false⟩,⟨1550,1700,3034,200084⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok9 : witnessOK witness9=true := by decide +kernel
theorem infeasible9 {m θ : Nat→ℝ} (h : Pose witness9.box witness9.chart m θ) : False := literal_witness_infeasible ok9 h

def witness10 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨1,6,true⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok10 : witnessOK witness10=true := by decide +kernel
theorem infeasible10 {m θ : Nat→ℝ} (h : Pose witness10.box witness10.chart m θ) : False := literal_witness_infeasible ok10 h

def witness11 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok11 : witnessOK witness11=true := by decide +kernel
theorem infeasible11 {m θ : Nat→ℝ} (h : Pose witness11.box witness11.chart m θ) : False := literal_witness_infeasible ok11 h

def witness12 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 2, 9, 10, 4, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok12 : witnessOK witness12=true := by decide +kernel
theorem infeasible12 {m θ : Nat→ℝ} (h : Pose witness12.box witness12.chart m θ) : False := literal_witness_infeasible ok12 h

def witness13 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 5, 4],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok13 : witnessOK witness13=true := by decide +kernel
theorem infeasible13 {m θ : Nat→ℝ} (h : Pose witness13.box witness13.chart m θ) : False := literal_witness_infeasible ok13 h

def witness14 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 5, 4, 1],[6, 7, 3, 8, 2, 9, 10, 5, 11, 12, 4, 13]⟩, 3, [⟨⟨3,2,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2635,3107,3785,166829⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok14 : witnessOK witness14=true := by decide +kernel
theorem infeasible14 {m θ : Nat→ℝ} (h : Pose witness14.box witness14.chart m θ) : False := literal_witness_infeasible ok14 h

def witness15 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 12, [⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,1,false⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨1,3,false⟩,⟨1550,1700,3107,184656⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok15 : witnessOK witness15=true := by decide +kernel
theorem infeasible15 {m θ : Nat→ℝ} (h : Pose witness15.box witness15.chart m θ) : False := literal_witness_infeasible ok15 h

def witness16 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok16 : witnessOK witness16=true := by decide +kernel
theorem infeasible16 {m θ : Nat→ℝ} (h : Pose witness16.box witness16.chart m θ) : False := literal_witness_infeasible ok16 h

def witness17 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 2, 9, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,9,false⟩,⟨2193,3034,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok17 : witnessOK witness17=true := by decide +kernel
theorem infeasible17 {m θ : Nat→ℝ} (h : Pose witness17.box witness17.chart m θ) : False := literal_witness_infeasible ok17 h

def witness18 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 5, 3],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok18 : witnessOK witness18=true := by decide +kernel
theorem infeasible18 {m θ : Nat→ℝ} (h : Pose witness18.box witness18.chart m θ) : False := literal_witness_infeasible ok18 h

def witness19 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 5, 3, 1],[6, 7, 4, 8, 2, 9, 10, 5, 11, 12, 3, 13]⟩, 4, [⟨⟨4,2,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok19 : witnessOK witness19=true := by decide +kernel
theorem infeasible19 {m θ : Nat→ℝ} (h : Pose witness19.box witness19.chart m θ) : False := literal_witness_infeasible ok19 h

def witness20 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok20 : witnessOK witness20=true := by decide +kernel
theorem infeasible20 {m θ : Nat→ℝ} (h : Pose witness20.box witness20.chart m θ) : False := literal_witness_infeasible ok20 h

def witness21 : Witness := ⟨fromArrays #[1000, 1550, 2193, 2635, 2828, 3113, 3740] #[1200, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 3, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,4,false⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok21 : witnessOK witness21=true := by decide +kernel
theorem infeasible21 {m θ : Nat→ℝ} (h : Pose witness21.box witness21.chart m θ) : False := literal_witness_infeasible ok21 h

def witness22 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok22 : witnessOK witness22=true := by decide +kernel
theorem infeasible22 {m θ : Nat→ℝ} (h : Pose witness22.box witness22.chart m θ) : False := literal_witness_infeasible ok22 h

def witness23 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 3, 9, 10, 4, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,9,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok23 : witnessOK witness23=true := by decide +kernel
theorem infeasible23 {m θ : Nat→ℝ} (h : Pose witness23.box witness23.chart m θ) : False := literal_witness_infeasible ok23 h

def witness24 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok24 : witnessOK witness24=true := by decide +kernel
theorem infeasible24 {m θ : Nat→ℝ} (h : Pose witness24.box witness24.chart m θ) : False := literal_witness_infeasible ok24 h

def witness25 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 4, [⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok25 : witnessOK witness25=true := by decide +kernel
theorem infeasible25 {m θ : Nat→ℝ} (h : Pose witness25.box witness25.chart m θ) : False := literal_witness_infeasible ok25 h

def witness26 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 5, 4],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 2, [⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok26 : witnessOK witness26=true := by decide +kernel
theorem infeasible26 {m θ : Nat→ℝ} (h : Pose witness26.box witness26.chart m θ) : False := literal_witness_infeasible ok26 h

def witness27 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 5, 4, 1],[6, 7, 2, 8, 3, 9, 10, 5, 11, 12, 4, 13]⟩, 4, [⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,3,false⟩,⟨2193,3034,3107,211055⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok27 : witnessOK witness27=true := by decide +kernel
theorem infeasible27 {m θ : Nat→ℝ} (h : Pose witness27.box witness27.chart m θ) : False := literal_witness_infeasible ok27 h

def witness28 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok28 : witnessOK witness28=true := by decide +kernel
theorem infeasible28 {m θ : Nat→ℝ} (h : Pose witness28.box witness28.chart m θ) : False := literal_witness_infeasible ok28 h

def witness29 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 11, [⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok29 : witnessOK witness29=true := by decide +kernel
theorem infeasible29 {m θ : Nat→ℝ} (h : Pose witness29.box witness29.chart m θ) : False := literal_witness_infeasible ok29 h

def witness30 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok30 : witnessOK witness30=true := by decide +kernel
theorem infeasible30 {m θ : Nat→ℝ} (h : Pose witness30.box witness30.chart m θ) : False := literal_witness_infeasible ok30 h

def witness31 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 4, [⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok31 : witnessOK witness31=true := by decide +kernel
theorem infeasible31 {m θ : Nat→ℝ} (h : Pose witness31.box witness31.chart m θ) : False := literal_witness_infeasible ok31 h

def witness32 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 5, 3],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok32 : witnessOK witness32=true := by decide +kernel
theorem infeasible32 {m θ : Nat→ℝ} (h : Pose witness32.box witness32.chart m θ) : False := literal_witness_infeasible ok32 h

def witness33 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 3, [⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,4,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok33 : witnessOK witness33=true := by decide +kernel
theorem infeasible33 {m θ : Nat→ℝ} (h : Pose witness33.box witness33.chart m θ) : False := literal_witness_infeasible ok33 h

def witness34 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 3, 4],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,3,false⟩,⟨2635,3107,5013,0⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,6,true⟩,⟨2828,3195,3785,172982⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok34 : witnessOK witness34=true := by decide +kernel
theorem infeasible34 {m θ : Nat→ℝ} (h : Pose witness34.box witness34.chart m θ) : False := literal_witness_infeasible ok34 h

def witness35 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 3, 4, 1],[6, 7, 2, 8, 9, 5, 10, 11, 3, 12, 4, 13]⟩, 5, [⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,4,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨4,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,2,true⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok35 : witnessOK witness35=true := by decide +kernel
theorem infeasible35 {m θ : Nat→ℝ} (h : Pose witness35.box witness35.chart m θ) : False := literal_witness_infeasible ok35 h

def witness36 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 3, [⟨⟨3,1,true⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,2,false⟩,⟨1700,1850,3034,212791⟩⟩, ⟨⟨2,5,false⟩,⟨2193,3034,3195,207462⟩⟩, ⟨⟨5,4,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok36 : witnessOK witness36=true := by decide +kernel
theorem infeasible36 {m θ : Nat→ℝ} (h : Pose witness36.box witness36.chart m θ) : False := literal_witness_infeasible ok36 h

def witness37 : Witness := ⟨fromArrays #[1000, 1700, 2193, 2635, 2828, 3113, 3740] #[1200, 1850, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 5, 0, 4, 3, 1],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 10, [⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1700,1850,3107,200145⟩⟩, ⟨⟨1,6,true⟩,⟨1700,1850,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok37 : witnessOK witness37=true := by decide +kernel
theorem infeasible37 {m θ : Nat→ℝ} (h : Pose witness37.box witness37.chart m θ) : False := literal_witness_infeasible ok37 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible0
#print axioms A023393CoarseTable.infeasible37
