import V801CoarseCycles
namespace A023393CoarseTable
open A023393CoarseCycles A023393LiteralCover

def witness190 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 0, [⟨⟨0,1,false⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨1,3,true⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨3,2,false⟩,⟨2613,2871,2871,226488⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2871,154107⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok190 : witnessOK witness190=true := by decide +kernel
theorem infeasible190 {m θ : Nat→ℝ} (h : Pose witness190.box witness190.chart m θ) : False := literal_witness_infeasible ok190 h

def witness191 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,true⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,3,false⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨3,4,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨4,2,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok191 : witnessOK witness191=true := by decide +kernel
theorem infeasible191 {m θ : Nat→ℝ} (h : Pose witness191.box witness191.chart m θ) : False := literal_witness_infeasible ok191 h

def witness192 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,3,true⟩,⟨1600,1700,2871,234612⟩⟩, ⟨⟨3,4,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨4,2,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok192 : witnessOK witness192=true := by decide +kernel
theorem infeasible192 {m θ : Nat→ℝ} (h : Pose witness192.box witness192.chart m θ) : False := literal_witness_infeasible ok192 h

def witness193 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2613,2871,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1053,1200,2871,154107⟩⟩, ⟨⟨0,3,false⟩,⟨1053,1200,2871,154107⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok193 : witnessOK witness193=true := by decide +kernel
theorem infeasible193 {m θ : Nat→ℝ} (h : Pose witness193.box witness193.chart m θ) : False := literal_witness_infeasible ok193 h

def witness194 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,true⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,3,false⟩,⟨1053,1200,2871,154107⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok194 : witnessOK witness194=true := by decide +kernel
theorem infeasible194 {m θ : Nat→ℝ} (h : Pose witness194.box witness194.chart m θ) : False := literal_witness_infeasible ok194 h

def witness195 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,2871,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1053,1200,2871,154107⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2871,154107⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok195 : witnessOK witness195=true := by decide +kernel
theorem infeasible195 {m θ : Nat→ℝ} (h : Pose witness195.box witness195.chart m θ) : False := literal_witness_infeasible ok195 h

def witness196 : Witness := ⟨fromArrays #[1053, 1600, 2613, 2635, 2828, 3113, 3740] #[1200, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1600,1700,3195,171959⟩⟩, ⟨⟨1,0,true⟩,⟨1053,1200,1700,474039⟩⟩, ⟨⟨0,2,false⟩,⟨1053,1200,2871,154107⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok196 : witnessOK witness196=true := by decide +kernel
theorem infeasible196 {m θ : Nat→ℝ} (h : Pose witness196.box witness196.chart m θ) : False := literal_witness_infeasible ok196 h

def witness197 : Witness := ⟨fromArrays #[1000, 1700, 2613, 2635, 2828, 3113, 3740] #[1200, 1850, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2613,2871,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨0,3,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok197 : witnessOK witness197=true := by decide +kernel
theorem infeasible197 {m θ : Nat→ℝ} (h : Pose witness197.box witness197.chart m θ) : False := literal_witness_infeasible ok197 h

def witness198 : Witness := ⟨fromArrays #[1000, 1700, 2613, 2635, 2828, 3113, 3740] #[1200, 1850, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 9, [⟨⟨9,2,false⟩,⟨2613,2871,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨0,3,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,6,true⟩,⟨1700,1850,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok198 : witnessOK witness198=true := by decide +kernel
theorem infeasible198 {m θ : Nat→ℝ} (h : Pose witness198.box witness198.chart m θ) : False := literal_witness_infeasible ok198 h

def witness199 : Witness := ⟨fromArrays #[1000, 1700, 2613, 2635, 2828, 3113, 3740] #[1200, 1850, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,2871,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨0,2,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok199 : witnessOK witness199=true := by decide +kernel
theorem infeasible199 {m θ : Nat→ℝ} (h : Pose witness199.box witness199.chart m θ) : False := literal_witness_infeasible ok199 h

def witness200 : Witness := ⟨fromArrays #[1000, 1700, 2613, 2635, 2828, 3113, 3740] #[1200, 1850, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,3,false⟩,⟨2635,2871,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨0,2,false⟩,⟨1000,1200,2871,133733⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1700,1850,3195,184002⟩⟩, ⟨⟨1,6,true⟩,⟨1700,1850,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok200 : witnessOK witness200=true := by decide +kernel
theorem infeasible200 {m θ : Nat→ℝ} (h : Pose witness200.box witness200.chart m θ) : False := literal_witness_infeasible ok200 h

def witness201 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1483,1550,3195,152656⟩⟩, ⟨⟨1,0,true⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨0,3,false⟩,⟨1263,1341,2871,202177⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok201 : witnessOK witness201=true := by decide +kernel
theorem infeasible201 {m θ : Nat→ℝ} (h : Pose witness201.box witness201.chart m θ) : False := literal_witness_infeasible ok201 h

def witness202 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,0,false⟩,⟨1263,1341,3195,82163⟩⟩, ⟨⟨0,3,false⟩,⟨1263,1341,2871,202177⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok202 : witnessOK witness202=true := by decide +kernel
theorem infeasible202 {m θ : Nat→ℝ} (h : Pose witness202.box witness202.chart m θ) : False := literal_witness_infeasible ok202 h

def witness203 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 5, [⟨⟨5,1,false⟩,⟨1483,1550,3195,152656⟩⟩, ⟨⟨1,0,true⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨0,3,false⟩,⟨1263,1341,2871,202177⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok203 : witnessOK witness203=true := by decide +kernel
theorem infeasible203 {m θ : Nat→ℝ} (h : Pose witness203.box witness203.chart m θ) : False := literal_witness_infeasible ok203 h

def witness204 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 1, [⟨⟨1,2,true⟩,⟨1483,1550,2871,226904⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2871,3195,211277⟩⟩, ⟨⟨4,5,false⟩,⟨2828,3195,3195,202660⟩⟩, ⟨⟨5,3,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨3,1,false⟩,⟨1483,1550,2871,226904⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok204 : witnessOK witness204=true := by decide +kernel
theorem infeasible204 {m θ : Nat→ℝ} (h : Pose witness204.box witness204.chart m θ) : False := literal_witness_infeasible ok204 h

def witness205 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨3,6,true⟩,⟨2635,2871,3785,166829⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok205 : witnessOK witness205=true := by decide +kernel
theorem infeasible205 {m θ : Nat→ℝ} (h : Pose witness205.box witness205.chart m θ) : False := literal_witness_infeasible ok205 h

def witness206 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1483,1550,3195,152656⟩⟩, ⟨⟨1,0,true⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1341,2871,202177⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok206 : witnessOK witness206=true := by decide +kernel
theorem infeasible206 {m θ : Nat→ℝ} (h : Pose witness206.box witness206.chart m θ) : False := literal_witness_infeasible ok206 h

def witness207 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2635, 2828, 3113, 3740] #[1341, 1550, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2193,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1483,1550,3195,152656⟩⟩, ⟨⟨1,0,true⟩,⟨1263,1341,1550,484398⟩⟩, ⟨⟨0,2,false⟩,⟨1263,1341,2871,202177⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok207 : witnessOK witness207=true := by decide +kernel
theorem infeasible207 {m θ : Nat→ℝ} (h : Pose witness207.box witness207.chart m θ) : False := literal_witness_infeasible ok207 h

def witness208 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2871, 2871, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 1, 2, 5, 0, 4, 3],[6, 7, 2, 8, 9, 5, 10, 11, 4, 12, 3, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,4,false⟩,⟨2871,3195,5013,0⟩⟩, ⟨⟨4,3,false⟩,⟨2871,3107,3195,205406⟩⟩, ⟨⟨3,6,true⟩,⟨2871,3107,3785,173930⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok208 : witnessOK witness208=true := by decide +kernel
theorem infeasible208 {m θ : Nat→ℝ} (h : Pose witness208.box witness208.chart m θ) : False := literal_witness_infeasible ok208 h

def witness209 : Witness := ⟨fromArrays #[1263, 1483, 2193, 2871, 2871, 3113, 3740] #[1341, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2871,3107,3785,173930⟩⟩, ⟨⟨3,4,false⟩,⟨2871,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2871,3195,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok209 : witnessOK witness209=true := by decide +kernel
theorem infeasible209 {m θ : Nat→ℝ} (h : Pose witness209.box witness209.chart m θ) : False := literal_witness_infeasible ok209 h

def witness210 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,true⟩,⟨1414,1550,2613,273405⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,3,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,1,false⟩,⟨1414,1550,3195,137337⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok210 : witnessOK witness210=true := by decide +kernel
theorem infeasible210 {m θ : Nat→ℝ} (h : Pose witness210.box witness210.chart m θ) : False := literal_witness_infeasible ok210 h

def witness211 : Witness := ⟨fromArrays #[1341, 1414, 2193, 2635, 2828, 3113, 3740] #[1420, 1550, 2613, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 0, [⟨⟨0,5,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨5,3,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨3,1,false⟩,⟨1414,1550,3107,163492⟩⟩, ⟨⟨1,2,true⟩,⟨1414,1550,2613,273405⟩⟩, ⟨⟨2,4,false⟩,⟨2193,2613,3195,212043⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok211 : witnessOK witness211=true := by decide +kernel
theorem infeasible211 {m θ : Nat→ℝ} (h : Pose witness211.box witness211.chart m θ) : False := literal_witness_infeasible ok211 h

def witness212 : Witness := ⟨fromArrays #[1341, 1414, 2613, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 4, 9, 10, 3, 11, 12, 5, 13]⟩, 6, [⟨⟨6,2,false⟩,⟨2613,3034,3785,165903⟩⟩, ⟨⟨2,4,false⟩,⟨2613,3034,3195,207462⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨0,3,false⟩,⟨1341,1420,3107,147712⟩⟩, ⟨⟨3,5,false⟩,⟨2635,3107,3195,205406⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok212 : witnessOK witness212=true := by decide +kernel
theorem infeasible212 {m θ : Nat→ℝ} (h : Pose witness212.box witness212.chart m θ) : False := literal_witness_infeasible ok212 h

def witness213 : Witness := ⟨fromArrays #[1341, 1414, 2613, 2635, 2828, 3113, 3740] #[1420, 1550, 3034, 3107, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 5, 3, 1],[6, 7, 2, 8, 4, 9, 10, 5, 11, 12, 3, 13]⟩, 0, [⟨⟨0,5,false⟩,⟨1341,1420,3195,115994⟩⟩, ⟨⟨5,11,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,2,false⟩,⟨2613,3034,3785,165903⟩⟩, ⟨⟨2,4,false⟩,⟨2613,3034,3195,207462⟩⟩, ⟨⟨4,0,false⟩,⟨1341,1420,3195,115994⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok213 : witnessOK witness213=true := by decide +kernel
theorem infeasible213 {m θ : Nat→ℝ} (h : Pose witness213.box witness213.chart m θ) : False := literal_witness_infeasible ok213 h

def witness214 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 2, 3, 0, 4, 5],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1550,1700,2871,231666⟩⟩, ⟨⟨2,3,false⟩,⟨2613,2871,2871,226488⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,1,true⟩,⟨1200,1420,1700,439779⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok214 : witnessOK witness214=true := by decide +kernel
theorem infeasible214 {m θ : Nat→ℝ} (h : Pose witness214.box witness214.chart m θ) : False := literal_witness_infeasible ok214 h

def witness215 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 3, 0, 4, 5, 1],[6, 7, 2, 8, 9, 3, 10, 4, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,2871,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,1,false⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨1,6,true⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok215 : witnessOK witness215=true := by decide +kernel
theorem infeasible215 {m θ : Nat→ℝ} (h : Pose witness215.box witness215.chart m θ) : False := literal_witness_infeasible ok215 h

def witness216 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 2, 4, 0, 3, 5],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 1, [⟨⟨1,2,false⟩,⟨1550,1700,2871,231666⟩⟩, ⟨⟨2,4,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨4,0,false⟩,⟨1200,1420,3195,22980⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok216 : witnessOK witness216=true := by decide +kernel
theorem infeasible216 {m θ : Nat→ℝ} (h : Pose witness216.box witness216.chart m θ) : False := literal_witness_infeasible ok216 h

def witness217 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 2, 4, 0, 3, 5, 1],[6, 7, 2, 8, 9, 4, 10, 3, 11, 12, 5, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,2871,191333⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok217 : witnessOK witness217=true := by decide +kernel
theorem infeasible217 {m θ : Nat→ℝ} (h : Pose witness217.box witness217.chart m θ) : False := literal_witness_infeasible ok217 h

def witness218 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 3, 2, 0, 4, 5],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 1, [⟨⟨1,3,false⟩,⟨1550,1700,2871,231666⟩⟩, ⟨⟨3,2,false⟩,⟨2613,2871,2871,226488⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,1,true⟩,⟨1200,1420,1700,439779⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok218 : witnessOK witness218=true := by decide +kernel
theorem infeasible218 {m θ : Nat→ℝ} (h : Pose witness218.box witness218.chart m θ) : False := literal_witness_infeasible ok218 h

def witness219 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 2, 0, 4, 5, 1],[6, 7, 3, 8, 9, 2, 10, 4, 11, 12, 5, 13]⟩, 7, [⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2613,2871,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,1,false⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨1,6,true⟩,⟨1550,1700,3785,0⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok219 : witnessOK witness219=true := by decide +kernel
theorem infeasible219 {m θ : Nat→ℝ} (h : Pose witness219.box witness219.chart m θ) : False := literal_witness_infeasible ok219 h

def witness220 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 4, [⟨⟨4,9,false⟩,⟨2828,3195,5013,0⟩⟩, ⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,5,false⟩,⟨3113,3195,5013,50372⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,3,true⟩,⟨1550,1700,2871,231666⟩⟩, ⟨⟨3,4,false⟩,⟨2635,2871,3195,211277⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok220 : witnessOK witness220=true := by decide +kernel
theorem infeasible220 {m θ : Nat→ℝ} (h : Pose witness220.box witness220.chart m θ) : False := literal_witness_infeasible ok220 h

def witness221 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 3, 4, 0, 2, 5],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 1, [⟨⟨1,3,false⟩,⟨1550,1700,2871,231666⟩⟩, ⟨⟨3,4,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨4,0,false⟩,⟨1200,1420,3195,22980⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,1,true⟩,⟨1550,1700,3195,164534⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok221 : witnessOK witness221=true := by decide +kernel
theorem infeasible221 {m θ : Nat→ℝ} (h : Pose witness221.box witness221.chart m θ) : False := literal_witness_infeasible ok221 h

def witness222 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 9, 4, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2871,191333⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok222 : witnessOK witness222=true := by decide +kernel
theorem infeasible222 {m θ : Nat→ℝ} (h : Pose witness222.box witness222.chart m θ) : False := literal_witness_infeasible ok222 h

def witness223 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 2, 0, 3, 5],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,2,false⟩,⟨2613,2871,5013,0⟩⟩, ⟨⟨2,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok223 : witnessOK witness223=true := by decide +kernel
theorem infeasible223 {m θ : Nat→ℝ} (h : Pose witness223.box witness223.chart m θ) : False := literal_witness_infeasible ok223 h

def witness224 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 2, 0, 3, 5, 1],[6, 7, 4, 8, 9, 2, 10, 3, 11, 12, 5, 13]⟩, 3, [⟨⟨3,5,false⟩,⟨2635,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,3,false⟩,⟨1200,1420,2871,191333⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok224 : witnessOK witness224=true := by decide +kernel
theorem infeasible224 {m θ : Nat→ℝ} (h : Pose witness224.box witness224.chart m θ) : False := literal_witness_infeasible ok224 h

def witness225 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 1, 4, 3, 0, 2, 5],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 8, [⟨⟨8,9,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨9,3,false⟩,⟨2635,2871,5013,0⟩⟩, ⟨⟨3,0,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2871,191333⟩⟩, ⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,6,true⟩,⟨3113,3195,3785,176950⟩⟩, ⟨⟨6,7,false⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨7,8,false⟩,⟨5013,5013,5013,127851⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok225 : witnessOK witness225=true := by decide +kernel
theorem infeasible225 {m θ : Nat→ℝ} (h : Pose witness225.box witness225.chart m θ) : False := literal_witness_infeasible ok225 h

def witness226 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2635, 2828, 3113, 3740] #[1420, 1700, 2871, 2871, 3195, 3195, 3785], ⟨[6, 4, 3, 0, 2, 5, 1],[6, 7, 4, 8, 9, 3, 10, 2, 11, 12, 5, 13]⟩, 2, [⟨⟨2,5,false⟩,⟨2613,2871,3195,211277⟩⟩, ⟨⟨5,1,false⟩,⟨1550,1700,3195,164534⟩⟩, ⟨⟨1,0,true⟩,⟨1200,1420,1700,439779⟩⟩, ⟨⟨0,2,false⟩,⟨1200,1420,2871,191333⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok226 : witnessOK witness226=true := by decide +kernel
theorem infeasible226 {m θ : Nat→ℝ} (h : Pose witness226.box witness226.chart m θ) : False := literal_witness_infeasible ok226 h

def witness227 : Witness := ⟨fromArrays #[1200, 1550, 2613, 2871, 2871, 3113, 3740] #[1420, 1700, 3034, 3107, 3195, 3195, 3785], ⟨[6, 3, 4, 0, 2, 5, 1],[6, 7, 3, 8, 4, 9, 10, 2, 11, 12, 5, 13]⟩, 9, [⟨⟨9,10,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨10,11,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨11,12,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨12,13,false⟩,⟨5013,5013,5013,127851⟩⟩, ⟨⟨13,6,true⟩,⟨3740,3785,5013,114006⟩⟩, ⟨⟨6,3,false⟩,⟨2871,3107,3785,173930⟩⟩, ⟨⟨3,4,false⟩,⟨2871,3107,3195,205406⟩⟩, ⟨⟨4,9,false⟩,⟨2871,3195,5013,0⟩⟩]⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem ok227 : witnessOK witness227=true := by decide +kernel
theorem infeasible227 {m θ : Nat→ℝ} (h : Pose witness227.box witness227.chart m θ) : False := literal_witness_infeasible ok227 h

end A023393CoarseTable
#print axioms A023393CoarseTable.infeasible190
#print axioms A023393CoarseTable.infeasible227
