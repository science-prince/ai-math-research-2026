import V788GeometryB

namespace A023393EarlierZero
open A023393LiteralAcute
def block0 : List ZeroArc := [
  ⟨16,6,1,2560000,2890000,3740,3785,0,0,0,5514634845720000⟩,
  ⟨36,6,1,2402500,2890000,3740,3785,0,(-10062093381340000),37632229246211600000,227420493300000⟩,
  ⟨44,6,1,2402500,2890000,3740,3785,0,0,0,1819363946400000⟩,
  ⟨45,6,1,2402500,2890000,3740,3785,0,0,0,1819363946400000⟩,
  ⟨60,6,1,2560000,2890000,3740,3785,0,0,0,7301065852080000⟩]

set_option maxRecDepth 22500 in
set_option maxHeartbeats 2500000 in
private theorem block0_checked : block0.all zeroOK=true := by decide +kernel

def groups : List (List ZeroArc) := [block0]

def table : List ZeroArc := groups.flatten

private theorem checks : groups.all (fun g=>g.all zeroOK)=true := by
  simp only [groups,List.all_cons,List.all_nil,Bool.and_self,block0_checked]

theorem exact_earlier_arcs : table.all zeroOK=true := A023393ExactArcEndpoints.valid_flatten checks

theorem count : table.length=5 := by decide +kernel
end A023393EarlierZero
#print axioms A023393EarlierZero.exact_earlier_arcs
#print axioms A023393EarlierZero.count
