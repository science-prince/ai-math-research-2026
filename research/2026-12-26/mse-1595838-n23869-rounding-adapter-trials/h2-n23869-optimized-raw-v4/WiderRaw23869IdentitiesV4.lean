import WiderRaw23869SharedV4
namespace WiderRaw23869IdentitiesV4
open WiderRaw23869SharedV4 WiderGlobalUnsignedRankGateV1 WiderRankFastCutoff

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem splitIdentity : Nat.fib 23870=Q*(knownPowers.map (fun z => z.1^z.2)).prod := by
  rw [← fastFib_eq (by decide : 23870<2^15)]
  decide +kernel

theorem actualLcm (xs : List Nat) (h : ∀ d∈xs,d<2^15) :
    fastLcm xs = fibLcm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [fastLcm,fibLcm,fastFib_eq (h x (List.mem_cons_self ..))]
    exact congrArg ((Nat.fib x).lcm) (ih (fun d hd => h d (List.mem_cons_of_mem x hd)))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row0 : ([g1, g2, g5, g7] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row1 : ([g10, g11, g14, g22] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row2 : ([g31, g35, g55, g62] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row3 : ([g70, g77, g110, g154] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row4 : ([g155, g217, g310, g341] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row5 : ([g385, g434, g682, g770] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row6 : ([g1085, g1705, g2170, g2387] : List Group).all checkRow=true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem row7 : ([g3410, g4774, g11935, g23870] : List Group).all checkRow=true := by decide +kernel
theorem allRowsChecked : rows.all checkRow=true := by
  rw [show rows = [g1, g2, g5, g7] ++ [g10, g11, g14, g22] ++ [g31, g35, g55, g62] ++ [g70, g77, g110, g154] ++ [g155, g217, g310, g341] ++ [g385, g434, g682, g770] ++ [g1085, g1705, g2170, g2387] ++ [g3410, g4774, g11935, g23870] by rfl]
  simp only [List.all_append,row0,row1,row2,row3,row4,row5,row6,row7,Bool.and_true]
#print axioms actualLcm
#print axioms splitIdentity
#print axioms allRowsChecked
end WiderRaw23869IdentitiesV4
