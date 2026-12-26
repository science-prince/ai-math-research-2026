import WiderH2AdaptiveDevCore

namespace WiderH2RankWindowCacheV2

open WiderFrontRankCore WiderResidualData

def rankPairs : List (Nat × Nat) := ranksTo1001.map (fun p => (p.p,p.r))

def support (P : List (Nat × Nat)) (n : Nat) : List Nat :=
  (P.filter (fun z => n % z.2 == 0)).map Prod.fst

theorem support_rankPairs (n : Nat) :
    support rankPairs n = WiderFrontBridge.front n := by
  unfold support rankPairs WiderFrontBridge.front WiderFrontRankCore.support1001
  rw [List.filter_map,List.map_map]
  rfl

private def activeOn (a w : Nat) (p : Nat × Nat) : Bool :=
  decide (a ≤ ((a+w)/p.2)*p.2)

def active (a w : Nat) : List (Nat × Nat) :=
  rankPairs.filter (activeOn a w)

private theorem active_if_hit {a w n : Nat} {p : Nat × Nat}
    (ha : a ≤ n) (hb : n ≤ a+w) (hit : n % p.2 = 0) :
    activeOn a w p = true := by
  unfold activeOn
  apply decide_eq_true_eq.mpr
  have e := Nat.mod_add_div n p.2
  rw [hit,Nat.zero_add,Nat.mul_comm p.2] at e
  have mono : n / p.2 ≤ (a+w) / p.2 := Nat.div_le_div_right hb
  have h := Nat.mul_le_mul_right p.2 mono
  rw [e] at h
  exact ha.trans h

theorem support_active {a w n : Nat} (ha : a ≤ n) (hb : n ≤ a+w) :
    support (active a w) n = WiderFrontBridge.front n := by
  rw [←support_rankPairs]
  unfold support active
  rw [List.filter_filter]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro p _
  cases e : n % p.2 == 0
  · simp only [Bool.false_and]
  · simp only [Bool.true_and]
    exact active_if_hit ha hb (beq_iff_eq.mp e)

def prepare (P : List (Nat × Nat)) (a w : Nat) : List (List Nat) :=
  (List.range (w+1)).map (fun i => support P (a+i))

private theorem get_prepare {P : List (Nat × Nat)} {a w i : Nat} (h : i ≤ w) :
    (prepare P a w).getD i [] = support P (a+i) := by
  have hi : i < (prepare P a w).length := by
    simpa only [prepare,List.length_map,List.length_range] using Nat.lt_succ_of_le h
  rw [← List.getElem_eq_getD (h:=hi)]
  simp only [prepare,List.getElem_map,List.getElem_range]

theorem get_active_prepare (a w i : Nat) (h : i ≤ w) :
    (prepare (active a w) a w).getD i [] = WiderFrontBridge.front (a+i) := by
  rw [get_prepare h]
  exact support_active (Nat.le_add_right a i) (Nat.add_le_add_left h a)

private def packetRow (Q : List (List Nat)) (a i : Nat) (v : Bool) : Row :=
  let l := Q.getD i []
  let r := Q.getD (i+1) []
  ⟨a+i,1001,v,if v then r else l,if v then l else r⟩

private theorem row_eq (a w i : Nat) (h : i < w) (v : Bool) :
    packetRow (prepare (active a w) a w) a i v =
      WiderFrontBaseline.smallRow (a+i) v := by
  have h0 := get_active_prepare a w i (Nat.le_of_lt h)
  have h1 := get_active_prepare a w (i+1) (Nat.succ_le_of_lt h)
  simp only [List.getD_eq_getElem?_getD] at h0 h1
  cases v
  · simpa [packetRow,WiderFrontBaseline.smallRow,Nat.add_assoc] using And.intro h0 h1
  · simpa [packetRow,WiderFrontBaseline.smallRow,Nat.add_assoc] using And.intro h1 h0

private def routeShared (Q : List (List Nat)) (a i route : Nat) : Bool :=
  if route < 2 then decide (packetRow Q a i (route==0)).cheapGap
  else
    let z := route-2
    let W := WiderH2Route.wheelOf (z/32)
    (W != 0) && decide
      (WiderWheeledComparison.finiteGap (packetRow Q a i (z%2==0)) W (z%32/2+1))

private theorem route_eq (a w i : Nat) (h : i < w) (route : Nat) :
    routeShared (prepare (active a w) a w) a i route =
      WiderH2Route.check (a+i) route := by
  simp only [routeShared,WiderH2Route.check,WiderFrontBaseline.cheap,
    WiderWheeledComparison.cheap,row_eq a w i h]

def verifyShared (a w packed : Nat) (Q : List (List Nat)) : Bool :=
  (List.range w).all (fun i =>
    let x := WiderH2Route.byteAt packed i
    (x==255) || routeShared Q a i x)

theorem cached_sound {a w code : Nat} {P : List (Nat × Nat)}
    {Q : List (List Nat)}
    (p : P = active a w) (q : Q = prepare P a w)
    (ok : verifyShared a w code Q = true) :
    WiderH2Route.verifyBlock a w code = true := by
  subst P
  subst Q
  unfold WiderH2Route.verifyBlock
  apply List.all_eq_true.mpr
  intro i hi
  have e := List.all_eq_true.mp ok i hi
  change ((WiderH2Route.byteAt code i == 255) ||
    routeShared (prepare (active a w) a w) a i (WiderH2Route.byteAt code i)) = true at e
  simpa only [WiderH2Route.checkOrResidual,route_eq a w i (List.mem_range.mp hi)] using e

end WiderH2RankWindowCacheV2

#print axioms WiderH2RankWindowCacheV2.support_rankPairs
#print axioms WiderH2RankWindowCacheV2.support_active
#print axioms WiderH2RankWindowCacheV2.get_active_prepare
#print axioms WiderH2RankWindowCacheV2.cached_sound
