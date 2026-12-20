import Lean

/-! Integer inventory certificate for the order restriction in Erdős 628 H2.
    The graph-theoretic bridge is proved on paper in CHECKPOINT.md, not here. -/

namespace Erdos628Inventory

def slackTuplesAux : Nat → Nat → Nat → List (List Nat)
  | 0, _, d => if d = 0 then [[]] else []
  | m+1, lo, d => ((List.range (d+1)).drop lo).flatMap (fun x =>
      if x * (m+1) ≤ d then
        (slackTuplesAux m x (d-x)).map (fun xs => x :: xs)
      else [])

def pairSlacks : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairSlacks xs

def multiplicityLower (s t : Nat) : Nat :=
  if min s t = 0 then (if max s t ≤ 1 then 2 else 1) else 0

def missingUpper (s t u : Nat) : Nat :=
  let q := 4+s
  let r := 4+t
  min (q*r) (min (q*(t+u)) (r*(s+u)))

def oneVertexCap (s t u m : Nat) : Nat :=
  let q := 4+s
  let r := 4+t
  ((List.range (min q (s+u)+1)).drop 1).foldl (fun acc x =>
    let y := min r (min (t+u) (m/x))
    if y = 0 then acc else max acc (x+y)) (max q r)

def pairScore (s t u : Nat) : Option Int :=
  let lo := max (4+s) (4+t)
  let hi := missingUpper s t u
  if hi < lo then none else
    some <| ((List.range (hi+1)).drop lo).foldl (fun best m =>
      max best ((u * oneVertexCap s t u m : Nat) - (2*m : Nat) : Int))
      (-2 * (hi : Int) - 1)

/- Cache the scores once for each pair and each multiplicity. -/
def pairOptions (U : Nat) (st : Nat × Nat) : List (Nat × Int) :=
  ((List.range (U+1)).drop (multiplicityLower st.1 st.2)).filterMap
    (fun u => (pairScore st.1 st.2 u).map (fun w => (u,w)))

def running : List (List (Nat × Int)) → Nat → Int → List (List Nat × Int)
  | [], _, w => if 0 ≤ w then [([],w)] else []
  | choices :: rest, rem, w => choices.flatMap (fun tw =>
      if tw.1 ≤ rem then
        (running rest (rem-tw.1) (w+tw.2)).map (fun out => (tw.1 :: out.1,out.2))
      else [])

abbrev Record := List Nat × Nat × List Nat × Int

def inventory (n : Nat) : List Record :=
  if n < 24 then [] else
    (List.range (n-24+1)).flatMap (fun d =>
      let U := n-20-d
      (slackTuplesAux 4 0 d).flatMap (fun s =>
        let choices := (pairSlacks s).map (pairOptions U)
        (running choices U 0).map (fun p => (s,U,p.1,p.2))))

end Erdos628Inventory

namespace Erdos628Inventory

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem upToThirtyTwo :
    (List.range 9 |>.map (fun x => inventory (x+24))) =
      [[],[],[],[],[],[],[],[],[([0,0,0,0],12,[2,2,2,2,2,2],0)]] := by
  decide

theorem twoTightScoreZeroOnlyAtFour :
    ((List.range 9).drop 4).filter (fun m =>
      2 * (oneVertexCap 0 0 2 m : Int) - 2*m = 0) = [4] := by
  decide

#print axioms upToThirtyTwo
#print axioms twoTightScoreZeroOnlyAtFour

end Erdos628Inventory

namespace Erdos628Inventory

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem exactlyThirtyThree :
    inventory 33 =
      [([0,0,0,0],13,[2,2,2,2,2,2],0),
       ([0,0,0,0],13,[2,2,2,2,2,3],4),
       ([0,0,0,0],13,[2,2,2,2,3,2],4),
       ([0,0,0,0],13,[2,2,2,3,2,2],4),
       ([0,0,0,0],13,[2,2,3,2,2,2],4),
       ([0,0,0,0],13,[2,3,2,2,2,2],4),
       ([0,0,0,0],13,[3,2,2,2,2,2],4),
       ([0,0,0,1],12,[2,2,2,2,2,2],0)] := by
  decide

theorem tightLooseScore :
    pairScore 0 1 2 = some 0 ∧
    ((List.range 11).drop 5).filter (fun m =>
      2 * (oneVertexCap 0 1 2 m : Int) - 2*m = 0) = [5] := by
  decide

#print axioms exactlyThirtyThree
#print axioms tightLooseScore

end Erdos628Inventory
