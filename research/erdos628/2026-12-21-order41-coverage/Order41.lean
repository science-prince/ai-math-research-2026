import Std

/-! Exact arithmetic exclusion for n=40 in the restricted (3,6,4,8) branch.
The link reduction, repeated-neighborhood arguments, and the validity of the
two refined local caps are supplied separately in the paper/Python replay. -/
namespace Order41
def slacks : Nat → Nat → Nat → List (List Nat)
  | 0, _, d => if d = 0 then [[]] else []
  | k+1, l, d => ((List.range (d+1)).drop l).flatMap fun x =>
      if (k+1)*x ≤ d then (slacks k x (d-x)).map (x :: ·) else []

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

def vals (lo hi : Nat) : List Nat := (List.range (hi+1)).drop lo

def lower (s h : Nat) : Nat :=
  max 2 (4-s-h)

def optMax (p : Option Int) (x : Int) : Option Int :=
  some (p.elim x (max x))

def earlierCap (s h t : Nat) : Option Int :=
  if s+h+t=4 then
    match s,h with
    | 0,0 => some 4
    | 0,1 => some (-2)
    | 1,1 => some (-10)
    | _,_ => none
  else
    let q := 4+s
    let r := 4+h
    let lo := 4+s+h
    let hi := min (q*r) (min (q*(h+t)) (r*(s+t)))
    if hi < lo then none else
      let base : Int := if t=2 then -(↑s+↑h)
        else if t<2 then -2*lo
        else (t*max q r : Nat) - (2*lo : Nat)
      if t=0 then some base else
        some <| (vals 1 (min q (s+t))).foldl (fun acc d =>
          (vals 1 (min r (h+t))).foldl (fun v e =>
            let m := max lo (max (d*e) (if s=0 ∧ h=0 ∧ (d≠1 ∨ e≠1) then 5 else 0))
            if m≤hi ∧ (t≥3 ∨ d+e≥5) then
              max v ((t*(d+e) : Nat) - (2*m : Nat) : Int)
            else v) acc) base


def pairCap (refined : Bool) (s h t : Nat) : Option Int :=
  (earlierCap s h t).map fun a =>
    if refined && t == 3 && (s,h) == (0,2) then min a 2
    else if refined && t == 3 && (s,h) == (1,1) then min a 1
    else a

def scores (refined : Bool) : List (Nat × Nat) → Nat → Option Int
  | [], _ => some 0
  | (s,h)::ps, B =>
    (vals (lower s h) B).foldl (fun out t =>
      match pairCap refined s h t, scores refined ps (B-t) with
      | some a, some b => optMax out (a+b)
      | _, _ => out) none

def maxBySlackSum (refined : Bool) (D : Nat) : Option Int :=
  (slacks 4 0 D).foldl (fun out ss =>
    match scores refined (pairs ss) (20-D) with
    | some x => optMax out x
    | none => out) none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem order40Margins :
    (List.range 9).map (maxBySlackSum true) =
      [none, none, some (-14), some (-4), some (-2), some (-6),
       some (-4), some (-14), some (-24)] := by decide

-- A single bucket covering both private sides forces all private cross
-- edges to be absent, leaving one anchor plus one bucket neighbor.
theorem oneBucketImpossible (crossDeg : Nat) (hcross : crossDeg=0)
    (hmin : 5 ≤ 1+1+crossDeg) : False := by omega

-- Forced pairs and extra pairs are disjoint. The two shore counts may
-- overlap, hence the correct combination uses max, not addition.
theorem extraMissing (M F L R : Nat) (hL : F+L ≤ M) (hR : F+R ≤ M) :
    F+max L R ≤ M := by omega

end Order41

#print axioms Order41.order40Margins
#print axioms Order41.oneBucketImpossible
#print axioms Order41.extraMissing
