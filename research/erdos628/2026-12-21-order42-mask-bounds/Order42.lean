import Std

/-! Global finite arithmetic for the order-41 exclusion in the restricted
Erdős 628 branch. The new local caps and graph arguments are independently
supplied in the C++/Python replay and written proof. -/
namespace Order42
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


def addedCap (s h t : Nat) : Option Int :=
  match s,h,t with
  | 0,2,3 => some 0
  | 1,1,3 => some 1
  | 1,2,3 => some 1
  | 2,2,3 => some 0
  | 0,0,4 => some 8
  | 0,1,4 => some 6
  | 0,2,4 => some 8
  | 1,1,4 => some 6
  | 1,2,4 => some 8
  | 2,2,4 => some 8
  | 0,1,5 => some 15
  | 0,2,5 => some 19
  | 1,1,5 => some 15
  | _,_,_ => none

def pairCap (s h t : Nat) : Option Int :=
  if s=0 ∧ t=2 then none
  else (earlierCap s h t).map fun a => (addedCap s h t).elim a (min a)

def scores : List (Nat × Nat) → Nat → Option Int
  | [], _ => some 0
  | (s,h)::ps, B =>
    (vals (lower s h) B).foldl (fun out t =>
      match pairCap s h t, scores ps (B-t) with
      | some a, some b => optMax out (a+b)
      | _, _ => out) none

def maxBySlackSum (D : Nat) : Option Int :=
  (slacks 4 0 D).foldl (fun out ss =>
    match scores (pairs ss) (21-D) with
    | some x => optMax out x
    | none => out) none


set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem order41Margins :
    (List.range 10).map maxBySlackSum =
      [none, none, some (-3), some (-3), some (-1), some (-1),
       some (-1), some (-9), some (-15), some (-26)] := by decide

end Order42

#print axioms Order42.order41Margins
