import Std

/-! Kernel-checked finite arithmetic for the order-40 bound in the
(a,b,omega,chi)=(3,6,4,8) branch. Graph-theoretic link hypotheses and full H2
are not formalized here. The 14-vertex classification has a separate replay. -/
namespace Wide628Order40

def slacks : Nat → Nat → Nat → List (List Nat)
  | 0, _, d => if d = 0 then [[]] else []
  | k+1, l, d => ((List.range (d+1)).drop l).flatMap fun x =>
      if (k+1)*x ≤ d then (slacks k x (d-x)).map (x :: ·) else []

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

def vals (lo hi : Nat) : List Nat := (List.range (hi+1)).drop lo

def lower (s h : Nat) : Nat :=
  (4-s-h) + if 2 ≤ h ∧ s+h ≤ 4 then 1 else 0

def optMax (p : Option Int) (x : Int) : Option Int :=
  some (p.elim x (max x))

def pairCap (s h t : Nat) : Option Int :=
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

def offsets (price E : Nat) (s h : Nat) : Option Int :=
  (List.range (E+1)).foldl (fun a e =>
    match pairCap s h (lower s h + e) with
    | none => a
    | some score => optMax a (score - (price : Int)*e)) none

def bound (n d price : Nat) : Option Int :=
  (slacks 4 0 d).foldl (fun out ss =>
    let ps := pairs ss
    let u := n-20-d
    let minimum := (ps.map (fun (s,h) => lower s h)).sum
    if u<minimum then out else
      let e := u-minimum
      match (ps.mapM (fun (s,h) => offsets price e s h) : Option (List Int)) with
      | none => out
      | some os => optMax out ((price : Int)*e+os.sum)) none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem order39PriceMargins :
    (List.range 16).map (fun d => bound 39 d 11) =
      [none, none, none, some (-4), some (-14), some (-2), some (-2),
       some (-4), some (-8), some (-10), some (-15), some (-26), some (-43),
       some (-60), some (-71), some (-82)] := by
  decide

theorem regularRow (d m : Nat) (hm : m≤4) (hd : 1+(4-m)+d=5) :
    d=m := by omega

theorem minimumBiCaps (s h k : Int) (hs : s=0 ∨ s=1) (hh : h=0 ∨ h=1)
    (hk : 5≤k) :
    (s+h=0 → (2-s-h)*5+4-s-h-2*s*h-2*k≤4) ∧
    (s+h=1 → (2-s-h)*5+4-s-h-2*s*h-2*k≤ -2) ∧
    (s+h=2 → (2-s-h)*5+4-s-h-2*s*h-2*k≤ -10) := by
  rcases hs with hs|hs <;> rcases hh with hh|hh <;> subst s <;> subst h <;> omega

end Wide628Order40

#print axioms Wide628Order40.order39PriceMargins
#print axioms Wide628Order40.regularRow
#print axioms Wide628Order40.minimumBiCaps
