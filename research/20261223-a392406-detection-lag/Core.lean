import Init
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
namespace RunsExact

-- Words are in newest-first order.
def encAux : List Nat → Nat → Nat → List Nat
| [], _, k => [k]
| a :: as, x, k => if a = x then encAux as x (k+1) else k :: encAux as a 1

def enc : List Nat → List Nat
| [] => []
| a :: as => encAux as a 1

def resistance : Nat → List Nat → Nat
| 0, _ => 0
| k+1, a::b::xs => 1 + resistance k (enc (a::b::xs))
| _+1, _ => 0

def cost (w : List Nat) : Nat := 1 + resistance (2*w.length) w

def bump : List Nat → List Nat
| [] => []
| a::as => (a+1)::as

def good : List Nat → Bool
| a::b::_ => decide (b<a)
| _ => true

def step (w : List Nat) (z : Nat) : List Nat × Nat :=
  if z = cost w then (bump w,z) else (1::w,cost w)

def tally : Nat → List Nat → Nat → Nat → Nat → Option (Nat × Nat)
| 0, _, _, _, _ => none
| fuel+1, w, z, time, last =>
  let c := cost w
  if z = c then
    if good w then some (last,time) else tally fuel (bump w) z (time+1) last
  else tally fuel (1::w) c (time+1) (time+1)

def comps : Nat → List (List Nat)
| 0 => [[]]
| n+1 => (comps n).flatMap fun w =>
  match w with
  | [] => [[1]]
  | _::_ => [1::w,bump w]

def maximumShape (n : Nat) : List Nat := [1,n-6,1,1,1,2]
def target (n : Nat) : Nat := 3*n-18

def checkOne (n : Nat) (w : List Nat) (matching : Bool) : Bool :=
  match tally 200 w (if matching then cost w else 0) 0 0 with
  | none => false
  | some (k,t) =>
    let sharp := matching && decide (w = maximumShape n) && decide (cost w = 6)
    (decide (k < target n) || (decide (k = target n) && sharp)) &&
    (decide (t < 4*n-24) || (decide (t = 4*n-24) && sharp)) &&
    (decide (t-k < n-1) || (decide (t-k = n-1) && !matching && decide (w = [n-1,1])))

def held (n : Nat) : List (List Nat) :=
  (List.range 9).flatMap fun gap =>
    (List.range gap).flatMap fun d =>
      let b := n-gap
      if 0<d ∧ d<b ∧ target n≤2*b-d+20 then
        (comps (gap-d)).map fun pre => d::b::pre
      else []
def direct (n : Nat) : List (List Nat) :=
  (List.range 5).flatMap fun k =>
    let d := n-k
    if 0<k ∧ target n≤2*d+9 then
      (comps k).map fun pre => d::pre
    else []

def allChecked (n : Nat) : Bool :=
  (held n).all (fun w => checkOne n w true) &&
  (direct n).all (fun w => checkOne n w false)

theorem held_cardinality : ((List.range 10).map (fun k => (held (k+20)).length)).sum = 731 := by decide
theorem direct_cardinality : ((List.range 10).map (fun k => (direct (k+20)).length)).sum = 22 := by decide

theorem check20 : allChecked 20 = true := by decide
theorem check21 : allChecked 21 = true := by decide
theorem check22 : allChecked 22 = true := by decide
theorem check23 : allChecked 23 = true := by decide
theorem check24 : allChecked 24 = true := by decide
theorem check25 : allChecked 25 = true := by decide
theorem check26 : allChecked 26 = true := by decide
theorem check27 : allChecked 27 = true := by decide
theorem check28 : allChecked 28 = true := by decide
theorem check29 : allChecked 29 = true := by decide

theorem initial_profile (b d : Nat) (hb : b ≠ 1) (h : d ≠ b) :
    cost [d,b,1,1,1,2] = 6 := by simp [cost,resistance,enc,encAux,Ne.symm hb,Ne.symm h]
theorem first_hit (b : Nat) (hb : b ≠ 1) :
    cost [b,b,1,1,1,2] = 4 := by simp [cost,resistance,enc,encAux,Ne.symm hb]
theorem second_plateau (b d : Nat) (hb : b ≠ 1) (h : d ≠ b) :
    cost [d,b,b,1,1,1,2] = 4 := by simp [cost,resistance,enc,encAux,Ne.symm hb,Ne.symm h]
theorem second_hit (b : Nat) (hb : b ≠ 1) :
    cost [b,b,b,1,1,1,2] = 5 := by simp [cost,resistance,enc,encAux,Ne.symm hb]
theorem third_plateau (b d : Nat) (hb : b ≠ 1) (h : d ≠ b) :
    cost [d,b,b,b,1,1,1,2] = 5 := by simp [cost,resistance,enc,encAux,Ne.symm hb,Ne.symm h]
theorem third_hit (b : Nat) (hb : b ≠ 1) :
    cost [b,b,b,b,1,1,1,2] = 4 := by simp [cost,resistance,enc,encAux,Ne.symm hb]
theorem final_plateau (b d : Nat) (hb : b ≠ 1) :
    cost (d::[b,b,b,b,1,1,1,2]) = 4 := by
  by_cases hd : b=d
  · subst d; simp [cost,resistance,enc,encAux,Ne.symm hb]
  · simp [cost,resistance,enc,encAux,Ne.symm hb,hd]

theorem initial_wait_step (b d : Nat) (hb : 1<b) (hd : d<b) :
    step [d,b,1,1,1,2] 6 = ([d+1,b,1,1,1,2],6) := by
  simp [step,initial_profile b d (by omega) (by omega),bump]
theorem first_change (b : Nat) (hb : 1<b) :
    step [b,b,1,1,1,2] 6 = ([1,b,b,1,1,1,2],4) := by
  simp [step,first_hit b (by omega)]
theorem second_wait_step (b d : Nat) (hb : 1<b) (hd : d<b) :
    step [d,b,b,1,1,1,2] 4 = ([d+1,b,b,1,1,1,2],4) := by
  simp [step,second_plateau b d (by omega) (by omega),bump]
theorem second_change (b : Nat) (hb : 1<b) :
    step [b,b,b,1,1,1,2] 4 = ([1,b,b,b,1,1,1,2],5) := by
  simp [step,second_hit b (by omega)]
theorem third_wait_step (b d : Nat) (hb : 1<b) (hd : d<b) :
    step [d,b,b,b,1,1,1,2] 5 = ([d+1,b,b,b,1,1,1,2],5) := by
  simp [step,third_plateau b d (by omega) (by omega),bump]
theorem third_change (b : Nat) (hb : 1<b) :
    step [b,b,b,b,1,1,1,2] 5 = ([1,b,b,b,b,1,1,1,2],4) := by
  simp [step,third_hit b (by omega)]
theorem final_wait_step (b d : Nat) (hb : 1<b) :
    step (d::[b,b,b,b,1,1,1,2]) 4 = ((d+1)::[b,b,b,b,1,1,1,2],4) := by
  simp [step,final_plateau b d (by omega),bump]

theorem sharp_count_arithmetic (b : Nat) (hb : 1≤b) :
    (b-1)+1+(b-1)+1+(b-1)+1 = target (b+6) := by
  simp [target]; omega
theorem detection_arithmetic (b : Nat) (hb : 1≤b) :
    (b-1)+1+(b-1)+1+(b-1)+1+b = 4*b := by omega

theorem sharp_bound (n b d : Nat) (hd : 1≤d) (hw : b+5+d≤n)
    (hn : 20≤n) : 3*b-d+1≤target n := by simp [target];omega
theorem sharp_tie (n b d : Nat) (hd : 1≤d) (hw : b+5+d≤n)
    (hn : 20≤n) (he : 3*b-d+1=target n) : d=1 ∧ n=b+6 := by
  simp [target] at he; omega

theorem held_cutoff (n b d : Nat) (hn : 20≤n) (hd : 1≤d)
    (hw : b+4≤n) (he : target n≤2*b-d+20) :
    n≤29 ∧ n-b≤8 := by simp [target] at he;omega
theorem direct_cutoff (n d : Nat) (hn : 20≤n) (hw : d+2≤n)
    (he : target n≤2*d+9) : n≤23 ∧ n-d≤3 := by simp [target] at he; omega

-- Weighted versions of the finite path tails supplied by the upstream cap proof.
-- Once a non-I transition occurs, the new last length is two.
def edgeCost (d : Nat) : Nat :=
  if d=1 then 2 else if d=2 then 3 else if d=3 then 4 else 5
def pathCost (w : List Nat) : Nat := (w.map edgeCost).sum
def tailIII : List (List Nat) :=
   [[],[1],[1,1],[1,1,2],[1,1,2,1],[1,2],[1,4]]
def tailII : List (List Nat) :=
   [[],[1],[1,2],[1,2,1],[1,4]] ++ tailIII.map (3::·)
def nonI : List (List Nat) :=
   [[],[4]] ++ tailIII.map (3::·) ++ tailII.map (2::·)
theorem nonI_cost : nonI.all (fun w => decide (pathCost w+4≤20)) = true := by decide
theorem postDouble_cost : ([[],[2],[2,1]] : List (List Nat)).all
    (fun w => decide (pathCost w+4≤9)) = true := by decide

#print axioms held_cardinality
#print axioms direct_cardinality
#print axioms check20
#print axioms check21
#print axioms check22
#print axioms check23
#print axioms check24
#print axioms check25
#print axioms check26
#print axioms check27
#print axioms check28
#print axioms check29
#print axioms initial_profile
#print axioms first_hit
#print axioms second_plateau
#print axioms second_hit
#print axioms third_plateau
#print axioms third_hit
#print axioms final_plateau
#print axioms initial_wait_step
#print axioms first_change
#print axioms second_wait_step
#print axioms second_change
#print axioms third_wait_step
#print axioms third_change
#print axioms final_wait_step
#print axioms sharp_count_arithmetic
#print axioms detection_arithmetic
#print axioms sharp_bound
#print axioms sharp_tie
#print axioms held_cutoff
#print axioms direct_cutoff
#print axioms nonI_cost
#print axioms postDouble_cost

def iterate (s : List Nat × Nat) : Nat → List Nat × Nat
| 0 => s
| k+1 => let v := iterate s k; step v.1 v.2

theorem linear_wait (P : List Nat) (c d k : Nat)
    (h : ∀ i, i<k → cost ((d+i)::P)=c) :
    iterate (d::P,c) k = ((d+k)::P,c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (iterate (d::P,c) k).1 (iterate (d::P,c) k).2 = _
    rw [ih (fun i hi => h i (by omega))]
    simp [step, h k (by omega), bump, Nat.add_assoc]

theorem lag_first (d : Nat) (hd : d ≠ 1) :
    cost [d,1] = 3 := by
  simp [cost,resistance,enc,encAux,Ne.symm hd]
theorem lag_pre_hit (d j : Nat) (hd : d ≠ 1) (hj : j ≠ d) :
    cost [j,d,1] = 3 := by
  simp [cost,resistance,enc,encAux,Ne.symm hd,Ne.symm hj]
theorem lag_hit (d : Nat) (hd : d ≠ 1) :
    cost [d,d,1] = 4 := by
  simp [cost,resistance,enc,encAux,Ne.symm hd]
theorem lag_final (d j : Nat) (hd : d ≠ 1) :
    cost [j,d,d,1] = 4 := by
  by_cases h : d=j
  · subst j; simp [cost,resistance,enc,encAux,Ne.symm hd]
  · simp [cost,resistance,enc,encAux,Ne.symm hd,h]

def detectBound (n : Nat) : Nat := 4*n-24
theorem detect_sharp (n b d : Nat) (hd : 1≤d) (hw : b+5+d≤n)
    (hn : 20≤n) : 4*b-d+1≤detectBound n := by simp [detectBound];omega
theorem detect_tie (n b d : Nat) (hd : 1≤d) (hw : b+5+d≤n)
    (hn : 20≤n) (he : 4*b-d+1=detectBound n) : d=1 ∧ n=b+6 := by
  simp [detectBound] at he; omega
theorem small_direct_lt (n d : Nat) (hn : 20≤n) (hw : d+1≤n) :
    2*d+1<detectBound n ∧ d+21<detectBound n := by
  simp [detectBound]; omega
theorem double_direct_lt (n d : Nat) (hn : 20≤n) (hw : d+2≤n) :
    3*d+1<detectBound n ∧ 2*d+10<detectBound n := by
  simp [detectBound]; omega
theorem double_multiplicity_lt (n d : Nat) (hn : 20≤n) (hw : 2*d≤n) :
    3*d+1<detectBound n := by simp [detectBound]; omega
theorem equal_init_lt (n b : Nat) (hn : 20≤n) (hw : 2*b≤n) :
    3*b+5<detectBound n ∧ 2*b+24<detectBound n := by
  simp [detectBound]; omega
theorem hold_noI_lt (n b d : Nat) (hn : 20≤n) (hw : b+d≤n) (hp : 1≤d) :
    2*b-d+1<detectBound n ∧ b-d+21<detectBound n := by
  simp [detectBound]; omega
theorem hold_oneI_lt (n b d : Nat) (hn : 20≤n) (hw : b+4≤n) (hp : 1≤d) :
    3*b-d+1<detectBound n ∧ 2*b-d+21<detectBound n := by
  simp [detectBound]; omega
theorem small_orbit_lt (n : Nat) (hn : 20≤n) : 30<detectBound n := by
  simp [detectBound]; omega
theorem lag_equal_initial_lt (n b : Nat) (hn : 5≤n) (hb : 2*b≤n) : b+1<n-1 := by omega
theorem lag_already_constant_tie (n b d : Nat) (hn : 5≤n) (hd : 1≤d)
    (hw : b+d≤n) (he : b-d+1=n-1) : d=1 ∧ b=n-1 := by omega

#print axioms linear_wait
#print axioms lag_first
#print axioms lag_pre_hit
#print axioms lag_hit
#print axioms lag_final
#print axioms detect_sharp
#print axioms detect_tie
#print axioms small_direct_lt
#print axioms double_direct_lt
#print axioms double_multiplicity_lt
#print axioms equal_init_lt
#print axioms hold_noI_lt
#print axioms hold_oneI_lt
#print axioms small_orbit_lt
#print axioms lag_equal_initial_lt
#print axioms lag_already_constant_tie
end RunsExact
