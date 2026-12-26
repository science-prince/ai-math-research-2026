import Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Runs82

-- Last symbol's equality flag, not its numerical value, determines all future runs.
def push (a b : Nat) : List Nat → List Nat
  | [] => [1]
  | c :: cs => if a = b then (c+1) :: cs else 1 :: c :: cs

def runGo : List Nat → Nat → List Nat → List Nat
  | [], _, out => out.reverse
  | x :: xs, a, out => runGo xs x (push x a out)
def run : List Nat → List Nat
  | [] => []
  | x :: xs => runGo xs x [1]

def rr : Nat → List Nat → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | _+1, [_] => 0
  | k+1, a::b::xs => 1 + rr k (run (a::b::xs))
def resistance (xs : List Nat) := rr (2 * xs.length) xs

def pad (xs : List Nat) (k : Nat) := xs ++ [k]

def last3 (xs : List Nat) : Bool := xs.getLast? == some 3

def goodS (s : List Nat) : Bool :=
  last3 s &&
  resistance (s++[1,1]) != resistance (pad s 2) &&
  resistance (s++[2,1]) == resistance (pad s 2) &&
  resistance (pad s 3) != resistance (pad s 2) &&
  resistance (s++[3,1]) == resistance (pad s 3)
def good (p : List Nat) := goodS (run p)

def prependAll (i : Nat) (xs : List (List Nat)) := xs.map (i :: ·)
def extend (xs : List (List Nat)) : List (List Nat) :=
  xs.flatMap fun x => ((1 :: x) :: match x with | [] => [] | j :: js => [((j+1)::js)])
def comps (n : Nat) : List (List Nat) :=
  match n with | 0 => [[]] | i+1 => extend (comps i)

def countGood (w : Nat) : Nat := ((comps w).filter good).length
def tailT (D w : Nat) : List Nat :=
  (List.range ((D+19)/4+1)).filter fun n => n>0 && 3*w + 4*n == D+19
def deficitN (D : Nat) : Nat :=
  ((List.range ((D+19)/3+1)).map fun w => countGood w * (tailT D w).length).sum

theorem push_new {a b : Nat} {out : List Nat} (h : a ≠ b) (ho : out ≠ []) :
    push a b out = 1 :: out := by
  cases out with
  | nil => contradiction
  | cons n ns => simp [push,h]

def finalLabel (a : Nat) : List Nat → Nat
  | [] => a
  | x::xs => finalLabel x xs

theorem push_congr {k l last : Nat} (out : List Nat)
    (h : (k = last) ↔ (l = last)) : push k last out = push l last out := by
  cases out with
  | nil => rfl
  | cons x xs => simp only [push,h]

theorem oneLabelCongr (p : List Nat) (a k l : Nat) (pre : List Nat)
    (h : (k = finalLabel a p) ↔ (l = finalLabel a p)) :
    runGo (p++[k]) a pre = runGo (p++[l]) a pre := by
  induction p generalizing a pre with
  | nil => simpa only [List.nil_append, finalLabel, runGo] using congrArg List.reverse (push_congr pre h)
  | cons x xs ih => exact ih x _ h

theorem twoLabelCongr (p : List Nat) (a k l : Nat) (pre : List Nat)
    (h : (k = finalLabel a p) ↔ (l = finalLabel a p)) (hk : k ≠ 1) (hl : l ≠ 1) :
    runGo (p++[k,1]) a pre = runGo (p++[l,1]) a pre := by
  induction p generalizing a pre with
  | nil =>
    have h' : k = a ↔ l = a := h
    simp only [List.nil_append,runGo]
    rw [push_congr pre h']
    cases push l a pre with
    | nil => rfl
    | cons z zs => simp [push,Ne.symm hk,Ne.symm hl]
  | cons x xs ih => exact ih x _ h

theorem rrTwo {a b c d : Nat} {xs ys : List Nat}
    (hL : (a::b::xs).length = (c::d::ys).length)
    (hR : run (a::b::xs) = run (c::d::ys)) :
    resistance (a::b::xs) = resistance (c::d::ys) := by
  classical
  simp only [resistance]
  rw [hL]
  cases h : 2 * (c::d::ys).length with
  | zero => simp only [rr]
  | succ n => simp only [rr,hR]

theorem appendedResistance (a : Nat) (s : List Nat) (k l : Nat)
    (h : (k = finalLabel a s) ↔ (l = finalLabel a s)) :
    resistance (a::s++[k]) = resistance (a::s++[l]) := by
  have he := oneLabelCongr s a k l [1] h
  cases s with
  | nil => exact rrTwo rfl he
  | cons x xs =>
    apply rrTwo
    · simp
    · exact he

theorem appendedResistanceWithOne (a : Nat) (s : List Nat) (k l : Nat)
    (h : (k = finalLabel a s) ↔ (l = finalLabel a s)) (hk : k ≠ 1) (hl : l ≠ 1) :
    resistance (a::s++[k,1]) = resistance (a::s++[l,1]) := by
  have he := twoLabelCongr s a k l [1] h hk hl
  cases s with
  | nil => exact rrTwo rfl he
  | cons x xs =>
    apply rrTwo
    · simp
    · exact he

-- Two successive changes isolate the unique predecessor giving an equality match.
theorem alternating_hit (p a b c : Nat) 
    (f : Bool → Nat) (h₁ : f (a == p) ≠ f (b == p))
    (h₂ : f (b == p) ≠ f (c == p)) (ac : a ≠ c) : p = b := by
  by_cases h : p = b
  · exact h
  · have bp : (b == p) = false := by simp [Ne.symm h]
    by_cases ap : a = p
    · have cp : c ≠ p := by intro hp; exact ac (ap.trans hp.symm)
      have cz : (c == p) = false := by simp [cp]
      exact False.elim (h₂ (by rw [bp,cz]))
    · have az : (a == p) = false := by simp [ap]
      exact False.elim (h₁ (by rw [bp,az]))

theorem one_transition_stop {A B C : Nat}
    (eqA : A = B) (stay : C = A) : B = C := by omega
theorem delayed_first {d t j : Nat} (ht : t < d) (hj : j < d-t) :
    t+j < d := by omega
theorem delayed_finish {d t : Nat} (h : t ≤ d) : t+(d-t)=d := by omega

theorem low_slope_excluded {n e D : Nat} (N : n ≥ D+38) :
    2*(n-e)+19 < 3*n-18-D := by omega
theorem low_initial_excluded {n D : Nat} (N : n ≥ D+38) :
    26 < 3*n-18-D := by omega
theorem coarse_budget {n e D : Nat} (he : e≤n) (h : 3*n-18-D ≤ 3*(n-e)+8)
    (_N : n ≥ D+38) : 3*e ≤ D+26 := by omega
theorem no_overlong_entry {n e D : Nat} (N : n ≥ D+38) (he : 3*e ≤ D+26) :
    e+2 < n-e := by omega
theorem exact_budget {w t d n D : Nat} (hn : n = w+t+d) (_ht₁ : 1≤t) (ht₂ : t≤d)
    (N : n ≥ D+38) (h : 3*n-18-D ≤ d-t+2*d+1) : 3*w+4*t≤D+19 := by omega
theorem deficit_formula {w t d n : Nat} (hn : n = w+t+d) (ht : t≤d)
    (hdef : 19≤3*w+4*t) (_hsize : n≥19) :
    (3*n-18)-(d-t+2*d+1)=3*w+4*t-19 := by omega

theorem negligible_large_e {n e : Nat} (hn : 20≤n) (he : 9≤e) :
    max (2*(n-e)+19) (3*(n-e)+8) < 3*n-18 := by
  rw [Nat.max_def]; split <;> omega
theorem negligible_e_at19 {e : Nat} (he : 10≤e) :
    max (2*(19-e)+19) (3*(19-e)+8) < 39 := by
  rw [Nat.max_def]; split <;> omega

theorem unique_minimal_profile :
    (List.range 6).map (fun e => (comps e).filter good) =
    [[],[],[],[],[],[[2,1,1,1]]] := by decide

theorem first_spectrum : (List.range 13).map deficitN =
    [1,0,0,1,1,0,3,1,1,3,3,1,9] := by decide

def firstRep (s : List Nat) : Nat :=
  ([1,2,3,4].find? (fun k =>
    resistance (pad s k) == resistance (if k=1 then s else pad s (k-1)))).getD 0
def nextWord (s : List Nat) (k : Nat) : List Nat :=
  if k=1 then s.dropLast ++ [s.getLastD 0 + 1] else s ++ [k-1,1]

def ep : Nat → Bool → List Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, big, s =>
    let k := firstRep s
    let U := nextWord s k
    if k=0 then none
    else if resistance U = resistance (pad s k) then some (0,k)
    else if k=1 && big then
      (ep fuel true U).map (fun (a,b) => (a+1,b))
    else (ep fuel false U).map (fun (a,b) => (a,b+k+1))

def smallInputs (e : Nat) : List (List Nat × Nat) :=
  (comps e).map (·,0) ++
  (List.range e).flatMap (fun j => (comps (e-(j+1))).map (·,j+1))
def eval19 (e : Nat) (entry : List Nat × Nat) : Option (Nat × Nat) :=
  let p := entry.1
  let t := entry.2
  let d := 19-e
  if t=0 then (ep 8 true (run (p++[d]))).map (fun (a,b) => (a,a*d+b))
  else if resistance (p++[d,t]) = resistance (p++[d,d]) then some (0,0)
  else (ep 8 true (run (p++[d,d]))).map (fun (a,b) => (a+1,a*d+b+d-t))
def classify19 (e : Nat) : Bool × List (List Nat × Nat × Nat × Nat) :=
  (smallInputs e).foldl (fun (ok,L) (p,t) =>
    match eval19 e (p,t) with
    | none => (false,L)
    | some (u,v) => (
      ok && decide (u ≤ 3 ∧ v ≤ 39),
      if v ≥ 39 ∨ (u=3 ∧ v≥35) then L++[(p,t,u,v)] else L
    )) (true,[])

theorem classifier19_checked : (List.range 10).map classify19 =
    [(true,[]),(true,[]),(true,[]),(true,[]),
     (true,[([1,1,1],1,2,39)]),(true,[]),
     (true,[([2,1,1,1],1,3,39)]),
     (true,[([3,1,1,1],1,3,36),([2,1,1,1],2,3,35)]),
     (true,[]),(true,[])] := by decide

theorem known_seed_phases :
    let s := run [2,1,1,1]
    goodS s = true ∧
    2+resistance (s++[1,1]) = 6 ∧
    2+resistance (s++[2]) = 4 ∧
    2+resistance (s++[3]) = 5 := by decide

-- Under distinctness from one, the equality pattern after a one-element
-- append determines both T_k and T_k ++ [1]; no magnitude argument.
theorem appendPhase (s : List Nat) (f g : Bool → Nat) (p : Nat)
    (_hp : s.getLast? = some p) (bc : (2 == p) = (4 == p))
    (hR : ∀ k : Nat, resistance (s++[k]) = f (k == p))
    (hR1 : ∀ k : Nat, k ≠ 1 → resistance (s++[k,1]) = g (k == p))
    (hmatch : resistance (s++[2,1]) = resistance (s++[2]))
    (hc : (4 == p) = (5 == p)) :
    resistance (s++[4,1]) = resistance (s++[4]) ∧
    resistance (s++[5]) = resistance (s++[4]) := by
  rw [hR1 4 (by decide), hR 4, hR 5, ← bc]
  have hm : g (2 == p) = f (2 == p) := by
    rw [←hR1 2 (by decide), ←hR 2]; exact hmatch
  exact ⟨hm, congrArg f (hc.symm.trans bc.symm)⟩

#print axioms push_new
#print axioms push_congr
#print axioms oneLabelCongr
#print axioms twoLabelCongr
#print axioms rrTwo
#print axioms appendedResistance
#print axioms appendedResistanceWithOne
#print axioms alternating_hit
#print axioms one_transition_stop
#print axioms delayed_first
#print axioms delayed_finish
#print axioms low_slope_excluded
#print axioms low_initial_excluded
#print axioms coarse_budget
#print axioms no_overlong_entry
#print axioms exact_budget
#print axioms deficit_formula
#print axioms negligible_large_e
#print axioms negligible_e_at19
#print axioms unique_minimal_profile
#print axioms first_spectrum
#print axioms classifier19_checked
#print axioms known_seed_phases
#print axioms appendPhase
end Runs82
