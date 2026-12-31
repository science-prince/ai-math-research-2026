import Init

/-! Closed finite table only for the two inverse singleton insertions from
size four. Generic tail inequalities are not part of this Lean claim. -/
namespace OptimistTail
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

def deranged (p : List Nat) : Bool :=
  (List.range p.length).all fun i => p.getD i i != i

def derangements4 : List (List Nat) :=
  ((List.range 4).flatMap fun a =>
    (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun c =>
    (List.range 4).map fun d => [a,b,c,d]).filter fun p =>
      p.eraseDups.length == 4 && deranged p

def lift (p : List Nat) (t : Nat) : List Nat :=
  let e := fun x : Nat => if x < t then x else x+1
  let q := (p.take t).map e ++ [t] ++ (p.drop t).map e
  q.drop t ++ q.take t

def fast4 (p : List Nat) : Bool :=
  (List.range 4).all fun i => p.getD i i == (p.getD 0 0+i)%4

def profile (t u : Nat) : Nat × Nat :=
  (derangements4.filter fun p => deranged (lift p t) && deranged (lift (lift p t) u)).foldl
    (fun (a,b) p => if fast4 p then (a+1,b) else (a,b+1)) (0,0)

def table : List (Nat × Nat) :=
  (List.range 4).flatMap fun t => (List.range 5).map fun u => profile (t+1) (u+1)

theorem initial_classes : (derangements4.length, (derangements4.filter fast4).length) = (9,3) := by
  decide +kernel

theorem all_two_insertions : table =
  [(1,0),(0,1),(1,0),(1,1),(0,0),
   (0,1),(0,0),(0,1),(0,0),(1,0),
   (1,0),(0,0),(0,1),(0,0),(0,1),
   (0,0),(1,1),(1,0),(0,1),(1,0)] := by
  decide +kernel

#print axioms initial_classes
#print axioms all_two_insertions
end OptimistTail
