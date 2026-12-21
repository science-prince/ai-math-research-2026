import Std

namespace Erdős583BoundaryGrowth

def zig (r j : Int) : Int :=
  if j % 2 = 0 then r + j/2 else r - (j+1)/2

theorem newLeftPrefix (x : Int) :
    (List.range 3).map (fun j => zig x (Int.ofNat j)) = [x, x-1, x+1] := by
  change [zig x 0, zig x 1, zig x 2] = _
  simp [zig]

theorem translatedStep (x t j : Int) : zig (x+t) j = t + zig x j := by
  unfold zig
  split <;> omega

theorem leftOnlyFreshEdges (x a b : Int) (ha : x ≤ a) (hb : x ≤ b) :
    ¬ (a = x-1 ∨ b = x-1) := by omega

theorem twoOverlapUnique (a b p q : Int) (hpq : p < q)
    (hx : p ≤ a ∧ q ≤ b) (hy : a ≤ p ∧ a ≤ q) (hab : b = a+1) :
    p = a ∧ q = b := by omega

theorem oppositePrefixes (N lp rp : Nat)
    (hl : 1 ≤ lp) (hl' : lp ≤ N) (hr' : rp ≤ N)
    (h : ¬ ∃ i, i+1 < lp ∧ N-rp ≤ i ∧ i+1 < N) :
    lp-1 ≤ N-rp := by
  apply Classical.byContradiction
  intro hcontra
  apply h
  refine ⟨N-rp, ?_, ?_, ?_⟩ <;> omega

def leftArcs : Nat → Nat × Nat
  | 0 => (2,2)
  | n+1 => let (a,b) := leftArcs n; (b+1,a)

theorem leftArcsClosed (n : Nat) :
    leftArcs n = (2+(n+1)/2, 2+n/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [leftArcs, ih, Prod.mk.injEq]
    exact ⟨by omega, True.intro⟩

theorem antipodalArithmetic (n : Nat) :
    let (a,b) := leftArcs n
    a+b = n+4 ∧ min a b = (n+4)/2 := by
  rw [leftArcsClosed]
  dsimp only
  rw [Nat.min_eq_right (by omega)]
  omega

def sumSpan : List Nat → Nat
  | [] => 0
  | j::js => (j+1) + sumSpan js

theorem sumSpanEq (js : List Nat) :
    sumSpan js = js.length + js.sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [sumSpan,ih, Nat.add_assoc, Nat.add_comm,Nat.add_left_comm]

theorem distribute (k t : Nat) (lo : k ≤ t) (hi : t ≤ 5*k) :
    ∃ js : List Nat, js.length = k ∧
      (∀ j ∈ js, 1 ≤ j ∧ j ≤ 5) ∧ js.sum = t := by
  induction k generalizing t with
  | zero =>
    have ht : t=0 := by omega
    subst t
    exact ⟨[], by simp⟩
  | succ k ih =>
    let j := min 5 (t-k)
    have hj1 : 1 ≤ j := by unfold j; omega
    have hj5 : j ≤ 5 := by unfold j; omega
    have hrest : k ≤ t-j ∧ t-j ≤ 5*k := by unfold j; omega
    have hjt : j ≤ t := by unfold j; omega
    obtain ⟨js,hlen,hbounds,hsum⟩ := ih (t-j) hrest.1 hrest.2
    refine ⟨j::js, by simp [hlen], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h | h 
      · subst x
        exact ⟨hj1,hj5⟩
      · exact hbounds x h
    · simp only [List.sum_cons, hsum]
      omega

theorem primarySpan (n d : Nat) (hd : 2 ≤ d)
    (lo : 2*d ≤ n) (hi : n ≤ 6*d-8) :
    ∃ js : List Nat, js.length = d-2 ∧
      (∀ j ∈ js, 1 ≤ j ∧ j ≤ 5) ∧ sumSpan js = n-4 := by
  obtain ⟨js, ha, hb, hc⟩ :
      ∃ js : List Nat, js.length = d-2 ∧ (∀ j ∈ js, 1 ≤ j ∧ j ≤ 5) ∧
      js.sum = n-d-2 :=
    distribute (d-2) (n-d-2) (by omega) (by omega)
  refine ⟨js,ha,hb,?_⟩
  rw [sumSpanEq, ha, hc]
  omega

theorem extendedSpan (n d : Nat) (hd : 3 ≤ d)
    (lo : 2*d ≤ n) (hi : n ≤ 6*d-2) :
    ∃ w p : Nat, (w=0 ∨ w=2 ∨ w=6) ∧
      p+w=n ∧ 2*d ≤ p ∧ p ≤ 6*d-8 := by
  if h : n ≤ 6*d-8 then
    exact ⟨0,n,Or.inl rfl,by omega,lo,h⟩
  else if h2 : 2*d ≤ n-2 ∧ n-2 ≤ 6*d-8 then
    exact ⟨2,n-2,Or.inr (Or.inl rfl),by omega,h2.1,h2.2⟩
  else
    exact ⟨6,n-6,Or.inr (Or.inr rfl),by omega,by omega,by omega⟩

theorem preservingArcUpdate (a b j : Nat) (h : a ≤ b) (hj : 1 ≤ j) :
    min (a+1) (b+j) = a+1 := by omega

theorem asymmetricArcUpdate (a b h : Nat) (hab : a ≤ b) :
    min (b+h) a = a := by omega

def clip (n r : Nat) : List Nat :=
  (List.range (min (2*r) (2*(n-r)-1)+1)).map
    (fun j => if j%2=0 then r+j/2 else r-(j+1)/2)

def edge (n : Nat) (e : Nat × Nat) : Nat :=
  min e.1 e.2*n + max e.1 e.2

def es (n : Nat) (p : List Nat) : List Nat := (p.zip p.tail).map (edge n)
def nd (v : List Nat) : Bool := v.eraseDups.length == v.length
abbrev Repairs := List (Nat × List Nat)
abbrev Atom := Int × List Nat × Repairs

def validInventory (n : Nat) (F : List Nat) (Q : Repairs) : Bool := Id.run do
  let get := fun r : Nat => ((Q.find? (fun t => t.1 == r)).map Prod.snd).getD [(clip n r).getLastD 0]
  let roots := (List.range n).tail
  let old := roots.flatMap (fun r => es n (clip n r))
  let new := roots.flatMap (fun r => es n (get r))
  let all := (List.range n).flatMap (fun x =>
    (List.range n).filterMap (fun y =>
      if x < y then some (edge n (x,y)) else none))
  return nd (Q.map Prod.fst) && Q.all (fun t => 0 < t.1 && t.1 < n) &&
    roots.all (fun r =>
      (get r).getLast? == (clip n r).getLast? &&
      nd (get r) && (get r).all (clip n r).contains) &&
    nd old && old.length == all.length && all.all old.contains &&
    nd (new ++ F) && (new ++ F).length == all.length && all.all (new ++ F).contains

def validAtom (c : Atom) : Bool := Id.run do
  let (k,P,Q) := c
  let n := P.length
  let high := n-1
  let mid := n-2
  return P.head? == some 0 && P.getLast? == some 1 &&
    nd P && P.all (· < n) &&
    (if k > 0 then n == k.toNat+3 && P.take 3 == [0,mid,high]
     else n == (-k).toNat+2 && P.take 3 == [0,high,mid]) &&
    validInventory n (es n P) Q

def atoms : List Atom := [
  (1,[0,2,3,1],[(1,[0,1,2]),(2,[3,0])]),
  (2,[0,3,4,2,1],[(1,[0,2]),(2,[2,3,1,0,4]),(3,[4,1])]),
  (3,[0,4,5,2,3,1],[(1,[0,2]),(2,[3,0,1,4]),(3,[2,1,5,0]),(4,[5,3,4,2])]),
  (4,[0,5,6,2,3,4,1],[(1,[0,2]),(2,[2,1,3,0,4]),(3,[4,5,1,0,6]),(4,[3,5,2,4,6,1]),(5,[6,3])]),
  (5,[0,6,7,2,3,4,5,1],[(1,[0,1,2]),(2,[2,0,3,1,4]),(3,[3,5,0,4,2,6]),(4,[4,6,1,7,0]),(5,[7,3,6,5,2]),(6,[5,7,4])]),
  (-2,[0,3,2,1],[(1,[0,2]),(2,[3,1,0])]),
  (-6,[0,7,6,2,3,4,5,1],[(1,[0,1,2]),(2,[3,0,4]),(3,[4,1,3,5,2,0,6]),
    (4,[2,4,6,1,7,5,0]),(5,[5,6,3,7,2]),(6,[7,4])])
]

theorem seedInventory :
    validInventory 4 (es 4 [0,1,3,2,0]) [(1,[1,2]),(2,[3,0])] = true := by decide

theorem allRightAtoms : atoms.all validAtom = true := by decide

#print axioms newLeftPrefix
#print axioms translatedStep
#print axioms leftOnlyFreshEdges
#print axioms twoOverlapUnique
#print axioms oppositePrefixes
#print axioms leftArcsClosed
#print axioms antipodalArithmetic
#print axioms sumSpanEq
#print axioms distribute
#print axioms primarySpan
#print axioms extendedSpan
#print axioms preservingArcUpdate
#print axioms asymmetricArcUpdate
#print axioms seedInventory
#print axioms allRightAtoms

end Erdős583BoundaryGrowth
