import Lean

namespace WiderFiveFamily

def holes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => if w.testBit 0 then holes n (w >>> 1)+1 else 0

theorem holes_spec (fuel w : Nat) (h : ∃ j, j<fuel ∧ w.testBit j=false) :
    holes fuel w < fuel ∧ w.testBit (holes fuel w)=false ∧
    ∀ j<holes fuel w, w.testBit j=true := by
  induction fuel generalizing w with
  | zero => obtain ⟨j,hj,_⟩ := h; omega
  | succ n ih =>
    cases e : w.testBit 0
    · simp [holes,e]
    · obtain ⟨j,hj,hb⟩ := h
      have hp : j≠0 := by intro q; subst j; rw [e] at hb; contradiction
      have q := ih (w >>> 1) ⟨j-1,by omega, by
        rw [Nat.testBit_shiftRight,show 1+(j-1)=j by omega]
        exact hb⟩
      rw [holes,e,if_pos rfl]
      refine ⟨by omega, ?_,?_⟩
      · rw [Nat.testBit_shiftRight,Nat.add_comm] at q
        exact q.2.1
      · intro i hi
        by_cases hz : i=0
        · simpa only [hz] using e
        · have hh := q.2.2 (i-1) (by omega)
          rw [Nat.testBit_shiftRight,show 1+(i-1)=i by omega] at hh
          exact hh

def column (fuel : Nat) : List Nat → Nat → List Nat × List Nat
  | [],_ => ([],[])
  | w::ws,b =>
      if w.testBit 0 then
        let t := column fuel ws b
        ((w >>> 1)::t.1,0::t.2)
      else
        let gap := holes fuel (w ||| b)
        let bit := 1 <<< gap
        let t := column fuel ws (b ||| bit)
        (((w|||bit)>>>1)::t.1,gap::t.2)

def state (m : Nat) : Nat → List Nat → List Nat
  | 0,ws => ws
  | n+1,ws => state m n (column (2*m+6) ws (2^m-1)).1

def trace (m : Nat) : Nat → List Nat → List (List Nat × List Nat)
  | 0, _ => []
  | n+1,ws =>
      let out := column (2*m+6) ws (2^m-1)
      (ws,out.2)::trace m n out.1

def pop : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,w => (if w.testBit 0 then 1 else 0) + pop n (w>>>1)

def seed : List Nat := [0,255,170,340,0]
def phases : List (List Nat × List Nat) := trace 8 80 seed

def good (s : List Nat × List Nat) (i : Nat) : Bool :=
  let ws := s.1
  let gap := s.2
  (ws.all (fun w => decide (w<2^11) && (pop 11 w%2 == i%2))) &&
    decide (gap[0]! ≤ 8) && decide (gap[1]! ≤ 8) &&
    decide (gap[2]! ≤ 9) && decide (gap[3]! ≤ 10) &&
    (if i%20=0 then gap[4]! == 11 else decide (gap[4]! ≤ 10))

theorem cycle : state 8 80 seed=seed := by decide

theorem checked_phases : (List.range 80).all (fun i => good phases[i]! i) = true := by decide

theorem zero_excess : (column 22 seed 255).2 = [8,0,9,10,11] := by decide

theorem concatenate (m a n : Nat) (w : List Nat) :
    state m (a+n) w = state m n (state m a w) := by
  induction a generalizing w with
  | zero => simp [state]
  | succ a ih => rw [Nat.succ_add,state,state,ih]

theorem state_returns (k : Nat) : state 8 (80*k) seed=seed := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,concatenate,ih,cycle]

theorem indefinite_fifth_overflow (k : Nat) :
    (column 22 (state 8 (80*k) seed) 255).2[4]! = 11 := by
  rw [state_returns,zero_excess]
  rfl

end WiderFiveFamily

#print axioms WiderFiveFamily.holes_spec
#print axioms WiderFiveFamily.cycle
#print axioms WiderFiveFamily.checked_phases
#print axioms WiderFiveFamily.zero_excess
#print axioms WiderFiveFamily.indefinite_fifth_overflow
