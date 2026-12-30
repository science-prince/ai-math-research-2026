import Lean.Elab.Tactic.Omega

namespace WiderTripodBand

def firstZero : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => if w.testBit 0 then firstZero n (w >>> 1) + 1 else 0

theorem firstZero_spec (fuel w : Nat) (h : ∃ i, i < fuel ∧ w.testBit i = false) :
    firstZero fuel w < fuel ∧ w.testBit (firstZero fuel w) = false ∧
      ∀ i < firstZero fuel w, w.testBit i = true := by
  induction fuel generalizing w with
  | zero =>
    obtain ⟨i, hi, _⟩ := h
    omega
  | succ n ih =>
    cases hb : w.testBit 0 with
    | false =>
      simp [firstZero, hb]
    | true =>
      obtain ⟨i, hi, hbit⟩ := h
      have ip : i ≠ 0 := by intro hz; simp [hz, hb] at hbit
      have hz : (w >>> 1).testBit (i-1) = false := by
        rw [Nat.testBit_shiftRight, show 1+(i-1)=i by omega, hbit]
      obtain ⟨hl, he, ht⟩ := ih (w >>> 1) ⟨i-1, by omega, hz⟩
      rw [firstZero, hb, if_pos rfl]
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.testBit_shiftRight, Nat.add_comm] at he
        exact he
      · intro t ht'
        by_cases t0 : t = 0
        · simpa [t0] using hb
        · have q := ht (t-1) (by omega)
          rw [Nat.testBit_shiftRight, show 1+(t-1)=t by omega] at q
          exact q

-- One column of the reflected matching process, omitting row zero.
-- The input masks record forward endpoints reserved by earlier origins;
-- all masks and the block mask use the current column as origin.
def stepRows (h : Nat) : List Nat → Nat → List Nat × Bool
  | [], _ => ([], true)
  | w::ws, block =>
    if w.testBit 0 then
      let (tail, ok) := stepRows h ws block
      (w >>> 1 :: tail, ok)
    else
      let d := firstZero 64 (w ||| block)
      let b := 1 <<< d
      let (tail, ok) := stepRows h ws (block ||| b)
      ((w ||| b) >>> 1 :: tail, decide (d ≤ h) && ok)

def step (h j : Nat) (s : List Nat) : List Nat × Bool :=
  stepRows h s (if j = 2 then 0 else 1)

def advance (h : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, w => w
  | n+1, j, w => advance h n (j+1) (step h j w).1

def good (h : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, j, w => (step h j w).2 && good h n (j+1) (step h j w).1

theorem advance_concat (h n m j : Nat) (w : List Nat) :
    advance h (n+m) j w = advance h m (j+n) (advance h n j w) := by
  induction n generalizing j w with
  | zero => simp [advance]
  | succ n ih =>
    rw [Nat.succ_add, advance, advance, ih]
    rw [show j+1+n=j+(n+1) by omega]

theorem stepRows_state_independent (h a : Nat) (ws : List Nat) (b : Nat) :
    (stepRows h ws b).1 = (stepRows a ws b).1 := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    unfold stepRows
    split <;> simp only [ih]

def genesis (n : Nat) : List Nat :=
  (List.range n).map fun i => if i=1 then 0 else 2^i

end WiderTripodBand

#print axioms WiderTripodBand.firstZero_spec
#print axioms WiderTripodBand.advance_concat
#print axioms WiderTripodBand.stepRows_state_independent

namespace WiderTripodBand.Cycle

def anchor : List Nat := [8,7,21,8,11,62,52,1]

def Q (s : List Nat) : List Nat := (stepRows 7 s 15).1

def iterate : Nat → List Nat → List Nat
  | 0, s => s
  | n+1, s => iterate n (Q s)

def pop8 (w : Nat) : Nat :=
  (List.range 8).countP (fun d => w.testBit d)

def synchronized (s : List Nat) : Bool :=
  s.all (fun w => decide (w < 256) && decide (pop8 w % 2 = pop8 (s.headD 0) % 2))

def check : Nat → List Nat → Nat × Bool
  | 0, _ => (0,true)
  | n+1, s =>
    let (bad,good) := check n (Q s)
    (bad + if (stepRows 7 s 15).2 then 0 else 1, synchronized s && good)

theorem iterate_add (a b : Nat) (s : List Nat) :
    iterate (a+b) s = iterate b (iterate a s) := by
  induction a generalizing s with
  | zero => simp [iterate]
  | succ a ih =>
    rw [Nat.succ_add, iterate, iterate, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_cycle : iterate 336 anchor = anchor := by decide +kernel

theorem outside_at_one : (stepRows 7 (iterate 1 anchor) 15).2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem synchronized_84 : check 336 anchor = (84, true) := by decide +kernel

theorem infinitely_often_outside (k : Nat) :
    (stepRows 7 (iterate (336*k+1) anchor) 15).2 = false := by
  have cycles : iterate (336*k) anchor = anchor := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, iterate_add, ih, exact_cycle]
  rw [iterate_add, cycles, outside_at_one]

end WiderTripodBand.Cycle

#print axioms WiderTripodBand.Cycle.exact_cycle
#print axioms WiderTripodBand.Cycle.synchronized_84
#print axioms WiderTripodBand.Cycle.infinitely_often_outside
