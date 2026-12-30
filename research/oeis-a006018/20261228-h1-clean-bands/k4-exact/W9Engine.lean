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

namespace WiderTripodBand

def accel (w : Nat) : Nat :=
  let d := Nat.log2 ((w+1) &&& ((w+1) ^^^ w))
  if d<64 ∧ w.testBit d=false ∧ (w &&& (2^d-1)) = 2^d-1 then d else firstZero 64 w

theorem accel_eq (w : Nat) : accel w = firstZero 64 w := by
  unfold accel
  let d := Nat.log2 ((w+1) &&& ((w+1) ^^^ w))
  change (if d<64 ∧ w.testBit d=false ∧ (w &&& (2^d-1)) = 2^d-1 then d else firstZero 64 w) = _
  split
  · rename_i h
    obtain ⟨hf, hzero,hall⟩ := h
    obtain ⟨_, gzero, gall⟩ := firstZero_spec 64 w ⟨d,hf,hzero⟩
    have hlow (i : Nat) (hi : i<d) : w.testBit i = true := by
      have z : (2^d-1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, hi]
      rw [← hall, Nat.testBit_and] at z
      exact (Bool.and_eq_true_iff.1 z).1
    have a : ¬ d < firstZero 64 w := by
      intro h
      have e := gall d h
      rw [hzero] at e
      cases e
    have b : ¬ firstZero 64 w < d := by
      intro h
      have e := hlow _ h
      rw [gzero] at e
      cases e
    omega
  · rfl

def stepRowsFast (h : Nat) : List Nat → Nat → List Nat × Bool
  | [], _ => ([], true)
  | w::ws, block =>
    if w.testBit 0 then
      let (tail, ok) := stepRowsFast h ws block
      (w >>> 1 :: tail, ok)
    else
      let d := accel (w ||| block)
      let b := 1 <<< d
      let (tail, ok) := stepRowsFast h ws (block ||| b)
      ((w ||| b) >>> 1 :: tail, decide (d ≤ h) && ok)

theorem stepRowsFast_eq (h : Nat) (w : List Nat) (b : Nat) :
    stepRowsFast h w b = stepRows h w b := by
  induction w generalizing b with
  | nil => rfl
  | cons s ss ih =>
    unfold stepRowsFast stepRows
    simp only [accel_eq, ih]

def stepFast (h j : Nat) (s : List Nat) : List Nat × Bool :=
  stepRowsFast h s (if j = 2 then 0 else 1)

def fastAdvance (h : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, w => w
  | n+1, j, w => fastAdvance h n (j+1) (stepFast h j w).1

def fastGood (h : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, j, w => (stepFast h j w).2 && fastGood h n (j+1) (stepFast h j w).1

theorem fastAdvance_eq (h n j : Nat) (w : List Nat) :
    fastAdvance h n j w = advance h n j w := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih => simp only [fastAdvance, advance, ih, stepFast, stepRowsFast_eq, step]

theorem fastGood_eq (h n j : Nat) (w : List Nat) :
    fastGood h n j w = good h n j w := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih => simp only [fastGood, good, ih, stepFast, stepRowsFast_eq, step]

theorem fastAdvance_concat (h n m j : Nat) (w : List Nat) :
    fastAdvance h (n+m) j w = fastAdvance h m (j+n) (fastAdvance h n j w) := by
  simp only [fastAdvance_eq, advance_concat]

end WiderTripodBand

#print axioms WiderTripodBand.accel_eq
#print axioms WiderTripodBand.fastAdvance_eq
#print axioms WiderTripodBand.fastGood_eq

