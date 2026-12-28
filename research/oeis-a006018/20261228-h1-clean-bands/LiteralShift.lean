import Lean.Elab.Tactic.Omega

namespace WiderShiftFirst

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


/-- Shift and harvest first, then choose the leftmost empty shifted column
which is not among the first four and was not chosen in an earlier row. -/
def shifted : List Nat → Nat → List Nat
  | [],_ => []
  | w::ws,b =>
    let w' := w >>> 1
    if w.testBit 0 then
      w' :: shifted ws b
    else
      let g := firstZero 64 (w' ||| b)
      let p := 1 <<< g
      (w' ||| p) :: shifted ws (b ||| p)

def orb : Nat → List Nat → List Nat
  | 0,s => s
  | n+1,s => orb n (shifted s 15)

theorem orb_add (a b : Nat) (s : List Nat) : orb (a+b) s = orb b (orb a s) := by
  induction a generalizing s with
  | zero => simp [orb]
  | succ n ih => rw [Nat.succ_add,orb,orb,ih]

def at0 : List Nat := [7,28,32,25,2,127,121,7]
def at1 : List Nat := [7,28,32,25,62,67,134,253]
def at2 : List Nat := [7,28,32,25,2,127,121,388]
def at3 : List Nat := [7,28,32,25,62,67,134,25]
def at4 : List Nat := [7,28,32,25,2,127,121,182]
def at5 : List Nat := [7,28,32,25,62,67,134,112]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift0 : orb 120 at0 = at1 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift1 : orb 120 at1 = at2 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift2 : orb 120 at2 = at3 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift3 : orb 120 at3 = at4 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift4 : orb 120 at4 = at5 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem shift5 : orb 120 at5 = at0 := by decide +kernel

private theorem begin0 : orb 0 at0 = at0 := rfl
private theorem begin1 : orb 120 at0=at1 :=
  (orb_add 0 120 at0).trans (by rw [begin0,shift0])
private theorem begin2 : orb 240 at0=at2 :=
  (orb_add 120 120 at0).trans (by rw [begin1,shift1])
private theorem begin3 : orb 360 at0=at3 :=
  (orb_add 240 120 at0).trans (by rw [begin2,shift2])
private theorem begin4 : orb 480 at0=at4 :=
  (orb_add 360 120 at0).trans (by rw [begin3,shift3])
private theorem begin5 : orb 600 at0=at5 :=
  (orb_add 480 120 at0).trans (by rw [begin4,shift4])
private theorem begin6 : orb 720 at0=at0 :=
  (orb_add 600 120 at0).trans (by rw [begin5,shift5])

theorem exact_return : orb 720 at0 = at0 := begin6

theorem bit_eight_at_phase8 : ((orb 8 at0).getLastD 0).testBit 8 = true := by decide +kernel

theorem bit_eight_recurs (k : Nat) : ((orb (720*k+8) at0).getLastD 0).testBit 8 = true := by
  have e : orb (720*k) at0 = at0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,orb_add,ih,exact_return]
  rw [orb_add,e,bit_eight_at_phase8]

end WiderShiftFirst

#print axioms WiderShiftFirst.exact_return
#print axioms WiderShiftFirst.bit_eight_at_phase8
#print axioms WiderShiftFirst.bit_eight_recurs
