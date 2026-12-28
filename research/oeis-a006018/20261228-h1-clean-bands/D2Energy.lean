
import Lean

namespace WiderD2Energy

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

def turn (fuel w b : Nat) : Nat :=
  if w.testBit 0 then w >>> 1
  else (w ||| (1 <<< firstZero fuel (w ||| b))) >>> 1

theorem shift_lt (w k : Nat) (h : w < 2^(k+1)) : (w>>>1) < 2^k := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_one]
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa only [Nat.pow_succ] using h)

theorem step_cap (fuel w b k : Nat) (kf : k<fuel) (ww : w<2^k) (bb : b<2^k) :
    turn fuel w b < 2^k := by
  have z : (w ||| b).testBit k=false := Nat.testBit_lt_two_pow (Nat.or_lt_two_pow ww bb)
  have hs := firstZero_spec fuel (w ||| b) ⟨k,kf,z⟩
  have gap : firstZero fuel (w ||| b) ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have e := hs.2.2 k h
    rw [z] at e
    contradiction
  have w2 : w < 2^(k+1) := Nat.lt_trans ww (Nat.pow_lt_pow_right (by decide) (by omega))
  have g2 : 1 <<< firstZero fuel (w ||| b) < 2^(k+1) := by
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    apply Nat.pow_lt_pow_right (by decide)
    omega
  unfold turn
  split
  · exact shift_lt w k w2
  · exact shift_lt _ k (Nat.or_lt_two_pow w2 g2)

theorem birth_never_removes (fuel w b i : Nat) (h : w.testBit (i+1)=true) :
    (turn fuel w b).testBit i=true := by
  unfold turn
  split
  · rw [Nat.testBit_shiftRight,Nat.add_comm,h]
  · rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.add_comm,h]
    rfl

def run (fuel : Nat) (B : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,_,w => w
  | n+1,j,w => run fuel B n (j+1) (turn fuel w (B j))

theorem run_concat (fuel : Nat) (B : Nat → Nat) (a n j w : Nat) :
    run fuel B (a+n) j w = run fuel B n (j+a) (run fuel B a j w) := by
  induction a generalizing j w with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add,run,run,ih,show j+1+k=j+(k+1) by omega]

theorem run_caps (fuel K n j w : Nat) (B : Nat → Nat)
    (kf : K<fuel) (hB : ∀ j,B j < 2^K) (hw : w<2^K) :
    run fuel B n j w < 2^K := by
  induction n generalizing j w with
  | zero => exact hw
  | succ n ih => exact ih (j+1) _ (step_cap fuel w (B j) K kf hw (hB j))

theorem run_preserves (fuel n j w d : Nat) (B : Nat → Nat)
    (h : w.testBit (d+n)=true) : (run fuel B n j w).testBit d=true := by
  induction n generalizing j w with
  | zero => exact h
  | succ n ih => exact ih (j+1) _ (birth_never_removes fuel w (B j) (d+n) h)

theorem one_level (fuel K j w : Nat) (B : Nat → Nat)
    (kf : K+1<fuel) (hB : ∀ j,B j<2^K) (hw : w<2^(K+1)) :
    ∃ t≤K+1, run fuel B t j w < 2^K := by
  by_cases e : w<2^K
  · exact ⟨0,by omega,e⟩
  · have b0 : w.testBit K = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hw
    have beyond : ∀ i,B i<2^(K+1) :=
      fun i => Nat.lt_trans (hB i) (Nat.pow_lt_pow_right (by decide) (by omega))
    have hh := run_caps fuel (K+1) K j w B kf beyond hw
    have bz := run_preserves fuel K j w 0 B (by simpa only [Nat.zero_add] using b0)
    refine ⟨K+1, by omega, ?_⟩
    rw [run_concat fuel B K 1 j w]
    change turn fuel (run fuel B K j w) (B (j+K)) < 2^K
    unfold turn
    rw [if_pos bz]
    exact shift_lt _ _ hh

theorem eventual_cap (fuel K e j w : Nat) (B : Nat → Nat)
    (kf : K+e<fuel) (hB : ∀ j,B j<2^K) (hw : w<2^(K+e)) :
    ∃ t, ∀ n≥t, run fuel B n j w < 2^K := by
  induction e generalizing j w with
  | zero =>
    refine ⟨0,?_⟩
    intro n _
    exact run_caps fuel K n j w B (by omega) hB hw
  | succ e ih =>
    have b : ∀ j,B j<2^(K+e) :=
      fun j => Nat.lt_of_lt_of_le (hB j) (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨t,_,h⟩ := one_level fuel (K+e) j w B (by omega) b hw
    obtain ⟨u,H⟩ := ih (j+t) (run fuel B t j w) (by omega) h
    refine ⟨t+u,?_⟩
    intro n hn
    have s := H (n-t) (by omega)
    rwa [← run_concat,show t+(n-t)=n by omega] at s

end WiderD2Energy

#print axioms WiderD2Energy.step_cap
#print axioms WiderD2Energy.one_level
#print axioms WiderD2Energy.eventual_cap
