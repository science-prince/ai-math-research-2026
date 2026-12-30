import Lean.Elab.Tactic.Omega

namespace WiderTripodSingle

/-- Pure-incubator rule after a proved lower band: shift and insert at m-1
just when nothing was harvested. This machine has no outside slots. -/
def solo (m w : Nat) : Nat :=
  (w >>> 1) ||| if w.testBit 0 then 0 else (1 <<< (m-1))

def iter (m : Nat) : Nat → Nat → Nat
  | 0,w => w
  | n+1,w => iter m n (solo m w)

def birth (m t w : Nat) : Bool := !(iter m t w).testBit 0

theorem solo_repeat_mask (m w : Nat) (h : w<2^m) :
    ∀ q≥m, w.testBit q = false :=
  fun q hq => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hq))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem solo16 : iter 64 128 0xc883000000040b27 = 0xc883000000040b27 ∧
    birth 64 0 0xc883000000040b27 ≠ birth 64 64 0xc883000000040b27 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem solo17 : iter 68 136 0x100008032e25b3b = 0x100008032e25b3b ∧
    birth 68 0 0x100008032e25b3b ≠ birth 68 68 0x100008032e25b3b ∧
    birth 68 5 0x100008032e25b3b ≠ birth 68 13 0x100008032e25b3b := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem solo18 : iter 72 144 0xaf13764fffe8547975 = 0xaf13764fffe8547975 ∧
    birth 72 0 0xaf13764fffe8547975 ≠ birth 72 72 0xaf13764fffe8547975 ∧
    birth 72 0 0xaf13764fffe8547975 ≠ birth 72 48 0xaf13764fffe8547975 := by decide +kernel

end WiderTripodSingle

#print axioms WiderTripodSingle.solo_repeat_mask
#print axioms WiderTripodSingle.solo16
#print axioms WiderTripodSingle.solo17
#print axioms WiderTripodSingle.solo18
