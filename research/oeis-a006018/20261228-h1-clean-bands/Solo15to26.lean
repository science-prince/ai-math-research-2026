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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo15 : 0x882000010378505 < 2^(60:Nat) ∧
    iter 60 120 0x882000010378505 = 0x882000010378505 ∧
    birth 60 0 0x882000010378505 ≠ birth 60 60 0x882000010378505 ∧
    birth 60 0 0x882000010378505 ≠ birth 60 40 0x882000010378505 ∧
    birth 60 0 0x882000010378505 ≠ birth 60 24 0x882000010378505 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo16 : 0xc883000000040b27 < 2^(64:Nat) ∧
    iter 64 128 0xc883000000040b27 = 0xc883000000040b27 ∧
    birth 64 0 0xc883000000040b27 ≠ birth 64 64 0xc883000000040b27 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo17 : 0x100008032e25b3b < 2^(68:Nat) ∧
    iter 68 136 0x100008032e25b3b = 0x100008032e25b3b ∧
    birth 68 0 0x100008032e25b3b ≠ birth 68 68 0x100008032e25b3b ∧
    birth 68 5 0x100008032e25b3b ≠ birth 68 13 0x100008032e25b3b := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo18 : 0xec89b00017ab868aaf < 2^(72:Nat) ∧
    iter 72 144 0xec89b00017ab868aaf = 0xec89b00017ab868aaf ∧
    birth 72 0 0xec89b00017ab868aaf ≠ birth 72 72 0xec89b00017ab868aaf ∧
    birth 72 0 0xec89b00017ab868aaf ≠ birth 72 48 0xec89b00017ab868aaf := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo19 : 0x30043b4ca8b1a767f7 < 2^(76:Nat) ∧
    iter 76 152 0x30043b4ca8b1a767f7 = 0x30043b4ca8b1a767f7 ∧
    birth 76 0 0x30043b4ca8b1a767f7 ≠ birth 76 76 0x30043b4ca8b1a767f7 ∧
    birth 76 4 0x30043b4ca8b1a767f7 ≠ birth 76 12 0x30043b4ca8b1a767f7 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo20 : 0x1dcb80cae9bef < 2^(80:Nat) ∧
    iter 80 160 0x1dcb80cae9bef = 0x1dcb80cae9bef ∧
    birth 80 0 0x1dcb80cae9bef ≠ birth 80 80 0x1dcb80cae9bef ∧
    birth 80 0 0x1dcb80cae9bef ≠ birth 80 32 0x1dcb80cae9bef := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo21 : 0xffedb59fa888410000004 < 2^(84:Nat) ∧
    iter 84 168 0xffedb59fa888410000004 = 0xffedb59fa888410000004 ∧
    birth 84 0 0xffedb59fa888410000004 ≠ birth 84 84 0xffedb59fa888410000004 ∧
    birth 84 0 0xffedb59fa888410000004 ≠ birth 84 56 0xffedb59fa888410000004 ∧
    birth 84 2 0xffedb59fa888410000004 ≠ birth 84 26 0xffedb59fa888410000004 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo22 : 0x865106a2c57b9b7 < 2^(88:Nat) ∧
    iter 88 176 0x865106a2c57b9b7 = 0x865106a2c57b9b7 ∧
    birth 88 0 0x865106a2c57b9b7 ≠ birth 88 88 0x865106a2c57b9b7 ∧
    birth 88 5 0x865106a2c57b9b7 ≠ birth 88 21 0x865106a2c57b9b7 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo23 : 0xdf4909bc490004000000046 < 2^(92:Nat) ∧
    iter 92 184 0xdf4909bc490004000000046 = 0xdf4909bc490004000000046 ∧
    birth 92 0 0xdf4909bc490004000000046 ≠ birth 92 92 0xdf4909bc490004000000046 ∧
    birth 92 1 0xdf4909bc490004000000046 ≠ birth 92 9 0xdf4909bc490004000000046 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo24 : 0xffffffe17d934b7ea2244914 < 2^(96:Nat) ∧
    iter 96 192 0xffffffe17d934b7ea2244914 = 0xffffffe17d934b7ea2244914 ∧
    birth 96 0 0xffffffe17d934b7ea2244914 ≠ birth 96 96 0xffffffe17d934b7ea2244914 ∧
    birth 96 0 0xffffffe17d934b7ea2244914 ≠ birth 96 64 0xffffffe17d934b7ea2244914 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo25 : 0xf258a0000000000000302fc7e < 2^(100:Nat) ∧
    iter 100 200 0xf258a0000000000000302fc7e = 0xf258a0000000000000302fc7e ∧
    birth 100 0 0xf258a0000000000000302fc7e ≠ birth 100 100 0xf258a0000000000000302fc7e ∧
    birth 100 1 0xf258a0000000000000302fc7e ≠ birth 100 41 0xf258a0000000000000302fc7e := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem exactSolo26 : 0x4ac81cbfffffffffffffff5e8a < 2^(104:Nat) ∧
    iter 104 208 0x4ac81cbfffffffffffffff5e8a = 0x4ac81cbfffffffffffffff5e8a ∧
    birth 104 0 0x4ac81cbfffffffffffffff5e8a ≠ birth 104 104 0x4ac81cbfffffffffffffff5e8a ∧
    birth 104 0 0x4ac81cbfffffffffffffff5e8a ≠ birth 104 16 0x4ac81cbfffffffffffffff5e8a := by decide +kernel

end WiderTripodSingle

#print axioms WiderTripodSingle.exactSolo15
#print axioms WiderTripodSingle.exactSolo16
#print axioms WiderTripodSingle.exactSolo17
#print axioms WiderTripodSingle.exactSolo18
#print axioms WiderTripodSingle.exactSolo19
#print axioms WiderTripodSingle.exactSolo20
#print axioms WiderTripodSingle.exactSolo21
#print axioms WiderTripodSingle.exactSolo22
#print axioms WiderTripodSingle.exactSolo23
#print axioms WiderTripodSingle.exactSolo24
#print axioms WiderTripodSingle.exactSolo25
#print axioms WiderTripodSingle.exactSolo26
