import Init
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CubicPhaseTile

def widthMask (w : Nat) : Nat := 2^w-1

def tile (ell pattern : Nat) : Nat → Nat
  | 0 => pattern &&& widthMask ell
  | k+1 =>
     let u := tile ell pattern k
     u ||| (u <<< (ell * 2^k))

theorem tile_spec (ell pattern k j : Nat) :
    (tile ell pattern k).testBit j =
      (decide (j < ell * 2^k) && pattern.testBit (j%ell)) := by
  induction k generalizing j with
  | zero =>
      by_cases hj : j<ell
      · simp [tile,widthMask,hj,Nat.mod_eq_of_lt hj]
      · simp [tile,widthMask,hj]
  | succ k ih =>
      let f := ell*2^k
      change (tile ell pattern k ||| (tile ell pattern k <<< f)).testBit j = _
      have hc : ell*2^(k+1)=f+f := by
        change ell*2^(k+1)=ell*2^k+ell*2^k
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih j,ih (j-f),hc]
      change ((decide (j<f) && pattern.testBit (j%ell)) ||
        (decide (f≤j) && (decide (j-f<f) && pattern.testBit ((j-f)%ell)))) =
        (decide (j<f+f) && pattern.testBit (j%ell))
      by_cases hj : j<f
      · have hf := Nat.not_le_of_lt hj
        have hs := Nat.lt_of_lt_of_le hj (Nat.le_add_right f f)
        simp [hj,hf,hs]
      · have hf := Nat.le_of_not_lt hj
        have hs := Nat.sub_lt_iff_lt_add (b:=f) (c:=f) hf
        have hr : (j-f)%ell=j%ell := by
          calc
           (j-f)%ell = ((j-f)+ell*2^k)%ell :=
             (Nat.add_mul_mod_self_left _ _ _).symm
           _ = j%ell := by
             change ((j-f)+f)%ell=j%ell
             rw [Nat.sub_add_cancel hf]
        simp [hj,hf,hs,hr]

def shifted (ell pattern k J w : Nat) : Nat :=
  ((tile ell pattern k) >>> (J%ell)) &&& widthMask w

theorem shifted_spec (ell pattern k J w j : Nat) :
    (shifted ell pattern k J w).testBit j =
      ((decide (J%ell+j<ell*2^k) && pattern.testBit ((J+j)%ell)) &&
       decide (j<w)) := by
  simp only [shifted,widthMask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,tile_spec,Nat.mod_add_mod]

theorem grid_mod_period (A B J j ell : Nat) :
    (A+B*(J+j))%ell=(A+B*((J+j)%ell))%ell := by
  let M := (J+j)%ell
  let Q := (J+j)/ell
  have decomp : J+j=M+ell*Q := (Nat.mod_add_div (J+j) ell).symm
  calc
    _ = ((A+B*M)+ell*(B*Q))%ell := by
      rw [decomp,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm B ell]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem one_factor_mask (ell r k J w j : Nat)
    (root : (25+24*r)%ell=0)
    (hit : (shifted ell (2^r) k J w).testBit j=true) :
    ell ∣ (25+24*(J+j)) := by
  rw [shifted_spec] at hit
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  have hr : r=(J+j)%ell := by
    rw [Nat.testBit_two_pow] at h
    exact of_decide_eq_true h
  apply Nat.dvd_of_mod_eq_zero
  rw [grid_mod_period,←hr,root]

theorem shifted_first_word :
    shifted 5 5 2 3 16=0x5294 := by decide +kernel

#print axioms tile_spec
#print axioms shifted_spec
#print axioms grid_mod_period
#print axioms one_factor_mask
#print axioms shifted_first_word

end CubicPhaseTile


namespace CubicArithTile
open CubicPhaseTile

def arithTile (ell seed : Nat) : Nat → Nat
  | 0 => seed % 2^ell
  | k+1 => let u := arithTile ell seed k; u + 2^(ell*2^k)*u

theorem arithTile_bound (ell seed k : Nat) :
    arithTile ell seed k < 2^(ell*2^k) := by
  induction k with
  | zero =>
    change seed%2^ell < 2^(ell*2^0)
    simpa using Nat.mod_lt seed (Nat.two_pow_pos ell)
  | succ k ih =>
    let D := ell*2^k
    let u := arithTile ell seed k
    have hd : ell*2^(k+1)=D+D := by
      change ell*2^(k+1)=ell*2^k+ell*2^k
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
    change u + 2^D*u < 2^(ell*2^(k+1))
    rw [hd,Nat.pow_add]
    have h1 : u+2^D*u < 2^D+2^D*u := Nat.add_lt_add_right ih _
    have h2 : 2^D+2^D*u ≤ 2^D*2^D := by
      calc
        _ = 2^D*(u+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left (2^D) (Nat.succ_le_of_lt ih)
    exact Nat.lt_of_lt_of_le h1 h2

theorem arithTile_eq (ell seed k : Nat) :
    arithTile ell seed k = tile ell seed k := by
  induction k with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j<ell
    · simp [arithTile,tile,widthMask,h]
    · simp [arithTile,tile,widthMask,h]
  | succ k ih =>
    let D := ell*2^k
    let u := arithTile ell seed k
    change u+2^D*u = tile ell seed k ||| (tile ell seed k <<< D)
    calc
      _ = (u <<< D)+u := by rw [Nat.shiftLeft_eq,Nat.mul_comm u (2^D),Nat.add_comm u (2^D*u)]
      _ = (u <<< D) ||| u := Nat.shiftLeft_add_eq_or_of_lt (arithTile_bound ell seed k) u
      _ = _ := by rw [Nat.or_comm]; rw [show u=tile ell seed k from ih]

def shiftedArith (ell seed k J w : Nat) : Nat :=
  (arithTile ell seed k / 2^(J%ell)) % 2^w

theorem shiftedArith_eq (ell seed k J w : Nat) :
    shiftedArith ell seed k J w=shifted ell seed k J w := by
  unfold shiftedArith shifted
  rw [arithTile_eq,Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<w
  · simp [widthMask,h]
  · simp [widthMask,h]

theorem shiftedArith_spec (ell seed k J w j : Nat) :
    (shiftedArith ell seed k J w).testBit j =
      ((decide (J%ell+j<ell*2^k) && seed.testBit ((J+j)%ell)) &&
       decide (j<w)) := by rw [shiftedArith_eq,shifted_spec]

#print axioms arithTile_bound
#print axioms arithTile_eq
#print axioms shiftedArith_eq
#print axioms shiftedArith_spec
end CubicArithTile

namespace CubicArithTile
def qSeed : Nat := 0x80030000100002000001880008004000000000000000004000002000800000000000200021000000000010000200000040000840084000002000040000200000000002100010002000000000400000000002000000000001002000c0004200000010002000010000000000108010800011004008000840000800000020002000800000000000000000000000040000000008000082008400000000004000020000010002210021000400000110800080800000000840004000800000400100000000000000000000000000000100000800008020008000040000000008420042000004000020000100400000001080008000000400000000000000400100100000000020004200021000000000010001080022008008841084001000000040000200000000002100000000000000080000080410000004000000020000000400042000020000021000100000000001080108000000000080001001000000004200020000000000000000000000000000080000010040010000084000000010040000200008000002100210800000000100000800000800008400040000800200000000000040008000000000000000001000108000010000082000400000000004200420000000000200001000000000110c0018082000000804000004000000000000000004000800200021000000040010000080000000000840004200000100040000200000000002100010000000000000000002008002000000000000002000400042000000000020800100000000021000108000100000080008400100040044200020008001000000000000000000000001008002000000c00084402000000040000200100000002100210000000000108020800000000008400040000000000000008008001000000000000000080001000108000000000080400400000200080200420000000000200001000000000010800084010004000000000000004000000000000000400002000210000020040000000800200000008400840000080000400002000002000021800100000000000000010004004000802000804000000004000420200000000200001000000040110841080000002000800004000000000042000210002000000000000000100000000000000000000008000840000400100400002000000000021002100000100001000008020008000080000400008000000000000000800002000400000040080010001080000000000800080400100000042004220004000002000010000000000108020808000000000401000000000000000000000000000020002000000080001080008000004000084008400000000004020020004000000010001000200000000000000000000000001080000800200040004200000000002000010000220000108010840011000000000040010000000420002000000000000800000000100000040000800000000080000c002002000041000600080000022100210000000000100400900000020088420040000000000000000001000000000000000001000001000108000080000080000400000000004200420080000000200001004000000010800080000080000020000010004000000000000000000002000210004400000100200800220000008400840000000000400040000000000031000100002000000000010004000000000010004000000004000c200000000002000010000000000108012000000400008400040000000000420002020000000000000000020080020000000001000000080008400000000004008421000000000210021080001000010000080001100000c4000420008000000000000000000000000000000000000010401080000000000860004400000000042000200000100022000010004000001108020808000000000020008000000004001000200000000020002100080000001000408000080000080008400000000004000020000000000210001004000004000000000200000000000000000004000041004200000000002000010000200000108010800220000088000040010000000420002000000000000000000000000000802000800000000080008c002000000040000200000000002100210000000000100400800000000008400100000000000020004000001000000000001000000021008108001004001000000400000000004200420000000000200021080000080010800084000080000000000000080000020004000000000000000210004000000100000800000000008400840000040000420002000000000021000100000000010040010000000000800010004000000004000420000000800200001100000000010801080000000000800204000000000040008200000000000000000000000040000000002000002008000840000000000400002000000000021002100000100001000008000100000084000400100000040008000000000000000400000000000010001000000002000801004400080000042004200000000002000010000000000188020800000000000020000000000000000000000001000020002300000080001000008000000001084408400000200080010020000000000210001000000080020000004000004000000000000004000040004200000400002000210000200000008010800200000008000040000000000430002000002000001800000000000000000000000004000082008c001000000042000200000000002100210000000401100400800000000008400040000000000000000000020000000004000000000021000108000010020080000400000001004200420000000000200001000001000410c0008000008000000000000008000000000400000800000200421000400000010020080000000000840080
def pSeed : Nat := 0x800004
theorem old0 : shiftedArith 16835 qSeed 0 0 128 % 1000000007 = 241957396 := by decide +kernel
#print axioms old0
theorem old512 : shiftedArith 16835 qSeed 0 512 64 % 1000000007 = 766570120 := by decide +kernel
#print axioms old512
theorem old256 : shiftedArith 16835 qSeed 0 256 256 % 1000000007 = 496711506 := by decide +kernel
#print axioms old256
theorem scaleSynthetic65 : shiftedArith 65 pSeed 9 576 32768 % 1000000007 = 542496581 := by decide +kernel
#print axioms scaleSynthetic65
theorem scaleSyntheticQuad : shiftedArith 16835 qSeed 1 576 32768 % 1000000007 = 674326309 := by decide +kernel
#print axioms scaleSyntheticQuad
end CubicArithTile
