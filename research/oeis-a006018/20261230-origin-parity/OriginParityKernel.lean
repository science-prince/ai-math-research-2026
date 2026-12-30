import Lean

namespace WiderOriginParity

/-- At the cut, even/odd internal pairs contribute twice to their own
class, mixed internal pairs once to both, and cross-parity open edges
contribute to the earlier class opposite their pending endpoint. -/
theorem even_cut_balance (n E O mix pendingEven pendingOdd : Int)
    (evenClass : n = 2*E + mix + pendingOdd)
    (oddClass : n = 2*O + mix + pendingEven) :
    2*(E-O) = pendingEven-pendingOdd := by omega

theorem cut_balance (nE nO E O mix pendingEven pendingOdd : Int)
    (evenClass : nE = 2*E + mix + pendingOdd)
    (oddClass : nO = 2*O + mix + pendingEven) :
    2*(E-O) = (nE-nO) + (pendingEven-pendingOdd) := by omega

/-- Signed window blocks have sums C,C-1,C,C-1,...; an odd number
2*r+1 of such blocks has total (2*r+1)*C-r. -/
def oddBlockSum (C : Int) : Nat → Int
  | 0 => C
  | r+1 => (C + (C-1)) + oddBlockSum C r

theorem odd_block_formula (C : Int) (r : Nat) :
    oddBlockSum C r = (2*(r:Int)+1)*C-r := by
  induction r with
  | zero => simp [oddBlockSum]
  | succ r ih =>
    rw [oddBlockSum,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]
    have eq : (2*(r:Int)+2+1)*C=(2*(r:Int)+1)*C+2*C := by
      rw [show 2*(r:Int)+2+1=(2*(r:Int)+1)+2 by omega,Int.add_mul]
    omega

theorem odd_period_cofactor (B C : Int) (r : Nat)
    (origin : 2*B = oddBlockSum C r) :
    (2*(r:Int)+1) ∣ 4*B-1 := by
  rw [odd_block_formula] at origin
  refine ⟨2*C-1, ?_⟩
  have eq : 2*((2*(r:Int)+1)*C)=(2*(r:Int)+1)*(2*C) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 (2*(r:Int)+1), Int.mul_assoc]
  rw [Int.mul_sub,Int.mul_one]
  omega

theorem bad_alternating_requires (k B : Int) (oddEndpoints : 2*k = -2*B) :
    B = -k := by omega

end WiderOriginParity

#print axioms WiderOriginParity.even_cut_balance
#print axioms WiderOriginParity.cut_balance
#print axioms WiderOriginParity.odd_block_formula
#print axioms WiderOriginParity.odd_period_cofactor
#print axioms WiderOriginParity.bad_alternating_requires
