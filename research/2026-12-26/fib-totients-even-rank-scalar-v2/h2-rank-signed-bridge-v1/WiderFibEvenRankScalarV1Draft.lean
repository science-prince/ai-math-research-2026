import WiderH2AdaptiveDevCore

namespace WiderFibEvenRankScalarV1Draft

-- Cassini in a form avoiding the subtraction k-1 in the Fibonacci index.
theorem cassiniTrace (K : Type*) [CommRing K] (k : ℕ) :
    (Nat.fib (k+1):K)^2 - (Nat.fib (k+1):K)*(Nat.fib k:K) -
      (Nat.fib k:K)^2 = (-1:K)^k := by
  induction k with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ k ih =>
    change (Nat.fib (k+2):K)^2 - (Nat.fib (k+2):K)*(Nat.fib (k+1):K) -
      (Nat.fib (k+1):K)^2 = (-1:K)^(k+1)
    rw [Nat.fib_add_two,Nat.cast_add,pow_succ (-1:K) k,← ih]
    ring

-- The next entry's scalar multiplies at multiples of a vanishing index.
theorem fibAtMultiple (K : Type*) [CommRing K] {r : ℕ}
    (h : (Nat.fib r:K)=0) (j : ℕ) :
    (Nat.fib (r*j+1):K)=(Nat.fib (r+1):K)^j := by
  induction j with
  | zero => simp [Nat.fib_one]
  | succ j ih =>
    change (Nat.fib (r*(j+1)+1):K)=(Nat.fib (r+1):K)^(j+1)
    rw [Nat.mul_succ,Nat.fib_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      h,mul_zero,zero_add,ih,pow_succ]

-- At a least even rank 2*k, the scalar is +1 for odd k and -1 for even k.
theorem evenScalar {p k : ℕ} (hp : p.Prime)
    (hwhole : p ∣ Nat.fib (2*k)) (hhalf : ¬p ∣ Nat.fib k) :
    (Nat.fib (2*k+1):ZMod p) = -((-1:ZMod p)^k) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let a : ZMod p := (Nat.fib k:ZMod p)
  let b : ZMod p := (Nat.fib (k+1):ZMod p)
  have ha : a ≠ 0 := by
    intro ha0
    exact hhalf ((ZMod.natCast_eq_zero_iff (Nat.fib k) p).mp ha0)
  have hh := (ZMod.natCast_eq_zero_iff (Nat.fib (2*k)) p).mpr hwhole
  have hle : Nat.fib k ≤ 2*Nat.fib (k+1) := by
    have hz := Nat.fib_le_fib_succ k
    omega
  have hsum : a*((2:ZMod p)*b-a)=0 := by
    rw [Nat.fib_two_mul,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_mul] at hh
    simpa only [a,b,Nat.cast_ofNat] using hh
  have hab : (2:ZMod p)*b=a := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left ha)
  have hcass : b^2-b*a-a^2=(-1:ZMod p)^k := cassiniTrace (ZMod p) k
  have hexp : (Nat.fib (2*k+1):ZMod p)=b^2+a^2 := by
    rw [Nat.fib_two_mul_add_one,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  rw [hexp,←hcass,←hab]
  ring

theorem minusOnePow (K : Type*) [CommRing K] (n : ℕ) :
    (-1:K)^n = if n%2=0 then 1 else -1 := by
  by_cases h : n%2=0
  · rw [if_pos h]
    conv_lhs => rw [show n=2*(n/2) by omega,pow_mul,neg_one_sq,one_pow]
  · rw [if_neg h]
    conv_lhs => rw [show n=2*(n/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]

theorem evenAtMultiple {p k : ℕ} (hp : p.Prime)
    (hwhole : p ∣ Nat.fib (2*k)) (hhalf : ¬p ∣ Nat.fib k) (j : ℕ) :
    (Nat.fib ((2*k)*j+1):ZMod p) =
      if k%2=1 then 1 else if j%2=0 then 1 else -1 := by
  have h0 := (ZMod.natCast_eq_zero_iff (Nat.fib (2*k)) p).mpr hwhole
  rw [fibAtMultiple (ZMod p) h0,evenScalar hp hwhole hhalf,minusOnePow]
  by_cases h : k%2=1
  · have h' : k%2≠0 := by omega
    rw [if_pos h,if_neg h',neg_neg,one_pow]
  · have h' : k%2=0 := by omega
    rw [if_neg h,if_pos h',minusOnePow]

#print axioms cassiniTrace
#print axioms fibAtMultiple
#print axioms evenScalar
#print axioms minusOnePow
#print axioms evenAtMultiple

end WiderFibEvenRankScalarV1Draft
