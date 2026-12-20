import Std
namespace IntervalCarries

def carry (q n a : Nat) : Nat := if q ≤ n % q + a % q then 1 else 0

def count (q k n : Nat) : Int := ((n+k)/q : Nat) - (n/q : Nat)

theorem mixed (q k d n : Nat) (hq : 0 < q) :
    count q k (n+d) - count q k n =
      (carry q n (k+d) : Int) + carry q k d - carry q n k - carry q n d := by
  have h1 := Nat.add_div (a := n) (b := k+d) hq
  have h2 := Nat.add_div (a := k) (b := d) hq
  have h3 := Nat.add_div (a := n) (b := d) hq
  have h4 := Nat.add_div (a := n) (b := k) hq
  change (n+(k+d))/q = n/q+(k+d)/q+carry q n (k+d) at h1
  change (k+d)/q = k/q+d/q+carry q k d at h2
  change (n+d)/q = n/q+d/q+carry q n d at h3
  change (n+k)/q = n/q+k/q+carry q n k at h4
  unfold count
  have h5 : n+d+k=n+(k+d) := by omega
  rw [h5]
  omega

theorem splitDigit (n q p : Nat) :
    n % (q*p) = n%q + q * (n/q%p) := by
  have h := Nat.mod_add_div (n%(q*p)) q
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  exact h.symm

theorem lowDigitCarry (q x y : Nat) (hq : 0 < q) :
    ((x%q+y%q)/q) = carry q x y := by
  have hx := Nat.mod_lt x hq
  have hy := Nat.mod_lt y hq
  rw [Nat.add_div hq, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [Nat.zero_add, carry]

theorem nextCarry (q p n a : Nat) (hq : 0 < q) :
    carry (q*p) n a =
      if p ≤ n/q%p + a/q%p + carry q n a then 1 else 0 := by
  change (if q*p ≤ n%(q*p)+a%(q*p) then 1 else 0) = _
  rw [splitDigit, splitDigit]
  have he : n % q + q * (n / q % p) + (a % q + q * (a / q % p)) =
      (n%q+a%q) + (n/q%p+a/q%p)*q := by
    rw [Nat.add_mul, Nat.mul_comm (n/q%p) q, Nat.mul_comm (a/q%p) q]
    omega
  rw [he, Nat.mul_comm q p]
  have hiff :
      p * q ≤ n%q+a%q+(n/q%p+a/q%p)*q ↔ p ≤ n/q%p+a/q%p+carry q n a := by
    rw [← Nat.le_div_iff_mul_le hq, Nat.add_mul_div_right _ _ hq, lowDigitCarry q n a hq]
    rw [Nat.add_comm (carry q n a)]
  simp only [hiff]

theorem reflected (q r k : Nat) (hr : r < q) (hk : k < q) :
    (q ≤ q - 1 - ((r+k)%q) + k) ↔ q ≤ r+k := by
  by_cases h : q ≤ r+k
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : r+k-q < q)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : r+k < q)]
    omega

theorem carry_unit (q n a : Nat) : carry q n a ≤ 1 := by
  unfold carry
  split <;> omega

#print axioms mixed
#print axioms splitDigit
#print axioms lowDigitCarry
#print axioms nextCarry
#print axioms reflected
#print axioms carry_unit
end IntervalCarries
