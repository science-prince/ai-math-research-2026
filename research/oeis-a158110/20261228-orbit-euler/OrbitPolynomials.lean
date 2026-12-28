import Lean

namespace WiderA158110OrbitPolynomials

private theorem addCong {n a b c d : Int} (h : a % n = c % n) (k : b % n = d % n) :
    (a + b) % n = (c + d) % n := by
  rw [Int.add_emod a b, Int.add_emod c d, h, k]

private theorem subCong {n a b c d : Int} (h : a % n = c % n) (k : b % n = d % n) :
    (a - b) % n = (c - d) % n := by
  rw [Int.sub_emod a b, Int.sub_emod c d, h, k]

private theorem mulCong {n a b c d : Int} (h : a % n = c % n) (k : b % n = d % n) :
    (a * b) % n = (c * d) % n := by
  rw [Int.mul_emod a b, Int.mul_emod c d, h, k]

private theorem powCong {n a b : Int} (h : a % n = b % n) (k : Nat) :
    a^k % n = b^k % n := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Int.pow_succ]
    exact mulCong ih h

def orbit2Points (q : Int) : Int := 7*(q^2-q)
def orbit4Points (q : Int) : Int := 7*(q^4-3*q^2+2*q)
def orbit8Points (q : Int) : Int := q^8-7*q^4+14*q^2-8*q

theorem orbit2Dvd (q : Int) : (2 : Int) ∣ orbit2Points q := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  have h : q % 2 = (q % 2) % 2 := (Int.emod_emod q 2).symm
  unfold orbit2Points
  rw [mulCong (rfl : (7 : Int) % 2 = 7 % 2) (subCong (powCong h 2) h)]
  have hs : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hs with h0 | h1 <;> rw [‹q % 2 = _›] <;> decide +kernel

theorem orbit4Dvd (q : Int) : (4 : Int) ∣ orbit4Points q := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  have h : q % 4 = (q % 4) % 4 := (Int.emod_emod q 4).symm
  unfold orbit4Points
  rw [mulCong (rfl : (7 : Int) % 4 = 7 % 4)
    (addCong (subCong (powCong h 4) (mulCong rfl (powCong h 2))) (mulCong rfl h))]
  have hs : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hs with h0 | h1 | h2 | h3 <;> rw [‹q % 4 = _›] <;> decide +kernel

theorem orbit8Dvd (q : Int) : (8 : Int) ∣ orbit8Points q := by
  apply Int.dvd_iff_emod_eq_zero.mpr
  have h : q % 8 = (q % 8) % 8 := (Int.emod_emod q 8).symm
  unfold orbit8Points
  rw [subCong (addCong (subCong (powCong h 8) (mulCong rfl (powCong h 4)))
    (mulCong rfl (powCong h 2))) (mulCong rfl h)]
  have hs : q % 8 = 0 ∨ q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 3 ∨
      q % 8 = 4 ∨ q % 8 = 5 ∨ q % 8 = 6 ∨ q % 8 = 7 := by omega
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 <;>
    rw [‹q % 8 = _›] <;> decide +kernel

end WiderA158110OrbitPolynomials

#print axioms WiderA158110OrbitPolynomials.orbit2Dvd
#print axioms WiderA158110OrbitPolynomials.orbit4Dvd
#print axioms WiderA158110OrbitPolynomials.orbit8Dvd
