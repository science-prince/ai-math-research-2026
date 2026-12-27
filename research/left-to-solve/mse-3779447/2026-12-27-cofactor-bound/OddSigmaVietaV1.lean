import Lean

/-!
Reversible, exact integer compression for the large exponent-one factor
method in MSE 3779447. No divisor-sum or prime-factorization model.
-/
namespace OddSigmaVietaV1

theorem forward (p c d Q : Int) (hp : 0 < p) (hc : 2 ≤ c) (hQ : 1 ≤ Q)
    (h : Q*(d*p+c) = p*p+p+1) :
    ∃ r : Int, 0 < r ∧ d*r < c ∧ p = d*Q+r-1 ∧
      (c-d*r)*Q = r*r-r+1 ∧ p*r+1 = c*Q := by
  let r := p+1-d*Q
  have hr : p*r+1 = c*Q := by
    calc
      p*r+1 = (p*p+p+1) - Q*(d*p) := by dsimp [r]; grind
      _ = c*Q := by rw [← h]; grind
  have hrPos : 0 < r := by
    by_cases hv : 0 < r
    · exact hv
    · have h1 := Int.mul_le_mul_of_nonneg_left (show r ≤ 0 by omega) (show 0 ≤ p by omega)
      rw [Int.mul_zero] at h1
      have h2 := Int.mul_le_mul_of_nonneg_right hc (show 0 ≤ Q by omega)
      omega
  have hrel : (c-d*r)*Q = r*r-r+1 := by
    calc
      (c-d*r)*Q = c*Q - d*Q*r := by grind
      _ = (p*r+1) - d*Q*r := by rw [← hr]
      _ = r*r-r+1 := by dsimp [r]; grind
  have hsmall : d*r < c := by
    by_cases hv : d*r < c
    · exact hv
    · have h1 := Int.mul_le_mul_of_nonneg_right (show c-d*r ≤ 0 by omega) (show 0 ≤ Q by omega)
      rw [Int.zero_mul] at h1
      have h2 : 0 ≤ r*(r-1) := Int.mul_nonneg (by omega) (by omega)
      have h3 : r*(r-1) = r*r-r := by grind
      rw [h3] at h2
      omega
  have hi : p = d*Q+r-1 := by dsimp [r]; omega
  exact ⟨r, hrPos, hsmall, hi, hrel, hr⟩

theorem backward (p c d Q r : Int)
    (hp : p = d*Q+r-1) (h : (c-d*r)*Q = r*r-r+1) :
    p*r+1 = c*Q ∧ Q*(d*p+c) = p*p+p+1 := by
  have hr : p*r+1 = c*Q := by
    calc
      p*r+1 = d*Q*r + (r*r-r+1) := by rw [hp]; grind
      _ = c*Q := by rw [← h]; grind
  refine ⟨hr, ?_⟩
  calc
    Q*(d*p+c) = p*(d*Q) + c*Q := by grind
    _ = p*(d*Q) + (p*r+1) := by rw [← hr]
    _ = p*p+p+1 := by
      have hi : d*Q+r = p+1 := by omega
      calc
        p*(d*Q) + (p*r+1) = p*(d*Q+r)+1 := by grind
        _ = p*p+p+1 := by rw [hi]; grind

theorem exactCompression (p c d Q : Int) (hp : 0 < p) (hc : 2 ≤ c) (hQ : 1 ≤ Q) :
    Q*(d*p+c) = p*p+p+1 ↔
      ∃ r : Int, 0 < r ∧ d*r < c ∧ p = d*Q+r-1 ∧ (c-d*r)*Q = r*r-r+1 := by
  constructor
  · intro h
    obtain ⟨r, ho, hl, hi, hh, _⟩ := forward p c d Q hp hc hQ h
    exact ⟨r, ho, hl, hi, hh⟩
  · rintro ⟨r, _, _, he, h⟩
    exact (backward p c d Q r he h).2

theorem rootBound (c d Q r : Int) (hQ : 0 < Q) (hr : 1 ≤ r)
    (hc : d*r < c) (h : (c-d*r)*Q = r*r-r+1) :
    Q ≤ r*r := by
  have hl := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c-d*r by omega) (show 0 ≤ Q by omega)
  rw [Int.one_mul, h] at hl
  omega

-- An abstract cofactor fixture: A=3, p=13, not a solution of the original problem.
theorem asymmetricExample :
    ((9-4*2 : Int)*3 = 2*2-2+1) ∧ (13 : Int) = 4*3+2-1 ∧
    (3 : Int)*(4*13+9) = 13*13+13+1 ∧ 13 ∣ (13*62 : Int) ∧
    3*3 < (13 : Int) := by decide

end OddSigmaVietaV1

#print axioms OddSigmaVietaV1.forward
#print axioms OddSigmaVietaV1.backward
#print axioms OddSigmaVietaV1.exactCompression
#print axioms OddSigmaVietaV1.rootBound
#print axioms OddSigmaVietaV1.asymmetricExample
