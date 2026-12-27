import Lean

/-!
A Lean-core bridge for the new exponent-one prime obstruction in MSE 3779447.
The explicit arithmetic assumptions come from selecting a prime-power factor
of the inner divisor sum. This file has no Mathlib sigma model; it proves the
uniform bound from the indicated factor, congruences, and geometric inequality.
-/

namespace OddSigmaCofactorV2

/-- Turn the two modular quotient witnesses into one, without a field axiom. -/
theorem cofactorCongruence (p s q u v B E : Int)
    (hA : B * E = s + p * u) (hQ : q * B = 1 + p * v) :
    E - q * s = p * (q * u - v * E) := by
  calc
    E - q * s = q * (B * E) - q * s - (q * B - 1) * E := by grind
    _ = p * (q * u - v * E) := by rw [hA, hQ]; grind

/-- Equal odd parities lift a congruence modulo odd p to one modulo 2p.
A positive E other than c then has a strictly positive quotient when c<p. -/
theorem positiveEvenQuotient (p c E r : Int)
    (hc : 0 < c) (hcp : c < p) (hE : 0 < E) (hne : E ≠ c)
    (hpOdd : p % 2 = 1) (hcOdd : c % 2 = 1) (hEOdd : E % 2 = 1)
    (hr : E - c = p * r) :
    ∃ k : Int, 0 < k ∧ E = c + 2 * p * k := by
  have hmod : (E - c) % 2 = 0 := by omega
  rw [hr, Int.mul_emod, hpOdd, Int.one_mul] at hmod
  have hr2 : r % 2 = 0 := by omega
  have hr0 : 0 < r := by
    by_cases hh : 0 < r
    · exact hh
    · have hrne : r ≠ 0 := by
        intro h0
        rw [h0, Int.mul_zero] at hr
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left (show r ≤ -1 by omega) (show 0 ≤ p by omega)
      have hneg : p * r ≤ -p := by simpa using hmul
      omega
  let k := r / 2
  have hk2 : r = 2 * k := by dsimp [k]; omega
  have hk : 0 < k := by omega
  have hrEq : p * r = 2 * p * k := by rw [hk2]; grind
  rw [hrEq] at hr
  exact ⟨k, hk, by omega⟩

/-- The divisor-sum inequality p<2sQ controls the complementary factor E. -/
theorem quotientCap (p s Q E : Int)
    (hs : 0 < s) (hp : 2 * s < p) (hE : 0 < E)
    (hC : Q * E = p*p + p + 1) (hgeo : p < 2*s*Q) :
    E < 2*p*(s + 1) := by
  have h := Int.mul_lt_mul_of_pos_right hgeo hE
  have heq : 2*s*Q*E = 2*s*(p*p+p+1) := by
    calc
      2*s*Q*E = 2*s*(Q*E) := by grind
      _ = 2*s*(p*p+p+1) := by rw [hC]
  rw [heq] at h
  have hd : 0 < 2*s*(p - 1) := Int.mul_pos (by omega) (by omega)
  have hId : p*(2*s*(p+2)) = 2*s*(p*p+p+1) + 2*s*(p-1) := by grind
  have hlt : p*E < p*(2*s*(p+2)) := by omega
  have hEl : E < 2*s*(p+2) := by
    by_cases hc : E < 2*s*(p+2)
    · exact hc
    · have hh := Int.mul_le_mul_of_nonneg_left
        (show 2*s*(p+2) ≤ E by omega) (show 0 ≤ p by omega)
      omega
  have he' : 2*p*(s+1) = 2*s*(p+2) + (2*p-4*s) := by grind
  omega

theorem smallQuotient (p s E c k : Int) (hp : 0 < p) (hc : 0 < c)
    (hE : E = c + 2*p*k) (hCap : E < 2*p*(s+1)) :
    k ≤ s := by
  by_cases h : k ≤ s
  · exact h
  · have hl := Int.mul_le_mul_of_nonneg_left
      (show s+1 ≤ k by omega) (show 0 ≤ 2*p by omega)
    omega

/-- E divides the positive remainder of the quadratic after linear division. -/
theorem fixedRemainder (p Q E c k : Int) (hk : 0 < k) (hc : 2*k ≤ c)
    (hE : E = c + 2*p*k) (hEp : 0 < E) (hC : Q*E = p*p+p+1) :
    E ≤ c*c := by
  let R := c*c - 2*k*c + 4*k*k
  let t := 2*k*(2*k)*Q - (2*k*p+2*k-c)
  have hf : R = E*t := by
    calc
      R = 2*k*(2*k)*(p*p+p+1) - E*(2*k*p+2*k-c) := by
        rw [hE]
        dsimp [R]
        grind
      _ = E*t := by
        rw [← hC]
        dsimp [t]
        grind
  have hrEq : R = (c-k)*(c-k) + 3*k*k := by dsimp [R]; grind
  have hrPos : 0 < R := by
    have hsq : 0 ≤ (c-k)*(c-k) := by
      by_cases hn : 0 ≤ c-k
      · exact Int.mul_nonneg hn hn
      · have hn' : 0 ≤ -(c-k) := by omega
        have hv := Int.mul_nonneg hn' hn'
        have heq : (-(c-k))*(-(c-k)) = (c-k)*(c-k) := by grind
        exact heq ▸ hv
    have hks : 0 < k*k := Int.mul_pos hk hk
    have hkk : 3*k*k = 3*(k*k) := by grind
    rw [hkk] at hrEq
    omega
  have htPos : 0 < t := by
    by_cases ht : 0 < t
    · exact ht
    · have hm := Int.mul_le_mul_of_nonneg_left (show t ≤ 0 by omega) (show 0 ≤ E by omega)
      rw [Int.mul_zero] at hm
      omega
  have hER := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ E by omega)
  rw [Int.mul_one, ← hf] at hER
  have hRle : R ≤ c*c := by
    have hm := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*k by omega)
    have hkk : (2*k)*(2*k) = 4*k*k := by grind
    rw [hkk] at hm
    dsimp [R]
    omega
  omega

/-- Strong branch: p>A² forces a bound determined by c=q^(v_q(A)+1). -/
theorem cofactorBound (p s q E Q u v B : Int)
    (hs : 0 < s) (hq : 3 ≤ q) (hp : 2*s < p) (hcp : q*s < p)
    (hE : 0 < E) (hne : E ≠ q*s)
    (hpOdd : p % 2 = 1) (hcOdd : (q*s) % 2 = 1) (hEOdd : E % 2 = 1)
    (hModN : B * E = s + p*u) (hModQ : q*B = 1 + p*v)
    (hC : Q*E = p*p+p+1) (hgeo : p < 2*s*Q) :
    2*p + q*s ≤ (q*s)*(q*s) := by
  have hcs : 3*s ≤ q*s := Int.mul_le_mul_of_nonneg_right hq (by omega)
  have hc : 0 < q*s := by omega
  obtain ⟨k, hk, hEk⟩ := positiveEvenQuotient p (q*s) E _ hc hcp hE hne
    hpOdd hcOdd hEOdd (cofactorCongruence p s q u v B E hModN hModQ)
  have hkS := smallQuotient p s E (q*s) k (by omega) hc hEk
    (quotientCap p s Q E hs hp hE hC hgeo)
  have hRe := fixedRemainder p Q E (q*s) k hk (by omega) hEk hE hC
  have hEp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 2*p by omega)
  rw [Int.mul_one] at hEp
  omega

/-- Apply c≤A² to the strong branch; the weak branch p≤A² is immediate. -/
theorem squareCofactorEnvelope (p A c : Int) (hA : 2 ≤ A) (hc : 1 ≤ c)
    (hcA : c ≤ A*A) (h : p ≤ A*A ∨ 2*p+c ≤ c*c) :
    2*p ≤ (A*A)*(A*A-1) := by
  have hA2 : 4 ≤ A*A := calc
    4 = 2*2 := by decide
    _ ≤ A*2 := Int.mul_le_mul_of_nonneg_right hA (by decide)
    _ ≤ A*A := Int.mul_le_mul_of_nonneg_left hA (by omega)
  rcases h with h | h
  · have hm := Int.mul_le_mul_of_nonneg_left (show 2 ≤ A*A-1 by omega) (show 0 ≤ A*A by omega)
    have hx : (A*A)*2 = 2*(A*A) := by grind
    rw [hx] at hm
    omega
  · have ha : 2*p ≤ c*(c-1) := by
      have hx : c*(c-1) = c*c-c := by grind
      rw [hx]
      omega
    have hMid : c*(c-1) ≤ (A*A)*(c-1) :=
      Int.mul_le_mul_of_nonneg_right hcA (by omega)
    have hTop : (A*A)*(c-1) ≤ (A*A)*(A*A-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact Int.le_trans ha (Int.le_trans hMid hTop)

end OddSigmaCofactorV2

#print axioms OddSigmaCofactorV2.cofactorCongruence
#print axioms OddSigmaCofactorV2.positiveEvenQuotient
#print axioms OddSigmaCofactorV2.quotientCap
#print axioms OddSigmaCofactorV2.smallQuotient
#print axioms OddSigmaCofactorV2.fixedRemainder
#print axioms OddSigmaCofactorV2.cofactorBound
#print axioms OddSigmaCofactorV2.squareCofactorEnvelope
