import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
A scoped result for MSE 3779447, not a solution of the full problem.

For an odd prime p, N = sigma(p^2) = p^2 + p + 1. If p divides
sigma(N), multiplicativity supplies one full prime power q^b in N
with p dividing its divisor sum. For D = N / q^b, the geometric
sum gives D congruent to q modulo p, hence modulo 2p by parity.
The cases q < p and p < q each contradict the size of N.
-/

open ArithmeticFunction Finset
open scoped BigOperators

namespace OddSigmaPrimeV1

def geom (q b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), q ^ i

theorem geom_mul (q b : ℕ) :
    q * geom q b + 1 = geom q b + q ^ (b + 1) := by
  induction b with
  | zero => simp [geom, Nat.add_comm]
  | succ b ih =>
    have hs : geom q (b + 1) = geom q b + q ^ (b + 1) :=
      Finset.sum_range_succ (fun i : ℕ => q ^ i) (b + 1)
    rw [hs]
    calc
      q * (geom q b + q ^ (b + 1)) + 1 =
          (q * geom q b + 1) + q * q ^ (b + 1) := by ring
      _ = (geom q b + q ^ (b + 1)) + q ^ (b + 1 + 1) := by
        rw [ih, pow_succ' q (b + 1)]

theorem geom_lt_twice (q b : ℕ) (hq : 2 ≤ q) : geom q b < 2 * q ^ b := by
  induction b with
  | zero => simp [geom]
  | succ b ih =>
    have hs : geom q (b + 1) = q * geom q b + 1 := by
      unfold geom
      rw [Finset.sum_range_succ' (fun i : ℕ => q ^ i) (b + 1)]
      simp only [pow_succ', pow_zero, Finset.mul_sum]
    rw [hs, pow_succ']
    have h := Nat.mul_le_mul_left q (show geom q b + 1 ≤ 2 * q ^ b by omega)
    rw [mul_add, mul_one] at h
    nlinarith only [h, hq]

/-- Extract a full prime power: the remaining cofactor is prime-to-q. -/
theorem prime_component {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (h : p ∣ sigma 1 N) :
    ∃ q b D : ℕ, q.Prime ∧ 0 < b ∧ q ^ b * D = N ∧
      ¬ q ∣ D ∧ p ∣ geom q b := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hN] at h
  simp only [mul_one] at h
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  refine ⟨q, N.factorization q, N / q ^ (N.factorization q), hqprime,
    hqprime.factorization_pos_of_dvd hN hdvd, ?_, ?_, hd⟩
  · exact Nat.ordProj_mul_ordCompl_eq_self N q
  · exact Nat.not_dvd_ordCompl hqprime hN

private theorem odd_mod_two {x : ℕ} (h : Odd x) : x % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  omega

private theorem twice_le_add_one {p x : ℕ} (hpodd : Odd p) (hxodd : Odd x)
    (h : p ∣ x + 1) : 2 * p ≤ x + 1 := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro h0
    simp [h0] at hk
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    have hp2 := odd_mod_two hpodd
    have hx2 := odd_mod_two hxodd
    omega
  calc
    2 * p = p * 2 := Nat.mul_comm _ _
    _ ≤ p * k := Nat.mul_le_mul_left _ (by omega)
    _ = x + 1 := hk.symm

/-- In fact even divisibility by p fails for the outer divisor sum. -/
theorem prime_not_dvd_iterated_sigma {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    ¬ p ∣ sigma 1 (sigma 1 (p ^ 2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := odd_mod_two hpodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let N := p ^ 2 + p + 1
  have hsig : sigma 1 (p ^ 2) = N := by
    rw [sigma_one_apply_prime_pow hp]
    norm_num [N, Finset.sum_range_succ] <;> ring
  rw [hsig]
  intro h
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNodd : Odd N := by
    change Odd (p ^ 2 + p + 1)
    exact ((hpodd.pow (n := 2)).add_odd hpodd).add_odd odd_one
  obtain ⟨q, b, D, hq, hb, hfac, hnd, hqgeom⟩ := prime_component hp hNpos.ne' h
  have hoddProd : Odd (q ^ b * D) := hfac.symm ▸ hNodd
  have hDo : Odd D := (Nat.odd_mul.mp hoddProd).2
  have hqo : Odd q := (Nat.odd_pow_iff hb.ne').mp (Nat.odd_mul.mp hoddProd).1
  have hq2 := odd_mod_two hqo
  have hD2 := odd_mod_two hDo
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hDpos : 0 < D := by obtain ⟨k, hk⟩ := hDo; omega
  have hNb : (N : ZMod p) = 1 := by simp [N]
  have hfacZ : (q : ZMod p) ^ b * (D : ZMod p) = (N : ZMod p) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : ZMod p)) hfac
  have hqne : q ≠ p := by
    intro eq
    subst q
    rw [ZMod.natCast_self, zero_pow hb.ne', zero_mul, hNb] at hfacZ
    exact zero_ne_one hfacZ
  have hgeomZ : (geom q b : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hqgeom
  have hpowZ : (q : ZMod p) ^ (b + 1) = 1 := by
    have hh := congrArg (fun z : ℕ => (z : ZMod p)) (geom_mul q b)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      hgeomZ, mul_zero, zero_add] using hh.symm
  have hDZ : (D : ZMod p) = (q : ZMod p) := calc
    (D : ZMod p) = (q : ZMod p) ^ (b + 1) * (D : ZMod p) := by rw [hpowZ, one_mul]
    _ = (q : ZMod p) * ((q : ZMod p) ^ b * (D : ZMod p)) := by rw [pow_succ', mul_assoc]
    _ = (q : ZMod p) := by rw [hfacZ, hNb, mul_one]
  by_cases hqp : q < p
  · have hrem : D % p = q % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hDZ
    have hge : q ≤ D := by
      by_contra! hn
      rw [Nat.mod_eq_of_lt (hn.trans hqp), Nat.mod_eq_of_lt hqp] at hrem
      omega
    have hne : q ≠ D := by
      intro hh
      exact hnd (hh ▸ (dvd_rfl : q ∣ q))
    have hcop : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd
      have hp0 := Nat.dvd_iff_mod_eq_zero.mp hd
      omega)).symm
    have hmod2 : q ≡ D [MOD 2] := hq2.trans hD2.symm
    have hmodp : q ≡ D [MOD p] := hrem.symm
    have hm : q ≡ D [MOD p * 2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hmod2⟩
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hge).mp hm
    have hk1 : 1 ≤ k := by
      by_contra! hk0
      have hh : k = 0 := by omega
      simp [hh] at hk
      exact hne (by omega)
    have hkm := Nat.mul_le_mul_left (p * 2) hk1
    have hDl : q + p * 2 ≤ D := by rw [mul_one] at hkm; omega
    have pg : p ≤ geom q b := by
      apply Nat.le_of_dvd _ hqgeom
      rw [geom, Finset.sum_range_succ]
      have hqpos := hq.pos
      positivity
    have hpLt : p < 2 * q ^ b := pg.trans_lt (geom_lt_twice q b hq.two_le)
    have hlow : (q + p * 2) * p < 2 * N := calc
      (q + p * 2) * p ≤ D * p := Nat.mul_le_mul_right p hDl
      _ < D * (2 * q ^ b) := Nat.mul_lt_mul_of_pos_left hpLt hDpos
      _ = 2 * N := by rw [← hfac]; ring
    have hq3p := Nat.mul_le_mul_right p hq3
    dsimp only [N] at hlow
    nlinarith only [hlow, hq3p, hp3]
  · have hpq : p + 2 ≤ q := by
      obtain ⟨u, hu⟩ := hpodd
      obtain ⟨v, hv⟩ := hqo
      omega
    have hb1 : b = 1 := by
      by_contra hn
      have hqb : q ^ b ≤ N := by
        rw [← hfac]
        simpa only [mul_one] using Nat.mul_le_mul_left (q ^ b) (show 1 ≤ D by omega)
      have hl : (p + 2) ^ 2 ≤ N :=
        (Nat.pow_le_pow_left hpq 2).trans
          ((Nat.pow_le_pow_right hq.pos (show 2 ≤ b by omega)).trans hqb)
      dsimp only [N] at hl
      nlinarith only [hl, hp3]
    have hqd : p ∣ q + 1 := by
      simpa [hb1, geom, Finset.sum_range_succ, Nat.add_comm] using hqgeom
    have hq0 : (q : ZMod p) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        ((ZMod.natCast_eq_zero_iff (q + 1) p).mpr hqd)
    have hDd : p ∣ D + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      simpa only [Nat.cast_add, Nat.cast_one, hDZ] using hq0)
    have hqL : 2 * p - 1 ≤ q := by have := twice_le_add_one hpodd hqo hqd; omega
    have hDL : 2 * p - 1 ≤ D := by have := twice_le_add_one hpodd hDo hDd; omega
    let a := 2 * p - 1
    have ha : a + 1 = 2 * p := by dsimp [a]; omega
    have hprod : a * a ≤ N := by
      rw [← hfac, hb1, pow_one]
      exact Nat.mul_le_mul hqL hDL
    have hpoly : 4 * p ^ 2 = a * a + 2 * a + 1 := calc
      4 * p ^ 2 = (2 * p) ^ 2 := by ring
      _ = (a + 1) ^ 2 := by rw [ha]
      _ = a * a + 2 * a + 1 := by ring
    have hpp : 2 * p ≤ p ^ 2 := by
      simpa only [pow_two, Nat.mul_comm p 2] using Nat.mul_le_mul_left p hp.two_le
    dsimp only [N] at hprod
    nlinarith only [hprod, hpoly, ha, hpp, hp3]

theorem prime_excluded {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    sigma 1 (sigma 1 (p ^ 2)) ≠ 2 * p * sigma 1 p := by
  intro h
  apply prime_not_dvd_iterated_sigma hp hpodd
  rw [h]
  exact ⟨2 * sigma 1 p, by ring⟩

end OddSigmaPrimeV1

#print axioms OddSigmaPrimeV1.geom_mul
#print axioms OddSigmaPrimeV1.geom_lt_twice
#print axioms OddSigmaPrimeV1.prime_component
#print axioms OddSigmaPrimeV1.prime_not_dvd_iterated_sigma
#print axioms OddSigmaPrimeV1.prime_excluded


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

/-!
Exact Mathlib σ bridge for the exponent-one prime bound, and its application to x=y*p.
The theorem does not assert an answer to the full existential problem MSE 3779447.
-/
namespace OddSigmaCofactorBridgeV1

open OddSigmaPrimeV1

theorem sigma_sq_prime {p : ℕ} (hp : p.Prime) :
    sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  (norm_num [Finset.sum_range_succ]; ring)

theorem geom_dvd_sigma {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    geom q (n.factorization q) ∣ sigma 1 n := by
  let s := q ^ n.factorization q
  let d := n/s
  have hsd : s*d = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hc : s.Coprime d := (Nat.coprime_ordCompl hq hn).pow_left _
  have hg : sigma 1 s = geom q (n.factorization q) := sigma_one_apply_prime_pow hq
  calc
    geom q (n.factorization q) ∣ sigma 1 s * sigma 1 d := by
      rw [← hg]
      exact dvd_mul_right _ _
    _ = sigma 1 n := by
      rw [← (isMultiplicative_sigma (k:=1)).map_mul_of_coprime hc, hsd]

private theorem odd_nat_int_mod {n : ℕ} (h : Odd n) : (n : ℤ) % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hz : (n : ℤ) = 2 * (k : ℤ) + 1 := by
    exact_mod_cast hk
  omega

theorem cofactor_envelope {p A : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hA : 1 < A) (hAo : Odd A) (hd : p ∣ sigma 1 (A * (p^2+p+1))) :
    2 * (p : ℤ) ≤ ((A : ℤ)*(A : ℤ))*((A : ℤ)*(A : ℤ)-1) := by
  have hAz : (2 : ℤ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  by_cases hBig : A*A < p
  swap
  · exact OddSigmaCofactorV2.squareCofactorEnvelope p A 1 hAz (by decide)
      (by nlinarith only [hAz, sq_nonneg ((A : ℤ)-2)]) (Or.inl (by exact_mod_cast (le_of_not_gt hBig)))
  let C := p^2+p+1
  change p ∣ sigma 1 (A*C) at hd
  have hAn : A ≠ 0 := by omega
  have hCn : C ≠ 0 := by dsimp [C]; omega
  have hCo : Odd C := ((hpo.pow (n := 2)).add_odd hpo).add_odd odd_one
  have hNo : ¬ p ∣ sigma 1 C := by
    rw [show C = sigma 1 (p^2) from (sigma_sq_prime hp).symm]
    exact prime_not_dvd_iterated_sigma hp hpo
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (mul_ne_zero hAn hCn)] at hd
  simp only [mul_one] at hd
  obtain ⟨q, hqMem, hG0⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqMem
  let b := A.factorization q
  let e := C.factorization q
  let s := q^b
  let Q := q^e
  let B := q^(b+e)
  let E := C/Q
  have hx : (A*C).factorization q = b+e := by
    rw [Nat.factorization_mul hAn hCn, Finsupp.add_apply]
  change p ∣ geom q ((A*C).factorization q) at hG0
  have hG : p ∣ geom q (b+e) := by simpa only [hx] using hG0
  have hb : b ≠ 0 := by
    intro hz
    have hW : p ∣ geom q e := by simpa only [hz, zero_add] using hG
    exact hNo (hW.trans (geom_dvd_sigma hq hCn))
  have he : e ≠ 0 := by
    intro hz
    have hW : p ∣ geom q b := by simpa only [hz, add_zero] using hG
    have hUp : sigma 1 A ≤ A*A := by
      simpa [pow_two] using sigma_le_pow_succ 1 A
    exact (not_le_of_gt hBig) ((Nat.le_of_dvd (sigma_pos 1 A hAn)
      (hW.trans (geom_dvd_sigma hq hAn))).trans hUp)
  have hEC : Q*E = C := Nat.ordProj_mul_ordCompl_eq_self C q
  have hEpos : 0 < E := Nat.ordCompl_pos q hCn
  have hEq : ¬ q ∣ E := Nat.not_dvd_ordCompl hq hCn
  have hSA : s * (A/s) = A := Nat.ordProj_mul_ordCompl_eq_self A q
  have hspos : 0 < s := pow_pos hq.pos _
  have hsA : s ≤ A := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd A q)
  have hqs : q ≤ s := by
    change q ≤ q^b
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (show 1 ≤ b by omega)
  have hqA : q ≤ A := hqs.trans hsA
  have hcsA : q*s ≤ A*A := Nat.mul_le_mul hqA hsA
  have hcs : q*s < p := hcsA.trans_lt hBig
  have hEs : Odd E := (Nat.odd_mul.mp (show Odd (Q*E) from hEC.symm ▸ hCo)).2
  have hsO : Odd s := (Nat.odd_mul.mp (show Odd (s*(A/s)) from hSA.symm ▸ hAo)).1
  have hqO : Odd q := (Nat.odd_pow_iff hb).mp hsO
  have hq3 : 3 ≤ q := hq.odd_iff.mp hqO
  have hcO : Odd (q*s) := Nat.odd_mul.mpr ⟨hqO, hsO⟩
  have h2s : 2*s < p := (Nat.mul_le_mul_right _ hq.two_le).trans_lt hcs
  have hnEq : E ≠ q*s := by
    intro h
    exact hEq ⟨s,h⟩
  have hBQ : B = s*Q := by simp [B,s,Q,pow_add]
  have hBE : B*E = s*C := by rw [hBQ,mul_assoc,hEC]
  have hGpos : 0 < geom q (b+e) := by
    have hBook : sigma 1 B = geom q (b+e) := sigma_one_apply_prime_pow hq
    rw [← hBook]
    exact sigma_pos 1 B (pow_ne_zero _ hq.ne_zero)
  have hGeo : p < 2*s*Q := calc
    p ≤ geom q (b+e) := Nat.le_of_dvd hGpos hG
    _ < 2 * B := geom_lt_twice q (b+e) hq.two_le
    _ = 2*s*Q := by rw [hBQ,mul_assoc]
  obtain ⟨t, ht⟩ := hG
  have hGB := geom_mul q (b+e)
  have hqB : q^(b+e+1) = q*B := by rw [pow_succ']
  rw [ht,hqB] at hGB
  have hGBz : (q:ℤ)*((p:ℤ)*(t:ℤ))+1 = (p:ℤ)*(t:ℤ)+(q:ℤ)*(B:ℤ) := by
    exact_mod_cast hGB
  have hMV : (q:ℤ)*(B:ℤ) = 1 + (p:ℤ)*((q:ℤ)*(t:ℤ)-(t:ℤ)) := by
    linear_combination -hGBz
  have hEC' : Q*E = p*p+p+1 := by simpa only [C,pow_two] using hEC
  have hECz : (Q:ℤ)*(E:ℤ) = (p:ℤ)*(p:ℤ)+(p:ℤ)+1 := by exact_mod_cast hEC'
  have hBEz : (B:ℤ)*(E:ℤ) = (s:ℤ)*((p:ℤ)*(p:ℤ)+(p:ℤ)+1) := by
    have hs' : B*E = s*(p*p+p+1) := by simpa only [C,pow_two] using hBE
    exact_mod_cast hs'
  have hMU : (B:ℤ)*(E:ℤ) = (s:ℤ)+(p:ℤ)*((s:ℤ)*((p:ℤ)+1)) := by rw [hBEz]; ring
  have hNew := OddSigmaCofactorV2.cofactorBound (p:ℤ) (s:ℤ) (q:ℤ) (E:ℤ) (Q:ℤ)
    ((s:ℤ)*((p:ℤ)+1)) ((q:ℤ)*(t:ℤ)-(t:ℤ)) (B:ℤ)
    (by exact_mod_cast hspos) (by exact_mod_cast hq3) (by exact_mod_cast h2s)
    (by exact_mod_cast hcs) (by exact_mod_cast hEpos) (by exact_mod_cast hnEq)
    (odd_nat_int_mod hpo) (by simpa only [Nat.cast_mul] using odd_nat_int_mod hcO)
    (odd_nat_int_mod hEs) hMU hMV hECz (by exact_mod_cast hGeo)
  have hcsPos : 0 < (q:ℤ)*(s:ℤ) := by exact_mod_cast (Nat.mul_pos hq.pos hspos)
  have hcs1 : 1 ≤ (q:ℤ)*(s:ℤ) := by omega
  exact OddSigmaCofactorV2.squareCofactorEnvelope (p:ℤ) (A:ℤ) ((q:ℤ)*(s:ℤ))
    hAz hcs1 (by exact_mod_cast hcsA) (Or.inr hNew)

private theorem odd_finset_prod {α : Type} (S : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ S, Odd (f x)) : Odd (∏ x ∈ S, f x) := by
  classical
  revert h
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro h
    rw [Finset.prod_insert ha]
    exact Nat.odd_mul.mpr ⟨h a (Finset.mem_insert_self _ _),
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))⟩

theorem geom_evenexp_odd {q : ℕ} (hq : Odd q) (b : ℕ) : Odd (geom q (2*b)) := by
  induction b with
  | zero => simp [geom]
  | succ b ih =>
    have h : 2*(b+1) = 2*b+1+1 := by omega
    rw [h]
    unfold geom at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ((ih.add_odd (hq.pow (n:=2*b+1))).add_odd (hq.pow (n:=2*b+1+1)))

theorem odd_sigma_sq {y : ℕ} (hy : Odd y) :
    Odd (sigma 1 (y^2)) := by
  have hy0 : y ≠ 0 := by
    intro e
    simp [e] at hy
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hy0)]
  simp only [mul_one]
  apply odd_finset_prod
  intro q hq
  have hq_dvd : q ∣ y^2 := Nat.dvd_of_mem_primeFactors hq
  have hq_odd : Odd q := by
    obtain ⟨s,hs⟩ := hq_dvd
    have hyo : Odd (y^2) := hy.pow
    rw [hs] at hyo
    exact (Nat.odd_mul.mp hyo).1
  have hk : (y^2).factorization q = 2*(y.factorization q) := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, two_nsmul, two_mul]
  change Odd (geom q ((y^2).factorization q))
  rw [hk]
  exact geom_evenexp_odd hq_odd _

theorem exponent_one_bound {y p : ℕ} (hy : Odd y) (hy1 : 1 < y)
    (hp : p.Prime) (hpo : Odd p) (hcop : y.Coprime p)
    (hd : p ∣ sigma 1 (sigma 1 ((y*p)^2))) :
    2 * (p : ℤ) ≤ ((sigma 1 (y^2) : ℕ) : ℤ)^2 * (((sigma 1 (y^2) : ℕ) : ℤ)^2-1) := by
  let A := sigma 1 (y^2)
  have hAodd : Odd A := odd_sigma_sq hy
  have hAC : sigma 1 ((y*p)^2) = A*(p^2+p+1) := by
    rw [mul_pow, (isMultiplicative_sigma (k:=1)).map_mul_of_coprime ((hcop.pow_left 2).pow_right 2),
      sigma_sq_prime hp]
  have hy0 : y^2 ≠ 0 := pow_ne_zero _ (by omega)
  have hYle : y^2 ≤ A := by
    change y^2 ≤ sigma 1 (y^2)
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hy0⟩)
  have hy2 : 2 ≤ y := by omega
  have hyQuad : 4 ≤ y*y := Nat.mul_le_mul hy2 hy2
  have hySq : 1 < y^2 := by rw [pow_two]; omega
  have hA : 1 < A := hySq.trans_le hYle
  rw [hAC] at hd
  change 2*(p:ℤ) ≤ (A:ℤ)^2*((A:ℤ)^2-1)
  simpa only [pow_two] using cofactor_envelope hp hpo hA hAodd hd

end OddSigmaCofactorBridgeV1

#print axioms OddSigmaCofactorBridgeV1.sigma_sq_prime
#print axioms OddSigmaCofactorBridgeV1.geom_dvd_sigma
#print axioms OddSigmaCofactorBridgeV1.cofactor_envelope
#print axioms OddSigmaCofactorBridgeV1.geom_evenexp_odd
#print axioms OddSigmaCofactorBridgeV1.odd_sigma_sq
#print axioms OddSigmaCofactorBridgeV1.exponent_one_bound
