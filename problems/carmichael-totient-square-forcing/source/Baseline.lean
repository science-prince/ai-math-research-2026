/-
VERBATIM THIRD-PARTY COMPARISON, NOT OUR CONTRIBUTION.
Helpers by @steveDOTdigital, upstream PR #16221, Apache-2.0.
Extracted from main f70148c36acdff7c98869ad65a7601efb1686dac,
blob 993df18be10b044d17fd7a5e74ba6bd68e405fa7.
Only imports/namespace and an explicit same-target wrapper are adapted.
-/
import FormalConjectures.Wikipedia.CarmichaelTotient

/-! Verbatim helper closure with a wrapper for an identical comparison target. -/
open CarmichaelTotient Nat
namespace CarmichaelBaseline

theorem totient_mul_retaining_primes (a b : ℕ)
    (support : ∀ q, q.Prime → q ∣ a → q ∣ b) :
    (a*b).totient = a*b.totient := by
  revert b support
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro b support
    have hb : p ∣ b := support p hp (dvd_mul_right p a)
    have hab : p ∣ a*b := dvd_mul_of_dvd_right hb a
    have hs : ∀ q, q.Prime → q ∣ a → q ∣ b :=
      fun q hq hqa ↦ support q hq (dvd_mul_of_dvd_right hqa p)
    simp only [Nat.mul_assoc,totient_mul_of_prime_of_dvd hp hab,ih b hs]

theorem forced_square {n d e r p : ℕ} (hn : 0 < n) (prime : p.Prime)
    (split : n = d*(e*r)) (cop : d.Coprime (e*r))
    (suppE : ∀ q, q.Prime → q ∣ e → q ∣ r) (factor : p-1 = e*d.totient)
    (suppP : ∀ q, q.Prime → q ∣ p-1 → q ∣ n) :
    CarmichaelTotientFor n ∨ p^2 ∣ n := by
  by_cases sq : p^2 ∣ n
  · exact Or.inr sq
  left
  have two := prime.two_le
  by_cases divides : p ∣ n
  · obtain ⟨k,hnk⟩ := divides
    have notDiv : ¬ p ∣ k := by
      rintro ⟨t,ht⟩
      exact sq ⟨t,by rw [hnk,ht]; ring⟩
    have kp : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [hnk,h,Nat.mul_zero] at hn
        omega
      · exact h
    have support (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : q ∣ k := by
      have qlt : q < p := by
        have := Nat.le_of_dvd (by omega : 0 < p-1) hd
        omega
      have qNot : ¬ q ∣ p := fun h ↦ (Nat.ne_of_lt qlt) ((Nat.dvd_prime_two_le prime hq.two_le).mp h)
      have div := suppP q hq hd
      rw [hnk] at div
      exact (hq.dvd_mul.mp div).resolve_left qNot
    refine ⟨(p-1)*k,Nat.ne_of_lt ?_,?_⟩
    · rw [hnk]
      exact Nat.mul_lt_mul_of_pos_right (by omega) kp
    · rw [hnk,totient_mul_retaining_primes _ _ support,
        totient_mul_of_prime_of_not_dvd prime notDiv]
  · have notDiv : ¬ p ∣ r :=
      fun hr ↦ divides (split ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr e) d)
    refine ⟨p*r,?_ ,?_⟩
    · intro eq
      exact divides (eq ▸ dvd_mul_right p r)
    · calc
        (p*r).totient = (p-1)*r.totient := totient_mul_of_prime_of_not_dvd prime notDiv
        _ = (d*(e*r)).totient := by
          rw [factor,totient_mul cop,totient_mul_retaining_primes _ _ suppE]
          ring
        _ = n.totient := congrArg Nat.totient split.symm


/-- Specialization of the existing helper to the exact independently chosen target. -/
theorem prime_square_forcing {n p : ℕ} (hn : 0 < n)
    (hunique : ¬ CarmichaelTotientFor n) (hp : Nat.Prime p)
    (hsquare : (p - 1) ^ 2 ∣ n) : p ^ 2 ∣ n := by
  obtain ⟨k, hk⟩ := hsquare
  apply (forced_square hn hp (d := 1) (e := p - 1) (r := (p - 1) * k)
    (by simpa [pow_two, mul_assoc] using hk) (coprime_one_left _) ?_ ?_ ?_).resolve_left hunique
  · intro q _ hq
    exact dvd_mul_of_dvd_left hq k
  · simp
  · intro q _ hq
    rw [hk, pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) k

end CarmichaelBaseline

example : ∀ {n p : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → Nat.Prime p →
    (p - 1) ^ 2 ∣ n → p ^ 2 ∣ n :=
  @_root_.CarmichaelBaseline.prime_square_forcing
#print axioms CarmichaelBaseline.prime_square_forcing
