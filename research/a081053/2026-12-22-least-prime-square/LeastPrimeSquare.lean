import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

namespace LeastPrimeSquare
open scoped BigOperators

def Rep (n q : ℕ) : Prop :=
  q.Prime ∧ ∃ p : ℕ, p.Prime ∧ n = p + q ^ 2

def IsLeastRoot (n q : ℕ) : Prop :=
  Rep n q ∧ ∀ r < q, ¬ Rep n r

def Admissible (n : ℕ) : Prop :=
  Even n ∧ n % 3 ≠ 1 ∧ ¬ IsSquare n

theorem square_mod_four (m : ℕ) : (m ^ 2) % 4 = 0 ∨ (m ^ 2) % 4 = 1 := by
  have h := Nat.mod_lt m (by decide : 0 < 4)
  rw [pow_two, Nat.mul_mod]
  interval_cases hm : m % 4 <;> norm_num

theorem nonsquare_of_four_mod_two {n : ℕ} (h : n % 4 = 2) : ¬ IsSquare n := by
  rintro ⟨m, hm⟩
  rw [← pow_two] at hm
  rcases square_mod_four m with H | H <;> omega

theorem admissible_four_mod_two {n : ℕ} (hf : n % 4 = 2) (ht : n % 3 ≠ 1) :
    Admissible n := by
  refine ⟨Nat.even_iff.mpr (by omega), ht, nonsquare_of_four_mod_two hf⟩

theorem no_smaller_of_dvd {n q r : ℕ} (hn : q ^ 2 ≤ n) (hrq : r < q)
    (hrn : r ∣ n) : ¬ Rep n r := by
  rintro ⟨hr, p, hp, hp_eq⟩
  have hr_sq : r ∣ r ^ 2 := by rw [pow_two]; exact dvd_mul_right _ _
  have hdiv : r ∣ p := (Nat.dvd_add_iff_left hr_sq).2 (hp_eq ▸ hrn)
  have hpr := (Nat.prime_dvd_prime_iff_eq hr hp).mp hdiv
  have hs := Nat.pow_le_pow_left (show r+1 ≤ q by omega) 2
  have hrpos := hr.pos
  nlinarith [show (r+1)^2 = r^2+2*r+1 by ring]

theorem rep_two_iff_even {n : ℕ} (hn : Even n) : Rep n 2 ↔ n = 6 := by
  constructor
  · rintro ⟨_, p, hp, hnp⟩
    rcases hp.eq_two_or_odd with h | h
    · omega
    · have hv := Nat.even_iff.mp hn
      omega
  · rintro rfl
    exact ⟨Nat.prime_two, 2, Nat.prime_two, by decide⟩

theorem three_progression {p : ℕ} (hp : p.Prime) (hmod : p ≡ 5 [MOD 12]) :
    Admissible (p+9) ∧ IsLeastRoot (p+9) 3 := by
  have hm : p % 12 = 5 := by simpa [Nat.ModEq] using hmod
  have hf : (p+9) % 4 = 2 := by omega
  have ht : (p+9) % 3 = 2 := by omega
  have ha := admissible_four_mod_two hf (show (p+9)%3 ≠ 1 by omega)
  refine ⟨ha, ⟨Nat.prime_three, p, hp, by norm_num⟩, ?_⟩
  intro r h hr
  have hr2 : r = 2 := by have := hr.1.two_le; omega
  subst r
  have z := (rep_two_iff_even ha.1).mp hr
  omega

def smallOddPrimes (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => r.Prime ∧ r ≠ 2)

def oddPrimorial (q : ℕ) : ℕ := ∏ r ∈ smallOddPrimes q, r

theorem oddPrimorial_odd (q : ℕ) : Odd (oddPrimorial q) := by
  unfold oddPrimorial
  have hmem : ∀ r ∈ smallOddPrimes q, Odd r := by
    intro r hr
    have hh := (Finset.mem_filter.mp hr).2
    rcases hh.1.eq_two_or_odd with h | h
    · exact (hh.2 h).elim
    · exact Nat.odd_iff.mpr h
  generalize hs : smallOddPrimes q = S at *
  clear hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hrs ih =>
    rw [Finset.prod_insert hrs]
    exact (hmem r (Finset.mem_insert_self ..)).mul
      (ih (fun s hS => hmem s (Finset.mem_insert_of_mem hS)))

theorem smaller_prime_dvd (q r : ℕ) (hr : r.Prime) (h : r < q) :
    r ∣ 2 * oddPrimorial q := by
  by_cases h2 : r = 2
  · subst r
    exact dvd_mul_right _ _
  · have hm : r ∈ smallOddPrimes q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hr, h2⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hm) 2

theorem coprime_primorial {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    q.Coprime (2 * (2 * oddPrimorial q)) := by
  have h2 : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr fun h =>
    (by omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  refine h2.mul_right (h2.mul_right (Nat.coprime_prod_right_iff.mpr ?_))
  intro r hr
  obtain ⟨hlt, hp, _⟩ := Finset.mem_filter.mp hr
  exact hq.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.ne_of_lt (Finset.mem_range.mp hlt)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm

theorem primorial_progression {q p : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hp : p.Prime)
    (hm : (p+q^2) ≡ 2 * oddPrimorial q [MOD 2 * (2 * oddPrimorial q)]) :
      Admissible (p+q^2) ∧ IsLeastRoot (p+q^2) q := by
  let A := oddPrimorial q
  change (p+q^2) ≡ 2 * A [MOD 2 * (2 * A)] at hm
  have hodd : A % 2 = 1 := Nat.odd_iff.mp (oddPrimorial_odd q)
  have hfour : 4 ∣ 2 * (2 * A) := ⟨A, by omega⟩
  have hf : (p+q^2) % 4 = 2 := by
    have hx := hm.of_dvd hfour
    unfold Nat.ModEq at hx
    omega
  have hdA : 3 ∣ 2*A := smaller_prime_dvd q 3 Nat.prime_three hq3
  have hd3 : 3 ∣ 2 * (2*A) := hdA.trans (dvd_mul_left _ _)
  have ht : (p+q^2) % 3 = 0 := by
    have hx := hm.of_dvd hd3
    unfold Nat.ModEq at hx
    rwa [Nat.dvd_iff_mod_eq_zero.mp hdA] at hx
  refine ⟨admissible_four_mod_two hf (by omega), ⟨hq, p, hp, rfl⟩, ?_⟩
  intro r hrq hr
  have hd : r ∣ 2*A := smaller_prime_dvd q r hr.1 hrq
  have hd' : r ∣ 2*(2*A) := hd.trans (dvd_mul_left _ _)
  have hmr := hm.of_dvd hd'
  unfold Nat.ModEq at hmr
  rw [Nat.dvd_iff_mod_eq_zero.mp hd] at hmr
  exact no_smaller_of_dvd (by omega) hrq (Nat.dvd_iff_mod_eq_zero.mpr hmr) hr

theorem primorial_residue_unit {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) :
    IsUnit ((2 * oddPrimorial q : ℕ) -
      (q : ZMod (2 * (2 * oddPrimorial q))) ^ 2) := by
  let A := oddPrimorial q
  change IsUnit ((↑(2*A) : ZMod (2*(2*A))) - (q : ZMod (2*(2*A)))^2)
  have hqu : IsUnit (q : ZMod (2*(2*A))) := (ZMod.isUnit_iff_coprime ..).2 (coprime_primorial hq hq3)
  have hnil : IsNilpotent (↑(2*A) : ZMod (2*(2*A))) := by
    refine ⟨2, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨A, by ring⟩
  rw [sub_eq_add_neg, add_comm]
  exact hnil.isUnit_add_left_of_commute (hqu.pow 2).neg (Commute.all ..)

theorem least_root_arbitrarily_large (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) (B : ℕ) :
    ∃ n > B, Admissible n ∧ IsLeastRoot n q := by
  by_cases hq3 : q = 3
  · subst q
    have hc : Nat.Coprime 5 12 := by decide
    obtain ⟨p, hB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (by decide : 12 ≠ 0) hc
    exact ⟨p+9, by omega, three_progression hp hmod⟩
  · have hqgt : 3 < q := by omega
    let A := oddPrimorial q
    have hodd := (oddPrimorial_odd q).pos
    have : NeZero (2 * (2*A)) := ⟨by change 2*(2*oddPrimorial q) ≠ 0; omega⟩
    obtain ⟨p, hB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      (primorial_residue_unit hq hqgt) B
    refine ⟨p+q^2, by omega, primorial_progression hq hqgt hp ?_⟩
    refine (ZMod.natCast_eq_natCast_iff ..).mp ?_
    push_cast
    rw [hmod]
    push_cast
    ring

theorem infinitely_many_least_roots (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) :
    {n : ℕ | Admissible n ∧ IsLeastRoot n q}.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨n, hn, h⟩ := least_root_arbitrarily_large q hq hq2 B
  exact ⟨n, h, hn⟩

theorem seven_not_six_square (q : ℕ) : (q^2) % 7 ≠ 6 := by
  have h := Nat.mod_lt q (by decide : 0 < 7)
  rw [pow_two, Nat.mul_mod]
  interval_cases hm : q % 7 <;> norm_num

theorem three_nonzero_square {q : ℕ} (hq : q.Prime) (h : q ≠ 3) : (q^2) % 3 = 1 := by
  have hmod : q % 3 ≠ 0 := by
    intro he
    have hd := Nat.dvd_iff_mod_eq_zero.mpr he
    exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
  have z := Nat.mod_lt q (by decide : 0 < 3)
  rw [pow_two, Nat.mul_mod]
  interval_cases hm : q % 3 <;> simp_all

theorem forbidden_mod42 (k : ℕ) (hk : 1 ≤ k) (q : ℕ) : ¬ Rep (42*k+16) q := by
  rintro ⟨hq, p, hp, z⟩
  by_cases h : q=3
  · subst q
    have hm : p % 7 = 0 := by norm_num at z; omega
    have hd : 7 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hm
    have hp7 := (Nat.prime_dvd_prime_iff_eq (p := 7) (by decide) hp).mp hd
    omega
  · have hq3 := three_nonzero_square hq h
    have hm : p % 3 = 0 := by omega
    have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hm
    have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    have hm7 : q^2 % 7 = 6 := by omega
    exact seven_not_six_square q hm7

theorem odd_prime_bitmap_shift {n q p : ℕ} (hq : Odd q) (hp : Odd p)
    (hn : n = p + q^2) : n / 2 = (p-1)/2 + (q^2+1)/2 := by
  have hq2 : Odd (q^2) := by simpa [pow_two] using hq.mul hq
  have hm1 := Nat.odd_iff.mp hp
  have hm2 := Nat.odd_iff.mp hq2
  omega

#print axioms square_mod_four
#print axioms nonsquare_of_four_mod_two
#print axioms admissible_four_mod_two
#print axioms no_smaller_of_dvd
#print axioms rep_two_iff_even
#print axioms three_progression
#print axioms oddPrimorial_odd
#print axioms smaller_prime_dvd
#print axioms coprime_primorial
#print axioms primorial_progression
#print axioms primorial_residue_unit
#print axioms least_root_arbitrarily_large
#print axioms infinitely_many_least_roots
#print axioms seven_not_six_square
#print axioms three_nonzero_square
#print axioms forbidden_mod42
#print axioms odd_prime_bitmap_shift
end LeastPrimeSquare
