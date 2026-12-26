import WiderGlobalUnsignedRankGateV1

/-! Generic paper-to-Lean interface for the exact finite mod-3 Fibonacci analysis.
This module has no finite case data and assumes actual certified lower Euler weights. -/
namespace WiderFibMod3DirectionBridgeV2
open scoped BigOperators
open WiderGlobalUnsignedRankGateV1 WiderRankWheelProductV1

private theorem fib_add_three (k : ℕ) :
    Nat.fib (k+3) = Nat.fib k + 2 * Nat.fib (k+1) := by
  have ha := @Nat.fib_add_two k
  have hb := @Nat.fib_add_two (k+1)
  change Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) at hb
  omega

theorem fib_even_at_multiple_three {n : ℕ} (hn : 3 ∣ n) : 2 ∣ Nat.fib n := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k+1) = 3*k+3 by omega, fib_add_three]
    exact dvd_add ih (dvd_mul_right 2 (Nat.fib (3*k+1)))

def ratioBand (n : ℕ) : Prop :=
  1618033 * Nat.fib n ≤ 1000000 * Nat.fib (n+1) ∧
  1000000 * Nat.fib (n+1) ≤ 1618035 * Nat.fib n

set_option maxHeartbeats 3000000 in
private theorem ratio_step {n : ℕ} (h : ratioBand n) : ratioBand (n+1) := by
  obtain ⟨h₁,h₂⟩ := h
  change (1618033 * Nat.fib (n+1) ≤ 1000000 * Nat.fib (n+2)) ∧
    (1000000 * Nat.fib (n+2) ≤ 1618035 * Nat.fib (n+1))
  rw [Nat.fib_add_two]
  have hlow := Nat.mul_le_mul_left 618033 h₂
  have hhigh := Nat.mul_le_mul_left 618035 h₁
  exact ⟨by omega, by omega⟩

private theorem ratio_of_offset (k : ℕ) : ratioBand (17+k) := by
  induction k with
  | zero =>
    unfold ratioBand
    decide +kernel
  | succ k ih =>
    simpa only [Nat.add_succ, Nat.succ_eq_add_one] using ratio_step ih

theorem ratio_from_seventeen {n : ℕ} (hn : 17 ≤ n) : ratioBand n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ratio_of_offset k

theorem known_euler_upper {m : ℕ} {U : Finset ℕ} (hU : U ⊆ m.primeFactors) :
    (m.totient : ℚ) ≤ (m : ℚ) * ∏ p∈U, eulerWeight p := by
  rw [Nat.totient_eq_mul_prod_factors]
  change (m : ℚ) * (∏ p∈m.primeFactors, eulerWeight p) ≤ (m : ℚ) * ∏ p∈U, eulerWeight p
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod_of_subset_of_le_one hU
      (fun p hp => eulerWeight_nonneg (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      (fun p _ _ => eulerWeight_le_one p)) (Nat.cast_nonneg _)

theorem half_upper_of_even {m : ℕ} (hm : m ≠ 0) (he : 2∣m) : (m.totient : ℚ) ≤ (m : ℚ)/2 := by
  have h2 : (2:ℕ) ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hm⟩
  have hU : ({2} : Finset ℕ) ⊆ m.primeFactors := Finset.singleton_subset_iff.mpr h2
  calc
    (m.totient : ℚ) ≤ (m : ℚ) * ∏ p∈({2}:Finset ℕ), eulerWeight p := known_euler_upper hU
    _ = (m : ℚ)/2 := by norm_num [eulerWeight,div_eq_mul_inv]

/-- The Euler factors can be rational intervals instead of exact totients. -/
theorem forward_from_weights {n : ℕ} {upper lower : ℚ}
    (hn : 17≤n) (hL0 : 0≤lower)
    (hL : (Nat.fib (n+1):ℚ)*lower ≤ ((Nat.fib (n+1)).totient : ℚ))
    (hU : ((Nat.fib n).totient : ℚ) ≤ (Nat.fib n : ℚ)*upper)
    (hG : upper < ((1618033:ℚ)/1000000)*lower) :
    (Nat.fib n).totient < (Nat.fib (n+1)).totient := by
  have hb : 1618033 * Nat.fib n ≤ 1000000 * Nat.fib (n+1) := (ratio_from_seventeen hn).1
  have hq : (1618033:ℚ)*(Nat.fib n:ℚ) ≤ (1000000:ℚ)*(Nat.fib (n+1):ℚ) := by exact_mod_cast hb
  have hr : ((1618033:ℚ)/1000000)*(Nat.fib n:ℚ) ≤ (Nat.fib (n+1):ℚ) := by linarith
  have hpN : 0<Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hp : 0<(Nat.fib n:ℚ) := by exact_mod_cast hpN
  have hl : ((Nat.fib n).totient:ℚ) < ((Nat.fib (n+1)).totient:ℚ) := by
    calc
      _ ≤ (Nat.fib n:ℚ)*upper := hU
      _ < (Nat.fib n:ℚ)*(((1618033:ℚ)/1000000)*lower) := mul_lt_mul_of_pos_left hG hp
      _ = (((1618033:ℚ)/1000000)*(Nat.fib n:ℚ))*lower := by ring
      _ ≤ (Nat.fib (n+1):ℚ)*lower := mul_le_mul_of_nonneg_right hr hL0
      _ ≤ _ := hL
  exact_mod_cast hl

theorem forward_mod3_from_lower {n : ℕ} {lower : ℚ}
    (hn : 17≤n) (h3 : 3∣n) (hL0 : 0≤lower)
    (hL : (Nat.fib (n+1):ℚ)*lower ≤ ((Nat.fib (n+1)).totient : ℚ))
    (hG : (1:ℚ)/2 < ((1618033:ℚ)/1000000)*lower) :
    (Nat.fib n).totient < (Nat.fib (n+1)).totient := by
  have hp : 0<Nat.fib n := Nat.fib_pos.mpr (by omega)
  have he : 2∣Nat.fib n := fib_even_at_multiple_three h3
  have hU := half_upper_of_even (ne_of_gt hp) he
  exact forward_from_weights (upper := (1:ℚ)/2) hn hL0 hL
    (by simpa only [div_eq_mul_inv, one_mul] using hU) hG

/-- Embed a finite rank product certificate without a factorisation assumption on the budget. -/
theorem rank_budget_product {m r B : ℕ} {S : Finset ℕ} (hb : 0<B)
    (hS : ∀ p∈S, p.Prime ∧ Hit p m ∧ rank p=r)
    (ds : List ℕ) (hds : ∀ d∈ds,0<d ∧ d<r)
    (G : List (ℕ×ℕ)) (hG : ∀ p∈S,∀ a∈G,a.1.Prime ∧ p≠a.1)
    (hEq : Nat.fib r=B*(fibLcm ds*(G.map (fun a => a.1^a.2)).prod)) :
    (∏ p∈S,p) ∣ B := by
  apply productDvdBudget hb
  intro p hp
  obtain ⟨hP,hM,hR⟩ := hS p hp
  exact ⟨hP,budgetFactor hP hM hR ds hds G (hG p hp) hEq⟩

/-- Glue the verified primitive rank budget into the existing minimum-prefix Euler bound. -/
theorem rank_prefix_lower {m r B c : ℕ} {S Q : Finset ℕ} (hb : 0<B) (hc : 1≤c)
    (hS : ∀ p∈S, p.Prime ∧ Hit p m ∧ rank p=r)
    (ds : List ℕ) (hds : ∀ d∈ds,0<d ∧ d<r)
    (G : List (ℕ×ℕ)) (hG : ∀ p∈S,∀ a∈G,a.1.Prime ∧ p≠a.1)
    (hEq : Nat.fib r=B*(fibLcm ds*(G.map (fun a => a.1^a.2)).prod))
    (cover : ∀ p∈S,p<c → p∈Q) (hQ : ∀ q∈Q,q≤c) (hQpos : ∀ q∈Q,1≤q)
    (boundary : B<c*(∏ q∈Q,q)) :
    (∏ q∈Q,eulerWeight q) ≤ ∏ p∈S,eulerWeight p := by
  exact tail_euler_from_product hc hb cover hQ hQpos
    (rank_budget_product hb hS ds hds G hG hEq) boundary

#print axioms fib_even_at_multiple_three
#print axioms ratio_from_seventeen
#print axioms known_euler_upper
#print axioms half_upper_of_even
#print axioms forward_from_weights
#print axioms forward_mod3_from_lower
#print axioms rank_budget_product
#print axioms rank_prefix_lower
end WiderFibMod3DirectionBridgeV2
