import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxRecDepth 2048
set_option maxHeartbeats 400000

namespace OddSigmaCyclotomic
open Finset

def gg (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => gg p n + p^n

theorem gg_eq (p n : ℕ) : gg p n = ∑ i ∈ range n, p^i := by
  induction n with
  | zero => simp [gg]
  | succ n ih => rw [gg, ih, sum_range_succ]

theorem gg_add (p m n : ℕ) : gg p (m+n) = gg p m + p^m * gg p n := by
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    rw [Nat.add_succ, gg, ih, gg, pow_add, Nat.mul_add]
    exact Nat.add_assoc _ _ _

theorem gg_blocks (p m n : ℕ) : gg p (m*n) = gg p m * gg (p^m) n := by
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    rw [Nat.mul_succ, gg_add, ih, gg, Nat.mul_add, pow_mul]
    ac_rfl

theorem gg_lt_cap (p n : ℕ) (hp : 1 < p) (hn : 2 ≤ n) :
    gg p (n+1) < (p+1)^n := by
  have he (j : ℕ) : gg p (j+1) = 1 + p * gg p j := by
    have h := gg_add p 1 j
    rw [Nat.add_comm 1 j] at h
    simpa only [gg, pow_zero, Nat.zero_add, pow_one] using h
  have hl (j : ℕ) : gg p (j+1) ≤ (p+1)^j := by
    induction j with
    | zero => simp [gg]
    | succ j ih =>
      rw [he (j+1), pow_succ]
      have H := Nat.mul_le_mul_left p ih
      have P : 0 < (p+1)^j := Nat.pow_pos (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      nlinarith only [H, P]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpw : 1 < (p+1)^(k+1) := by
    calc
      1 < p+1 := by omega
      _ = (p+1)^1 := by simp
      _ ≤ (p+1)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlast : gg p (k+2+1) < (p+1)^(k+2) := by
    rw [he (k+2), pow_succ, Nat.mul_add, Nat.mul_one]
    have H : p * gg p (k+2) ≤ p * (p+1)^(k+1) := Nat.mul_le_mul_left p (hl (k+1))
    nlinarith only [H, hpw]
  simpa [Nat.add_comm 2 k] using hlast

theorem exact_order {F : Type*} [Field F] (g : F) {l r : ℕ}
    (hl : Nat.Prime l) (hchar : (l : F) ≠ 0)
    (h0 : ∑ i ∈ range l, (g ^ l^r)^i = 0) :
    orderOf g = l^(r+1) := by
  have h1 : (g ^ l^r)^l = 1 := by
    have h := geom_sum_mul (g ^ l^r) l
    rw [h0, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have ht : g ^ l^r ≠ 1 := by
    intro e
    simp [e] at h0
    exact hchar h0
  have hpow : g ^ l^(r+1) = 1 := by
    simpa only [pow_succ l r, pow_mul] using h1
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one hpow)
  by_contra h
  have hk' : k ≤ r := by
    by_contra!
    have : k = r+1 := by omega
    exact h (e.trans (congrArg (fun j => l^j) this))
  have hd : orderOf g ∣ l^r := by
    rw [e]
    exact pow_dvd_pow l hk'
  exact ht (orderOf_dvd_iff_pow_eq_one.mp hd)

theorem pow_valuation_cost (l t : ℕ) (hl : 1 ≤ l) : 1+(l-1)*t ≤ l^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.mul_le_mul_right l ih
    have hl' : 1 + (l-1) = l := by omega
    rw [pow_succ, Nat.mul_succ]
    calc
      1 + ((l-1)*t + (l-1)) = (l-1)*t + l := by omega
      _ ≤ ((l-1)*t)*l + l := by
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
      _ = (1+(l-1)*t)*l := by ring
      _ ≤ l^t*l := h

theorem valuation_cost (l e v : ℕ) (hl : 1 ≤ l) (h : l^v ∣ e+1) : (l-1)*v ≤ e := by
  have A := Nat.le_of_dvd (by omega : 0 < e+1) h
  have B := pow_valuation_cost l v hl
  omega

theorem total_valuation_cost (l : ℕ) (hl : 1 ≤ l) (xs : List (ℕ × ℕ))
    (h : ∀ t ∈ xs, l^t.2 ∣ t.1+1) :
    (l-1)*(xs.map Prod.snd).sum ≤ (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (valuation_cost l t.1 t.2 hl (h t (by simp)))
      (ih (fun u hu => h u (by simp [hu])))

theorem prime_product_lower (b : ℕ) (xs : List (ℕ × ℕ))
    (h : ∀ t ∈ xs, b ≤ t.1) :
    b ^ (xs.map Prod.snd).sum ≤ (xs.map fun x => x.1^x.2).prod := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (h t (by simp)) _)
      (ih (fun u hu => h u (by simp [hu])))

theorem diagonal_contradiction (l a k y : ℕ) (hl : 3 ≤ l)
    (hk : (l-1)*a ≤ k) (hy : y < (l+1)^(2*a))
    (hc : (2*l+1)^k ≤ y) : False := by
  have h2 := (Nat.mul_le_mul_right a (by omega : 2 ≤ l-1)).trans hk
  have hm := Nat.pow_le_pow_left (by omega : l+1 ≤ 2*l+1) (2*a)
  have he := Nat.pow_le_pow_right (by omega : 0 < 2*l+1) h2
  exact hy.not_ge (hm.trans (he.trans hc))

theorem cubic_nonsquare {t s : ℕ} (ht : 0 < t) : t^2+t+1 ≠ s^2 := by
  intro e
  have A : t^2 < s^2 := by omega
  have B : s^2 < (t+1)^2 := by nlinarith only [e, ht]
  have hts : t < s := by
    by_contra!
    exact A.not_ge (Nat.pow_le_pow_left this 2)
  exact B.not_ge (Nat.pow_le_pow_left (by omega : t+1 ≤ s) 2)

theorem cubic_ramified_mod8_fixture : ∀ t s : Fin 8, t.val%2=1 →
    (t.val^2+t.val+1)%8=(3*s.val^2)%8 → t.val=1 := by decide +kernel

theorem numeric_large (a b : ℚ) (ha : a ≤ 35/96) (hb : b ≤ 17/16) : b*(13/12) < 2*(1-a) := by
  nlinarith only [ha, hb]

theorem numeric_thirteen : (13/12:ℚ)*(2188/2187) < 2*(1-31/72) := by norm_num

#print axioms gg_eq
#print axioms gg_blocks
#print axioms gg_lt_cap
#print axioms exact_order
#print axioms total_valuation_cost
#print axioms prime_product_lower
#print axioms diagonal_contradiction
#print axioms cubic_nonsquare
#print axioms cubic_ramified_mod8_fixture
#print axioms numeric_large
#print axioms numeric_thirteen
end OddSigmaCyclotomic
