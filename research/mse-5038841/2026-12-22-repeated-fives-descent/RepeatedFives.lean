import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Ring.Parity

namespace RepeatedFives

set_option exponentiation.threshold 5000
set_option maxRecDepth 12000

def cap (S c d u v D B T : ℕ) : Prop :=
  S ^ D * u ^ T < c ^ D * d ^ B * v ^ T

theorem power_caps :
    cap 10000000 4956007 2 1 2 4000 3971 80 ∧
    cap 10000000 5066141 2 3001 2000 4000 3971 80 ∧
    cap 10000000 984625 10 1 5 4000 3971 80 ∧
    cap 10000000 1959378 5 1 5 4000 3971 80 ∧
    cap 10000000 10081490 1 3001 2000 4000 3971 80 := by
  unfold cap
  decide

theorem strict_caps :
    cap 100000 34349 2 1 2 24 21 16 ∧
    cap 100000 71465 2 3001 2000 24 21 16 ∧
    cap 100000 4561 10 1 5 24 21 16 ∧
    cap 100000 8365 5 1 5 24 21 16 ∧
    cap 100000 131067 1 3001 2000 24 21 16 := by
  unfold cap
  decide

def weightPower (i : ℕ) : ℕ :=
  [100000,102529,102760,101826,103230,100370,103602,103369,100819,104075][i]!

def weightStrict (i : ℕ) : ℕ :=
  [1000,2706,2867,1906,3464,1203,3761,3551,1312,4544][i]!

def rowPayment (W : ℕ → ℕ) (A B C D E : ℕ) (i : Fin 10) : ℕ :=
  let r := i.val % 5
  let sumK := W 5 + W 6 + W 7 + W 8 + W 9
  if i.val < 5 then
    A * W ((3 * r) % 5) +
      if r = 0 then C * sumK else B * W ((9 * r + 3) % 5)
  else if r = 0 then D * sumK else E * W ((9 * r + 3) % 5)

theorem power_rows : ∀ i : Fin 10,
    rowPayment weightPower 4956007 5066141 984625 1959378 10081490 i <
      10000000 * weightPower i.val := by decide

theorem strict_rows : ∀ i : Fin 10,
    rowPayment weightStrict 34349 71465 4561 8365 131067 i <
      100000 * weightStrict i.val := by decide

theorem payload_checks :
    (∀ i : Fin 10, 100000 ≤ weightPower i.val) ∧
    (∀ i : Fin 10, 1000 ≤ weightStrict i.val) ∧
    List.sum (List.map weightPower [0,1,2,3,4]) = 510345 ∧
    List.sum (List.map weightStrict [0,1,2,3,4]) = 11943 ∧
    510345 ^ 4000 * 2 ^ 3971 < 1100000 ^ 4000 ∧
    11943 ^ 8 * 2 ^ 7 < 22000 ^ 8 ∧
    50000 ^ 16 ≥ 1000 ^ 25 ∧ 3971 * 5 + 16 * 9 = 19999 := by decide

theorem split_mod5 (u : ℕ) (a : ℕ) (ha : a % 5 ≠ 0) (s : Fin 5) :
    ∃! j : Fin 5, (u + 2 * a * j.val) % 5 = s.val := by
  let a5 : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
  let u5 : Fin 5 := ⟨u % 5, Nat.mod_lt _ (by decide)⟩
  have he : ∀ aa uu ss : Fin 5, aa.val ≠ 0 →
      ∃ j : Fin 5, (uu.val + 2 * aa.val * j.val) % 5 = ss.val := by decide
  have hu : ∀ aa uu ss j k : Fin 5, aa.val ≠ 0 →
      (uu.val + 2 * aa.val * j.val) % 5 = ss.val →
      (uu.val + 2 * aa.val * k.val) % 5 = ss.val → j = k := by decide
  have eq (j : Fin 5) : (u5.val + 2 * a5.val * j.val) % 5 =
      (u + 2 * a * j.val) % 5 := by
    change (u % 5 + 2 * (a % 5) * j.val) % 5 = _
    have hm : (2 * (a % 5) * j.val) % 5 = (2 * a * j.val) % 5 := by
      rw [Nat.mul_mod (2 * (a % 5)) j.val 5, Nat.mul_mod (2 * a) j.val 5,
        Nat.mul_mod 2 (a % 5) 5, Nat.mul_mod 2 a 5, Nat.mod_mod]
    rw [Nat.add_mod (u % 5) _ 5, Nat.add_mod u _ 5, Nat.mod_mod, hm]
  obtain ⟨j, hj⟩ := he a5 u5 s ha
  refine ⟨j, ?_, ?_⟩
  · change (u + 2 * a * j.val) % 5 = _
    rwa [← eq j]
  · intro k hk
    apply hu a5 u5 s k j ha _ hj
    rw [eq k]
    exact hk

theorem u_even (x a e j : ℕ) :
    (x + 5 * a * (2 * j + e)) / 2 =
      (x + 5 * a * e) / 2 + 5 * a * j := by
  rw [show x + 5 * a * (2 * j + e) = (x + 5 * a * e) + 2 * (5 * a * j) by ring]
  omega

theorem u_odd_no5 (x a e j : ℕ) :
    (3 * (x + 5 * a * (2 * j + e)) + 1) / 2 =
      (3 * (x + 5 * a * e) + 1) / 2 + 5 * (3 * a) * j := by
  rw [show 3 * (x + 5 * a * (2 * j + e)) + 1 =
    (3 * (x + 5 * a * e) + 1) + 2 * (5 * (3 * a) * j) by ring]
  omega

theorem u_div5 (x a e t j : ℕ) :
    (x + 5 * a * (2 * (5 * j + t) + e)) / 5 =
      (x + 5 * a * (2 * t + e)) / 5 + 10 * a * j := by
  rw [show x + 5 * a * (2 * (5 * j + t) + e) =
    (x + 5 * a * (2 * t + e)) + 5 * (10 * a * j) by ring]
  omega

theorem k_div5 (x a t j : ℕ) :
    (x + 10 * a * (5 * j + t)) / 5 =
      (x + 10 * a * t) / 5 + 10 * a * j := by
  rw [show x + 10 * a * (5 * j + t) =
    (x + 10 * a * t) + 5 * (10 * a * j) by ring]
  omega

theorem k_odd_no5 (x a j : ℕ) :
    (3 * (x + 10 * a * j) + 1) / 2 =
      (3 * x + 1) / 2 + 5 * (3 * a) * j := by
  rw [show 3 * (x + 10 * a * j) + 1 =
    (3 * x + 1) + 2 * (5 * (3 * a) * j) by ring]
  omega

theorem u_parity (x a j : ℕ) (ha : a % 2 = 1) :
    (x + 5 * a * j) % 2 = (x + j) % 2 := by
  calc
    _ = (x % 2 + (5 * a * j) % 2) % 2 := Nat.add_mod ..
    _ = (x % 2 + j % 2) % 2 := by rw [Nat.mul_mod (5*a) j 2, Nat.mul_mod 5 a 2, ha]; norm_num
    _ = _ := (Nat.add_mod ..).symm

theorem k_parity (x a j : ℕ) :
    (x + 10 * a * j) % 2 = x % 2 := by
  rw [show 10*a*j = 2*(5*a*j) by ring]
  omega

theorem u_residue5 (x a j : ℕ) : (x + 5 * a * j) % 5 = x % 5 := by
  rw [show 5*a*j = 5*(a*j) by ring]
  omega

theorem k_residue5 (x a j : ℕ) : (x + 10 * a * j) % 5 = x % 5 := by
  rw [show 10*a*j = 5*(2*a*j) by ring]
  omega

theorem residueEven (x : ℕ) (h : x % 2 = 0) :
    (x / 2) % 5 = (3 * (x % 5)) % 5 := by omega

theorem residueOdd (x : ℕ) (h : x % 2 = 1) :
    ((3*x+1) / 2) % 5 = (9 * (x % 5) + 3) % 5 := by omega

theorem div5_parity (x : ℕ) (h : x % 5 = 0) :
    (x/5) % 2 = x % 2 := by omega

theorem unique_window {a b X M : ℕ} (h1 : 0 < a) (h2 : 0 < b)
    (ha : a ≤ X) (hb : b ≤ X) (hM : X ≤ M) (hm : a % M = b % M) : a = b := by
  by_cases h3 : a < M
  · rw [Nat.mod_eq_of_lt h3] at hm
    by_cases h4 : b < M
    · rwa [Nat.mod_eq_of_lt h4] at hm
    · have hh : b = M := by omega
      rw [hh, Nat.mod_self] at hm
      omega
  · have hh : a = M := by omega
    by_cases h4 : b < M
    · rw [hh, Nat.mod_self, Nat.mod_eq_of_lt h4] at hm
      omega
    · omega

def Prow (i : ℕ) : List (ℕ × ℕ) :=
  let r := i % 5
  if i < 5 then
    ((3*r) % 5, 5) :: if r=0 then [(5,1),(6,1),(7,1),(8,1),(9,1)] else [((9*r+3)%5,5)]
  else if r=0 then [(5,2),(6,2),(7,2),(8,2),(9,2)] else [((9*r+3)%5,10)]

def stationaryNumerator (i : ℕ) : ℕ := [16,24,22,12,16,2,2,2,2,2][i]!

theorem stochastic : ∀ i : Fin 10,
    ((Prow i.val).map Prod.snd).sum = 10 := by decide

theorem stationary : ∀ s : Fin 10,
    ((List.range 10).map (fun r => stationaryNumerator r *
      (((Prow r).filter (fun e => e.1 == s.val)).map Prod.snd).sum)).sum =
      10 * stationaryNumerator s.val := by decide

def allocationRefines (xs ys : List ℝ) : Prop :=
  ∃ (pre post fresh : List ℝ) (old : ℝ),
    xs = pre ++ (old :: post) ∧ ys = pre ++ fresh ++ post ∧ fresh.sum ≤ old

theorem one_refinement {xs ys : List ℝ} (h : allocationRefines xs ys) :
    ys.sum ≤ xs.sum := by
  obtain ⟨pre, post, fresh, old, rfl, rfl, h⟩ := h
  simp only [List.sum_append, List.sum_cons]
  linarith

theorem many_refinements {xs ys : List ℝ} (h : Relation.ReflTransGen allocationRefines xs ys) :
    ys.sum ≤ xs.sum := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (one_refinement hstep).trans ih

theorem list_count {ws : List ℝ} {v : ℝ} (h : ∀ w ∈ ws, v ≤ w) :
    (ws.length : ℝ) * v ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : v ≤ w := h w (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    simp only [List.length_cons, Nat.cast_succ, List.sum_cons]
    linarith

def allowed (m k : ℕ) : Prop :=
  (Even m ∧ k = m / 2) ∨ (Odd m ∧ 5 ∣ m ∧ k = m / 5) ∨ (Odd m ∧ k = 3 * m + 1)

theorem literal_half {x : ℕ} (hx : x % 2 = 0) : allowed x (x/2) := by
  left
  refine ⟨⟨x/2, ?_⟩, rfl⟩
  omega

theorem literal_five {x : ℕ} (h₂ : x % 2 = 1) (h₅ : x % 5 = 0) :
    allowed x (x/5) := by
  right
  left
  refine ⟨⟨x/2, ?_⟩, ⟨x/5, ?_⟩, rfl⟩ <;> omega

theorem literal_odd_pair {x : ℕ} (hx : x % 2 = 1) :
    allowed x (3*x+1) ∧ allowed (3*x+1) ((3*x+1)/2) := by
  constructor
  · exact Or.inr (Or.inr ⟨⟨x/2, by omega⟩, rfl⟩)
  · apply literal_half
    omega

end RepeatedFives
