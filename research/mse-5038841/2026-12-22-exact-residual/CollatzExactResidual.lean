
import Mathlib.Logic.Relation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
open Relation

namespace CollatzOptional5

def Legal (m k : ℕ) : Prop :=
  (Even m ∧ k = m / 2) ∨ (Odd m ∧ 5 ∣ m ∧ k = m / 5) ∨
    (Odd m ∧ k = 3 * m + 1)

def val (x : ℕ × ℕ) (q : ℕ) := x.1 * q + x.2

def go (a : ℕ × ℕ) (q : Nat) : Option (ℕ × ℕ) :=
  if q = 0 then
    if a.1 % 2 = 0 ∧ a.2 % 2 = 0 then some (a.1 / 2, a.2 / 2) else none
  else if q = 1 then
    if a.1 % 2 = 0 ∧ a.2 % 2 = 1 ∧ a.1 % 5 = 0 ∧ a.2 % 5 = 0
    then some (a.1 / 5, a.2 / 5) else none
  else
    if a.1 % 2 = 0 ∧ a.2 % 2 = 1 then some (3 * a.1, 3 * a.2 + 1) else none

def run (a : ℕ × ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => some a
  | b :: bs => (go a b).bind fun x => run x bs

theorem val_mod {a : ℕ × ℕ} {d : ℕ} (q : ℕ) (h : a.1 % d = 0) : val a q % d = a.2 % d := by
  rw [val, Nat.add_mod, Nat.mul_mod, h]
  simp

theorem val_div {a : ℕ × ℕ} {d : ℕ} (q : ℕ) (hd : 0 < d)
    (h1 : a.1 % d = 0) : val (a.1/d, a.2/d) q = val a q / d := by
  have he : d*(a.1/d) = a.1 := by
    have h := Nat.mod_add_div a.1 d
    rw [h1, zero_add] at h
    exact h
  change a.1/d*q + a.2/d = (a.1*q + a.2)/d
  nth_rw 2 [← he]
  rw [Nat.mul_assoc, Nat.mul_add_div hd]

theorem go_sound {a b : ℕ × ℕ} {i : ℕ} (h : go a i = some b) (q : ℕ) :
    Legal (val a q) (val b q) := by
  unfold go at h
  split at h
  · split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst b
    exact Or.inl ⟨Nat.even_iff.2 (by rw [val_mod q ‹a.1 % 2 = 0 ∧ a.2 % 2 = 0›.1]; exact ‹a.1 % 2 = 0 ∧ a.2 % 2 = 0›.2),
      val_div q (by decide) ‹a.1 % 2 = 0 ∧ a.2 % 2 = 0›.1⟩
  · split at h
    · split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
      subst b
      rcases ‹a.1 % 2 = 0 ∧ a.2 % 2 = 1 ∧ a.1 % 5 = 0 ∧ a.2 % 5 = 0› with ⟨h2a,h2b,h5a,h5b⟩
      exact Or.inr (Or.inl ⟨Nat.odd_iff.2 ((val_mod q h2a).trans h2b),
        Nat.dvd_iff_mod_eq_zero.2 ((val_mod q h5a).trans h5b), val_div q (by decide) h5a⟩)
    · split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
      subst b
      rcases ‹a.1 % 2 = 0 ∧ a.2 % 2 = 1› with ⟨h2a,h2b⟩
      refine Or.inr (Or.inr ⟨Nat.odd_iff.2 ((val_mod q h2a).trans h2b), ?_⟩)
      simp [val, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]

theorem run_sound {a b : ℕ × ℕ} {w : List ℕ} (h : run a w = some b) (q : ℕ) :
    ReflTransGen Legal (val a q) (val b q) := by
  induction w generalizing a with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst b
    exact .refl
  | cons i w ih =>
    cases hgo : go a i with
    | none => simp [run,hgo] at h
    | some c =>
      simp only [run,hgo,Option.bind_some] at h
      exact .head (go_sound hgo q) (ih h)

def tab : List (ℕ × List ℕ) := [
  (39, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (79, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (199, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (207, [2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (219, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (287, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,0]),
  (347, [2,0,2,0,0,2,0,2,0,2,0,0,2,0,0,0]),
  (351, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (367, [2,0,2,0,2,0,2,0,0,2,0,2,0,0,0,0]),
  (379, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (431, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (507, [2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (551, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (559, [2,0,2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (591, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (607, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (667, [2,0,2,0,0,2,0,2,0,2,0,2,0,0,2,0,1]),
  (687, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (711, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (839, [2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (847, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (859, [2,0,2,0,0,2,0,2,0,2,0,0,2,0,0,1]),
  (927, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,0]),
  (987, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (991, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (999, [2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0]),
  (1071, [2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (1119, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (1147, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (1191, [2,0,2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (1199, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (1311, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,0]),
  (1319, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (1359, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (1479, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (1487, [2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (1499, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (1567, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (1599, [2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0]),
  (1631, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (1659, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (1711, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (1759, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,0,0]),
  (1787, [2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (1831, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (1839, [2,0,2,0,2,0,2,0,0,2,0,0,2,0,0,0]),
  (1871, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (1887, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (1947, [2,0,2,0,0,2,0,2,0,2,0,2,0,0,0,0]),
  (1967, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (1991, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (1999, [2,0,2,0,2,0,2,0,0,0,2,0,2,0,0,0]),
  (2079, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (2119, [2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (2127, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (2139, [2,0,2,0,0,2,0,2,0,2,0,0,2,0,1]),
  (2267, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (2271, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,0,1]),
  (2351, [2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (2367, [2,0,2,0,2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (2399, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (2427, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (2471, [2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0]),
  (2479, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (2599, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (2631, [2,0,2,0,2,0,0,2,0,0,2,0,2,0,0,0]),
  (2639, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (2751, [2,0,2,0,2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (2759, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (2767, [2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (2779, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (2847, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,1]),
  (2911, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (2939, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (2991, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (3067, [2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (3111, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (3119, [2,0,2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (3151, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (3167, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (3247, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (3271, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (3359, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,0]),
  (3399, [2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (3407, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (3419, [2,0,2,0,0,2,0,2,0,2,0,0,2,0,0,0]),
  (3439, [2,0,2,0,2,0,2,0,0,2,0,2,0,0,0,0]),
  (3487, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,0]),
  (3547, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (3551, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (3579, [2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0]),
  (3631, [2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (3647, [2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0]),
  (3679, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (3707, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (3751, [2,0,2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (3759, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (3807, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,0,0]),
  (3879, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (3887, [2,0,2,0,2,0,2,0,0,2,0,0,2,0,0,0]),
  (3919, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (4039, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (4047, [2,0,2,0,2,0,2,0,0,0,2,0,1]),
  (4059, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (4071, [2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0]),
  (4127, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (4191, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (4207, [2,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (4219, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (4271, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (4347, [2,0,2,0,0,2,0,2,0,0,2,0,1]),
  (4391, [2,0,2,0,2,0,0,2,0,2,0,0,0]),
  (4399, [2,0,2,0,2,0,2,0,0,2,0,0,2,0,0,1]),
  (4431, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (4447, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (4519, [2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0]),
  (4527, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (4551, [2,0,2,0,2,0,0,2,0,0,2,0,0]),
  (4671, [2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0]),
  (4679, [2,0,2,0,2,0,0,2,0,0,2,0,1]),
  (4687, [2,0,2,0,2,0,2,0,0,0,2,0,0]),
  (4699, [2,0,2,0,0,2,0,2,0,2,0,0,2,0,1]),
  (4827, [2,0,2,0,0,2,0,2,0,2,0,0,0]),
  (4831, [2,0,2,0,2,0,2,0,2,0,0,0,2,0,0,0]),
  (4839, [2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,1]),
  (4911, [2,0,2,0,2,0,2,0,0,2,0,0,1]),
  (4959, [2,0,2,0,2,0,2,0,2,0,0,0,0]),
  (4987, [2,0,2,0,0,2,0,2,0,0,2,0,0]),
  (5019, [2,0,2,0,0,2,0,2,0,2,0,2,0,0,0,0]),
  (5031, [2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,1]),
  (5039, [2,0,2,0,2,0,2,0,0,2,0,0,0]),
  (5071, [2,0,2,0,2,0,2,0,0,0,2,0,2,0,0,0])]

def check (r : ℕ) (w : List ℕ) : Bool :=
  match run (5120,r) w with
  | some (a,b) => decide (a ≤ 5120 ∧ 0 < b ∧ b < r)
  | none => false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
theorem tabCheck : tab.all (fun p => check p.1 p.2) = true := by decide

theorem covered {n : ℕ} (hm : n % 5120 ∈ tab.map Prod.fst) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Legal n m := by
  rcases List.mem_map.1 hm with ⟨⟨r,w⟩, hr, hnr⟩
  have hc := (List.all_eq_true.1 tabCheck) (r,w) hr
  change check r w = true at hc
  change r = n % 5120 at hnr
  cases he : run (5120,r) w with
  | none => simp [check, he] at hc
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [check, he, decide_eq_true_eq] at hc
    let q := n/5120
    have hn : val (5120,r) q = n := by
      change 5120 * (n/5120) + r = n
      rw [hnr, Nat.add_comm, Nat.mod_add_div]
    refine ⟨val (a,b) q, ?_, ?_, ?_⟩
    · unfold val
      omega
    · have hm := Nat.mul_le_mul_right q hc.1
      rw [← hn]
      change a*q+b < 5120*q+r
      omega
    · rw [← hn]
      exact run_sound he q

def closedClasses : List ℕ := [199,207,219,351,431,507,551,559]

def residual : List ℕ := [27,31,39,47,71,79,127,159,191,199,207,219,231,239,287,319,347,351,359,367,379,431,447,479,507,511,539,551,559,591,607,639]

def lifts (base : List ℕ) : List ℕ :=
  base.flatMap (fun r => (List.range 8).map (fun j => r + 640*j))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem closedCovered : (lifts closedClasses).all (fun r => decide (r ∈ tab.map Prod.fst)) = true := by decide

theorem closed {n : ℕ} (h : n % 640 ∈ closedClasses) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Legal n m := by
  have he : n % 5120 % 640 = n % 640 := Nat.mod_mod_of_dvd n (by decide)
  have hl : n % 5120 < 5120 := Nat.mod_lt _ (by decide)
  have hj : n % 5120 / 640 < 8 := by omega
  apply covered
  apply of_decide_eq_true
  apply (List.all_eq_true.1 closedCovered)
  rw [lifts,List.mem_flatMap]
  refine ⟨n % 640, h, List.mem_map.2 ⟨n % 5120 / 640, List.mem_range.2 hj, ?_⟩⟩
  rw [← he, Nat.mod_add_div]

end CollatzOptional5

#print axioms CollatzOptional5.tabCheck
#print axioms CollatzOptional5.covered
#print axioms CollatzOptional5.closed

namespace CollatzOptional5

def Steps : ℕ → ℕ → ℕ → Prop
  | 0, x, y => y = x
  | k+1, x, y => ∃ z, Legal x z ∧ Steps k z y

def Safe (x : ℕ) : Prop := x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 4

instance (x : ℕ) : Decidable (Safe x) := by unfold Safe; infer_instance

theorem safe_step {x z : ℕ} (h : Safe x) (hz : 2*z = 3*x+1) : Safe z := by
  unfold Safe at *
  rcases h with h|h|h
  · right; left; omega
  · left; omega
  · right; right; omega

theorem even_forced {x o : ℕ} (hx : x % 2 = 0) (h : Legal x o) : o = x/2 := by
  rcases h with ⟨_,h⟩ | ⟨h,_,_⟩ | ⟨h,_⟩
  · exact h
  · have h' := Nat.odd_iff.1 h; omega
  · have h' := Nat.odd_iff.1 h; omega

theorem odd_forced {x o : ℕ} (hx : x % 2 = 1) (h5 : x % 5 ≠ 0)
    (h : Legal x o) : o = 3*x+1 := by
  rcases h with ⟨h,_⟩ | ⟨_,h,_⟩ | ⟨_,h⟩
  · have h' := Nat.even_iff.1 h; omega
  · exact False.elim (h5 (Nat.dvd_iff_mod_eq_zero.1 h))
  · exact h

theorem tail_locked {k x u l y : ℕ} (hd : x+1 = 2^k*u) (hs : Safe x)
    (hl : l ≤ 2*k) (hp : Steps l x y) : x ≤ y := by
  induction k generalizing x u l y with
  | zero =>
    have e : l = 0 := by omega
    subst l
    change y = x at hp
    omega
  | succ k ih =>
    have hA : x+1 = 2*(2^k*u) := by rw [hd, pow_succ']; ring
    have ho : x % 2 = 1 := by omega
    have h5 : x % 5 ≠ 0 := by unfold Safe at hs; omega
    cases l with
    | zero =>
      change y = x at hp
      omega
    | succ l =>
      rcases hp with ⟨o,hoL,hpost⟩
      have hie := odd_forced ho h5 hoL
      subst o
      cases l with
      | zero =>
        change y = 3*x+1 at hpost
        omega
      | succ l =>
        rcases hpost with ⟨z,hzL,hpost⟩
        have he : (3*x+1)%2=0 := by omega
        have hh := even_forced he hzL
        have hB : 2*z = 3*x+1 := by omega
        have hDeq : z+1 = 2^k * (3*u) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2^k) 3, Nat.mul_assoc]
          omega
        have hm := ih hDeq (safe_step hs hB) (by omega) hpost
        omega

theorem pow_two_lift (a b min k : ℕ) (ha : Odd a) :
    ∃ q ≥ min, 2^k ∣ a*q+b := by
  induction k with
  | zero => exact ⟨min, le_rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨q,hq,t,ht⟩
    have hao := Nat.odd_iff.1 ha
    by_cases ht2 : t%2=0
    · refine ⟨q,hq,t/2,?_⟩
      have hT : t = 2*(t/2) := by omega
      calc
        a*q+b = 2^k*t := ht
        _ = 2^k * (2*(t/2)) := congrArg (fun z => 2^k*z) hT
        _ = 2^(k+1)*(t/2) := by rw [pow_succ]; ring
    · refine ⟨q+2^k, le_trans hq (Nat.le_add_right _ _), (t+a)/2, ?_⟩
      have hT : t+a = 2*((t+a)/2) := by omega
      calc
        a*(q+2^k)+b = (a*q+b)+2^k*a := by ring
        _ = 2^k*(t+a) := by rw [ht, Nat.mul_add]
        _ = 2^k * (2*((t+a)/2)) := congrArg (fun z => 2^k*z) hT
        _ = 2^(k+1)*((t+a)/2) := by rw [pow_succ]; ring

end CollatzOptional5

#print axioms CollatzOptional5.tail_locked
#print axioms CollatzOptional5.pow_two_lift

namespace CollatzOptional5

def Above (M a : ℕ × ℕ) : Prop := M.1 ≤ a.1 ∧ M.2 ≤ a.2

instance (M a : ℕ × ℕ) : Decidable (Above M a) := by unfold Above; infer_instance

theorem val_le {M a : ℕ × ℕ} (h : Above M a) (q : ℕ) : val M q ≤ val a q :=
  Nat.add_le_add (Nat.mul_le_mul_right q h.1) h.2

def fgo (a : ℕ × ℕ) (i : ℕ) : Option (ℕ × ℕ) :=
  if i = 0 then go a 0
  else if a.1 % 5 = 0 ∧ a.2 % 5 ≠ 0 then go a 2 else none

def frun (M : ℕ × ℕ) (a : ℕ × ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => if Above M a then some a else none
  | i::w => if Above M a then (fgo a i).bind (fun b => frun M b w) else none

theorem fgo_unique {a b : ℕ × ℕ} {i : ℕ}
    (h : fgo a i = some b) {q z : ℕ} (hz : Legal (val a q) z) : z = val b q := by
  unfold fgo at h
  split at h
  · have hl := go_sound h q
    simp only [go, ↓reduceIte] at h
    split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
    rename_i h2
    have he : val a q % 2 = 0 := (val_mod q h2.1).trans h2.2
    exact (even_forced he hz).trans (even_forced he hl).symm
  · split at h
    · rename_i h5
      have hl := go_sound h q
      simp only [go, show ¬ (2:ℕ)=0 by decide, show ¬ (2:ℕ)=1 by decide, ↓reduceIte] at h
      split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
      rename_i h2
      have ho : val a q % 2 = 1 := (val_mod q h2.1).trans h2.2
      have hv5 : val a q % 5 ≠ 0 := by rw [val_mod q h5.1]; exact h5.2
      exact (odd_forced ho hv5 hz).trans (odd_forced ho hv5 hl).symm
    · simp at h

theorem frun_lock {M a b : ℕ × ℕ} {w : List ℕ} (h : frun M a w = some b)
    (q B : ℕ)
    (hend : ∀ l y, l ≤ B → Steps l (val b q) y → val M q ≤ y) :
    ∀ l y, l ≤ B + w.length → Steps l (val a q) y → val M q ≤ y := by
  induction w generalizing a with
  | nil =>
    simp only [frun] at h
    split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst b
    simpa using hend
  | cons i w ih =>
    simp only [frun] at h
    split at h
    · rename_i hav
      cases hgo : fgo a i with
      | none => simp [hgo] at h
      | some c =>
        simp only [hgo, Option.bind_some] at h
        intro l y hl hp
        cases l with
        | zero =>
          change y = val a q at hp
          rw [hp]
          exact val_le hav q
        | succ l =>
          rcases hp with ⟨z,hz,hpost⟩
          rw [fgo_unique hgo hz] at hpost
          exact ih h l y (by simp only [List.length_cons] at hl; omega) hpost
    · simp at h

structure Seed where
  r : ℕ
  M : ℕ
  s : ℕ
  v : ℕ
  w : List ℕ

def ftab : List Seed := [
  ⟨27, 640, 27, 4, [2,0,2,0,0]⟩,
  ⟨31, 640, 31, 1, [2,0,2,0,2,0,2,0,2,0,0]⟩,
  ⟨39, 640, 39, 0, [2,0,2,0,2,0,0,2,0,2,0,0]⟩,
  ⟨47, 640, 47, 0, [2,0,2,0,2,0,2,0,0,2,0,0]⟩,
  ⟨71, 640, 71, 1, [2,0,2,0,2,0,0,2,0,0]⟩,
  ⟨79, 640, 79, 1, [2,0,2,0,2,0,2,0,0,0]⟩,
  ⟨127, 640, 127, 7, []⟩,
  ⟨159, 640, 159, 1, [2,0,2,0,2,0,2,0,2,0,0]⟩,
  ⟨191, 1280, 831, 0, [2,0,2,0,2,0,2,0,2,0,2,0,0,0]⟩,
  ⟨231, 640, 231, 3, [2,0,2,0,2,0,0]⟩,
  ⟨239, 640, 239, 2, [2,0,2,0,2,0,2,0,0]⟩,
  ⟨319, 640, 319, 0, [2,0,2,0,2,0,2,0,2,0,2,0,0]⟩,
  ⟨347, 640, 347, 0, [2,0,2,0,0,2,0,2,0,2,0,0]⟩,
  ⟨359, 640, 359, 3, [2,0,2,0,2,0,0]⟩,
  ⟨367, 640, 367, 2, [2,0,2,0,2,0,2,0,0]⟩,
  ⟨379, 640, 379, 1, [2,0,2,0,0,2,0,2,0,0]⟩,
  ⟨447, 640, 447, 0, [2,0,2,0,2,0,2,0,2,0,2,0,0]⟩,
  ⟨479, 640, 479, 0, [2,0,2,0,2,0,2,0,2,0,0,0]⟩,
  ⟨511, 640, 511, 7, []⟩,
  ⟨539, 640, 539, 4, [2,0,2,0,0]⟩,
  ⟨591, 640, 591, 1, [2,0,2,0,2,0,2,0,0,0]⟩,
  ⟨607, 640, 607, 0, [2,0,2,0,2,0,2,0,2,0,0,0]⟩,
  ⟨639, 640, 639, 7, []⟩]

def validSeed (S : Seed) : Bool :=
  match frun (S.M,S.s) (S.M,S.s) S.w with
  | none => false
  | some (a,b) => decide (0 < S.M ∧ S.M % 640 = 0 ∧ S.s % 640 = S.r ∧
      a % 5 = 0 ∧ Safe b ∧
      a % (2^S.v) = 0 ∧ (a/2^S.v) % 2 = 1 ∧ (b+1) % (2^S.v) = 0)

theorem ftab_check : ftab.all validSeed = true := by decide

theorem obstruction_one (S : Seed) (hS : validSeed S = true) (N K : ℕ) :
    ∃ n ≥ N, n % 640 = S.r ∧ ∀ l y, l ≤ K → Steps l n y → n ≤ y := by
  cases hfrun : frun (S.M,S.s) (S.M,S.s) S.w with
  | none => simp [validSeed,hfrun] at hS
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [validSeed, hfrun, decide_eq_true_eq] at hS
    rcases hS with ⟨hM,hm,hs,ha5,hb5,ha,hodd,hb⟩
    let d := 2^S.v
    have hae : d * (a/d) = a := by
      have h := Nat.mod_add_div a d
      change a % d = 0 at ha
      rw [ha, zero_add] at h
      exact h
    have hbe : d * ((b+1)/d) = b+1 := by
      have h := Nat.mod_add_div (b+1) d
      change (b+1) % d = 0 at hb
      rw [hb, zero_add] at h
      exact h
    obtain ⟨q,hq,u,hu⟩ := pow_two_lift (a/d) ((b+1)/d) N K (Nat.odd_iff.2 hodd)
    refine ⟨val (S.M,S.s) q, ?_, ?_, ?_⟩
    · have hmul := Nat.mul_le_mul_right q (show 1 ≤ S.M by omega)
      change N ≤ S.M*q+S.s
      simpa using show N ≤ S.M*q+S.s by simp only [one_mul] at hmul; omega
    · rw [val_mod q hm]; exact hs
    · refine fun l y hl hp =>
        frun_lock hfrun q (2*K) (fun j z hj hz => ?_) l y (by omega) hp
      have htail : val (a,b) q + 1 = 2^K * (d*u) := by
        change a*q+b+1 = _
        calc
          a*q+b+1 = a*q+(b+1) := by omega
          _ = d*(a/d)*q+d*((b+1)/d) := by rw [hae,hbe]
          _ = d*((a/d)*q+(b+1)/d) := by ring
          _ = _ := by rw [hu]; ring
      have hsafe : Safe (val (a,b) q) := by
        unfold Safe at *
        rw [val_mod q ha5]
        exact hb5
      have hv : Above (S.M,S.s) (a,b) := by
        have haux : ∀ {A C E : ℕ × ℕ} {W : List ℕ},
            frun A C W = some E → Above A E := by
          intro A C E W
          induction W generalizing C with
          | nil =>
            unfold frun
            split <;> simp_all
            intro h; subst E; assumption
          | cons i w ih =>
            unfold frun
            split
            · cases hgo : fgo C i with
              | none => simp
              | some D =>
                simp only [Option.bind_some]
                exact ih
            · simp
        exact haux hfrun
      exact (val_le hv q).trans (tail_locked htail hsafe hj hz)

theorem obstructed {r : ℕ} (h : r ∈ ftab.map Seed.r) (N K : ℕ) :
    ∃ n ≥ N, n % 640 = r ∧ ∀ l y, l ≤ K → Steps l n y → n ≤ y := by
  rcases List.mem_map.1 h with ⟨S,hS,hr⟩
  exact hr ▸ obstruction_one S (List.all_eq_true.1 ftab_check S hS) N K

def splitClasses : List ℕ := closedClasses ++ [287] ++ ftab.map Seed.r

theorem partitionCheck : residual.all (fun r => decide (r ∈ splitClasses)) = true ∧
    splitClasses.all (fun r => decide (r ∈ residual)) = true ∧ splitClasses.Nodup := by decide

theorem partition (r : ℕ) : r ∈ residual ↔
    r ∈ closedClasses ∨ r = 287 ∨ r ∈ ftab.map Seed.r := by
  constructor
  · intro h
    have hc := of_decide_eq_true (List.all_eq_true.1 partitionCheck.1 r h)
    simpa [splitClasses, or_assoc] using hc
  · intro h
    have hc : r ∈ splitClasses := by simpa [splitClasses, or_assoc] using h
    exact of_decide_eq_true (List.all_eq_true.1 partitionCheck.2.1 r hc)

end CollatzOptional5
#print axioms CollatzOptional5.ftab_check
#print axioms CollatzOptional5.obstructed
#print axioms CollatzOptional5.partition

namespace CollatzOptional5

def Descent (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Legal n m

def checkAt (M r : ℕ) (w : List ℕ) : Bool :=
  match run (M,r) w with
  | some (a,b) => decide (a ≤ M ∧ 0 < b ∧ b < r)
  | none => false

theorem checkedAt_sound {M n r w}
    (h : checkAt M r w = true) (hr : r = n % M) : Descent n := by
  cases he : run (M,r) w with
  | none => simp [checkAt,he] at h
  | some pair =>
    rcases pair with ⟨a,b⟩
    simp only [checkAt,he,decide_eq_true_eq] at h
    let q := n/M
    have hn : val (M,r) q = n := by
      change M*(n/M)+r = n
      rw [hr, Nat.add_comm, Nat.mod_add_div]
    refine ⟨val (a,b) q, ?_, ?_, ?_⟩
    · unfold val
      omega
    · have hmul := Nat.mul_le_mul_right q h.1
      rw [← hn]
      change a*q+b < M*q+r
      omega
    · rw [← hn]
      exact run_sound he q

structure Round where
  d : ℕ
  leftover : List ℕ
  certs : List (ℕ × List ℕ)

def oneCheck (M : ℕ) (old : List ℕ) (R : Round) : Bool :=
  decide (0 < M ∧ 0 < R.d) &&
  R.certs.all (fun p => checkAt (M*R.d) p.1 p.2) &&
  (old.flatMap fun r => (List.range R.d).map fun j => r+M*j).all
    (fun r => decide (r ∈ R.leftover ∨ r ∈ R.certs.map Prod.fst))

theorem round_sound {M n old R} (h : oneCheck M old R = true)
    (hmem : n % M ∈ old) : Descent n ∨ n % (M*R.d) ∈ R.leftover := by
  simp only [oneCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hM,hd⟩,hCert⟩,hLift⟩
  let q := n % (M*R.d)
  have hq : q < M*R.d := Nat.mod_lt _ (Nat.mul_pos hM hd)
  have hm : q % M = n % M := Nat.mod_mod_of_dvd n (dvd_mul_right _ _)
  have hj : q / M < R.d := (Nat.div_lt_iff_lt_mul hM).2 (by rwa [Nat.mul_comm])
  have hrepr : n % M + M*(q/M) = q := by rw [← hm, Nat.mod_add_div]
  have Hmem : q ∈ old.flatMap (fun r => (List.range R.d).map (fun j => r+M*j)) := by
    exact List.mem_flatMap.2 ⟨n%M,hmem,List.mem_map.2 ⟨q/M,List.mem_range.2 hj,hrepr⟩⟩
  have hqq := of_decide_eq_true (List.all_eq_true.1 hLift q Hmem)
  rcases hqq with hL|hG
  · exact Or.inr hL
  · rcases List.mem_map.1 hG with ⟨⟨r,w⟩,hr,he⟩
    exact Or.inl (checkedAt_sound (List.all_eq_true.1 hCert (r,w) hr) he)

def pipelineCheck (M : ℕ) (old : List ℕ) : List Round → Bool
  | [] => true
  | R::rs => oneCheck M old R && pipelineCheck (M*R.d) R.leftover rs

def front (M : ℕ) (old : List ℕ) : List Round → ℕ × List ℕ
  | [] => (M,old)
  | R::rs => front (M*R.d) R.leftover rs

theorem pipeline_sound {n M old W} (h : pipelineCheck M old W = true)
    (hmem : n % M ∈ old) : Descent n ∨ n % (front M old W).1 ∈ (front M old W).2 := by
  induction W generalizing M old with
  | nil => exact Or.inr hmem
  | cons R rs ih =>
    simp only [pipelineCheck, Bool.and_eq_true] at h
    rcases round_sound h.1 hmem with hG|hL
    · exact Or.inl hG
    · exact ih h.2 hL

def rounds287 : List Round := [
  ⟨2, [287, 927], []⟩,
  ⟨2, [287, 2207], [(1567, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,1]),
    (927, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,0])]⟩,
  ⟨2, [2207, 4767], [(287, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,0]),
    (2847, [2,0,2,0,2,0,2,0,2,0,0,2,0,0,0,1])]⟩,
  ⟨2, [7327, 4767, 9887], [(2207, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,2,0,0,0])]⟩,
  ⟨2, [15007, 9887], [(7327, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,1,2,0,0,0]),
    (17567, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,2,0,0,2,0,0]),
    (4767, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,1]),
    (20127, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,1,2,0,0])]⟩,
  ⟨5, [55967, 76447, 96927, 50847], [(15007, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,1]),
    (35487, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,1]),
    (9887, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,2,0,1]),
    (30367, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,1,1]),
    (71327, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,1,2,0,1]),
    (91807, [2,0,2,0,2,0,2,0,2,0,0,2,0,1,1])]⟩,
  ⟨2, [50847, 153247], [(55967, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,0]),
    (158367, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,1]),
    (76447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,1]),
    (178847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,0]),
    (96927, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,0]),
    (199327, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,0,0,1])]⟩,
  ⟨2, [50847, 255647, 153247], [(358047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,1,2,0,2,0,0,0])]⟩,
  ⟨2, [50847, 255647, 665247, 153247], [(460447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,0,1]),
    (562847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,1,2,0,0,1])]⟩,
  ⟨2, [1074847, 665247, 1484447], [(50847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,0,0,0]),
    (870047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,0,0,1]),
    (255647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,0]),
    (153247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,1]),
    (972447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,0])]⟩,
  ⟨2, [1074847, 665247, 2303647, 3122847], [(2713247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,0]),
    (1484447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,1,2,0,2,0,0,0])]⟩,
  ⟨2, [1074847, 4351647, 665247, 3942047, 2303647, 3122847], [(5580447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,1]),
    (6399647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,1])]⟩,
  ⟨2, [7628447, 4351647, 10905247, 665247, 7218847, 3942047, 8857247], [(1074847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,2,0,0,0]),
    (10495647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,0]),
    (2303647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,1]),
    (3122847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,1]),
    (9676447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,0])]⟩,
  ⟨2, [7628447, 4351647, 24012447, 665247, 13772447, 7218847, 17049247], [(20735647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,2,0,0,2,0,0]),
    (17458847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,0]),
    (10905247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,1]),
    (20326047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,2,0,0,0]),
    (3942047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,0]),
    (8857247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,0,0]),
    (21964447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,0,1])]⟩,
  ⟨2, [33842847, 4351647, 665247, 13772447, 39986847, 7218847, 17049247, 43263647], [(7628447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,2,0,0,0,0]),
    (30566047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,2,0,0]),
    (24012447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,0,1]),
    (50226847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,0,0]),
    (26879647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,1]),
    (33433247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,1])]⟩,
  ⟨2, [86271647, 4351647, 56780447, 665247, 66201247, 39986847, 92415647, 69478047, 43263647, 95692447], [(33842847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,2,0,0,0,2,0,1]),
    (53094047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,1]),
    (13772447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,0]),
    (7218847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,1]),
    (59647647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,0,0]),
    (17049247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,2,0,0,0])]⟩,
  ⟨2, [4351647, 56780447, 161638047, 66201247, 171058847, 39986847, 144844447, 92415647, 197273247, 69478047, 174335647, 148121247, 95692447], [(86271647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,2,0,0,0,2,0,0,0]),
    (191129247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,2,0,0,0,2,0,0,1]),
    (109209247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,2,0,2,0,0,0]),
    (665247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,0,1]),
    (105522847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,0,0,0,0]),
    (43263647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,0]),
    (200550047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,1])]⟩,
  ⟨2, [214066847, 56780447, 266495647, 371353247, 66201247, 275916447, 380774047, 39986847, 249702047, 144844447, 354559647, 406988447, 69478047, 384050847, 357836447], [(4351647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,2,0,2,0,0,2,0,0]),
    (161638047, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,2,0,2,0,2,0,0,0]),
    (171058847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,0,0]),
    (92415647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,2,0,0,0,0]),
    (302130847, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,1,2,0,0]),
    (197273247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,1,2,0,0,1]),
    (279193247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,1,2,0,0,2,0,2,0,0,2,0,0,0]),
    (174335647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,2,0,0,0,0]),
    (148121247, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,0,2,0,0]),
    (95692447, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,0,1]),
    (305407647, [2,0,2,0,2,0,2,0,2,0,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,0,2,0,0,0,2,0,0,2,0,0,0])]⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem rounds287_verified : pipelineCheck 640 [287] rounds287 = true := by decide

def rem287 : List ℕ := [214066847,56780447,266495647,371353247,66201247,275916447,380774047,39986847,249702047,144844447,354559647,406988447,69478047,384050847,357836447]

theorem rounds287_front : front 640 [287] rounds287 = (419430400,rem287) := by decide

theorem descent287 {n : ℕ} (h : n % 640 = 287) (hr : n % 419430400 ∉ rem287) : Descent n := by
  have H := pipeline_sound rounds287_verified (n:=n) (by simpa using h)
  rw [rounds287_front] at H
  exact Or.resolve_right H hr

end CollatzOptional5
#print axioms CollatzOptional5.rounds287_verified
#print axioms CollatzOptional5.descent287

namespace CollatzOptional5

def Hcore : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 640 ∈ ftab.map Seed.r → Descent n

def H287 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 640 = 287 → n % 419430400 ∈ rem287 → Descent n

theorem reduceExactResidual (h1 : Hcore) (h2 : H287) :
    ∀ n : ℕ, 1000 ≤ n → n % 640 ∈ residual →
      ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Legal n m := by
  intro n hn hr
  rcases (partition _).1 hr with h|h|h
  · exact closed h
  · by_cases hv : n % 419430400 ∈ rem287
    · exact h2 n hn h hv
    · exact descent287 h hv
  · exact h1 n hn h

end CollatzOptional5
#print axioms CollatzOptional5.reduceExactResidual
