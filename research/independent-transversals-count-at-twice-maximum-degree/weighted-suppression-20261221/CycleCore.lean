import Std

namespace DeeperCycle
variable {α : Type}

theorem sum_ge_length_mul_const (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, b ≤ f x) :
    xs.length * b ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h₀ := h x (by simp)
      have h₁ : ∀ y ∈ xs, b ≤ f y := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      simpa [List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add h₀ (ih h₁)

theorem weighted_sum (xs : List α) (ways w : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, b ≤ ways x) :
    b * (xs.map w).sum ≤ (xs.map (fun x => ways x * w x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h₀ := Nat.mul_le_mul_right (w x) (h x (by simp))
      have h₁ : ∀ y ∈ xs, b ≤ ways y := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      simpa [Nat.mul_add] using Nat.add_le_add h₀ (ih h₁)

def pathWays (q : Nat) : List (Nat → Nat → Bool) → Nat → Nat
  | [], _ => 1
  | edge :: rest, x => (((List.range q).filter (edge x)).map (pathWays q rest)).sum

theorem path_ways_lower (d : Nat) (es : List (Nat → Nat → Bool))
    (hs : ∀ edge ∈ es, ∀ x : Nat, d ≤ ((List.range (2*d)).filter (edge x)).length)
    (root : Nat) :
    d ^ es.length ≤ pathWays (2*d) es root := by
  induction es generalizing root with
  | nil => simp [pathWays]
  | cons edge es ih =>
      have tl : ∀ e ∈ es, ∀ x : Nat, d ≤ ((List.range (2*d)).filter (e x)).length := by
        intro e he x
        exact hs e (List.mem_cons_of_mem edge he) x
      have hd := hs edge (by simp) root
      let z := (List.range (2*d)).filter (edge root)
      have hz : z.length * d ^ es.length ≤ (z.map (pathWays (2*d) es)).sum :=
        sum_ge_length_mul_const z _ _ (fun x _ => ih tl x)
      have hi : d ^ (edge :: es).length ≤ z.length * d ^ es.length := by
        simpa [z, List.length_cons, Nat.pow_succ, Nat.mul_comm] using (Nat.mul_le_mul_right (d ^ es.length) hd)
      exact Nat.le_trans hi hz

theorem cycle_fiber_arithmetic (d k : Nat) (edgesL edgesR : Nat)
    (h : edgesL + edgesR ≤ 2*d*d) :
    2*d^(k+2) ≤ d^k * (4*d*d - edgesL - edgesR) := by
  have h₂ : 2*d*d ≤ 4*d*d - edgesL - edgesR := by
    rw [show 4*d*d = (2*d*d) + (2*d*d) from calc
      4*d*d = (2+2)*d*d := rfl
      _ = (2*d*d) + (2*d*d) := by rw [Nat.add_mul, Nat.add_mul]]
    omega
  have h₃ := Nat.mul_le_mul_left (d^k) h₂
  simpa [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h₃

theorem dual_fibers_aggregate (xs ys : List α) (waysL waysR wL wR : α → Nat)
    (d k edgesL edgesR C : Nat)
    (hdeg : edgesL + edgesR ≤ 2*d*d)
    (sumL : (xs.map wL).sum = 2*d*d - edgesL)
    (sumR : (ys.map wR).sum = 2*d*d - edgesR)
    (eachL : ∀ x ∈ xs, d^k ≤ waysL x)
    (eachR : ∀ y ∈ ys, d^k ≤ waysR y)
    (lift : (xs.map (fun x => waysL x*wL x)).sum
          + (ys.map (fun y => waysR y*wR y)).sum ≤ C) :
    2*d^(k+2) ≤ C := by
  have hsub : (2*d*d - edgesL) + (2*d*d - edgesR) = 4*d*d - edgesL - edgesR := by
    rw [show 4*d*d = (2*d*d) + (2*d*d) from calc
      4*d*d = (2+2)*d*d := rfl
      _ = (2*d*d) + (2*d*d) := by rw [Nat.add_mul, Nat.add_mul]]
    omega
  apply Nat.le_trans (cycle_fiber_arithmetic d k edgesL edgesR hdeg)
  rw [←hsub, Nat.mul_add, ←sumL, ←sumR]
  exact Nat.le_trans
    (Nat.add_le_add (weighted_sum xs waysL wL _ eachL) (weighted_sum ys waysR wR _ eachR)) lift

end DeeperCycle

#print axioms DeeperCycle.path_ways_lower
#print axioms DeeperCycle.dual_fibers_aggregate

