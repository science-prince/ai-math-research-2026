import Std

namespace BookArithmetic

theorem list_sum_nonnegative (xs : List Rat) (h0 : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => simp <;> grind
  | cons a s ih =>
    rw [List.sum_cons]
    exact Rat.add_nonneg (h0 a (List.mem_cons_self ..))
      (ih (fun x hx => h0 x (List.mem_cons_of_mem a hx)))

theorem bonferroni (xs : List Rat)
    (h0 : ∀ x ∈ xs, 0 ≤ x) (h1 : ∀ x ∈ xs, x ≤ 1) :
    1-xs.sum ≤ (xs.map (fun x => 1-x)).prod := by
  induction xs with
  | nil => simp <;> grind
  | cons a s ih =>
    have ha0 := h0 a (List.mem_cons_self ..)
    have ha1 := h1 a (List.mem_cons_self ..)
    have hs0 : 0 ≤ s.sum := by
      apply list_sum_nonnegative
      intro x hx
      exact h0 x (List.mem_cons_of_mem a hx)
    have ih' := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
                   (fun x hx => h1 x (List.mem_cons_of_mem a hx))
    have h := Rat.mul_le_mul_of_nonneg_left ih' (show 0 ≤ 1-a by grind)
    have h' := Rat.mul_nonneg ha0 hs0
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    grind

theorem capped_product (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 2) :
    a*b ≤ (a+b)/2 := by
  have sq : 0 ≤ (a-b)*(a-b) := by
    by_cases h' : 0 ≤ a-b
    · exact Rat.mul_nonneg h' h'
    · have hh : 0 ≤ b-a := by grind
      have := Rat.mul_nonneg hh hh
      grind
  have bound := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ a+b by grind)
  grind

def squareCap (s : Rat) : Rat := if s ≤ 2 then s*s else 4+(s-2)*(s-2)

theorem squareCap_step (a total : Rat) (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (ht : 0 ≤ total) :
    a*a+squareCap total ≤ squareCap (a+total) := by
  unfold squareCap
  split <;> split
  · have H := Rat.mul_nonneg ha0 ht
    grind
  · have H : 0 ≤ (2-a)*(2-total) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · grind
  · have H : 0 ≤ a*(total-2) := Rat.mul_nonneg ha0 (by grind)
    grind

theorem capped_sum_squares (xs : List Rat)
    (h0 : ∀ x ∈ xs, 0 ≤ x) (h2 : ∀ x ∈ xs, x ≤ 2) :
    (xs.map (fun x => x*x)).sum ≤ squareCap xs.sum := by
  induction xs with
  | nil => simp [squareCap] <;> grind
  | cons a s ih =>
    have ha0 := h0 a (List.mem_cons_self ..)
    have ha2 := h2 a (List.mem_cons_self ..)
    have hs0 : 0 ≤ s.sum := by
      apply list_sum_nonnegative
      intro x hx
      exact h0 x (List.mem_cons_of_mem a hx)
    have hi := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
                   (fun x hx => h2 x (List.mem_cons_of_mem a hx))
    have H := squareCap_step a s.sum ha0 ha2 hs0
    simp only [List.map_cons, List.sum_cons]
    grind

theorem pole_max_large (r q a0 s : Rat) (hr : r ≤ 1) (hq : 0 ≤ q)
    (ha : 0 ≤ a0) (hs : s ≤ 1) (ht : r+q+a0 ≤ s) :
    2-s ≤ (2-r)*((2-q)*(1-a0)-(r-a0)) := by
  have M : 0 ≤ a0*q := Rat.mul_nonneg ha hq
  have B : 0 ≤ (1-r)*(2-r-q-a0+a0*q) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

theorem pole_max_small (r q a0 s : Rat) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hsmall : r ≤ a0) (hs : s ≤ 1) (ht : r+q+a0 ≤ s) :
    2-s ≤ (2-a0)*(1-r)*(2-q) := by
  have a2 : 0 ≤ 2-a0 := by grind
  have M := Rat.mul_nonneg hr hq
  have N : 0 ≤ (2-a0)*((1-r)*(2-q)-1) := Rat.mul_nonneg a2 (by grind)
  grind

theorem page_lower (p q : Rat) (hp2 : p ≤ 2)
    (hq2 : q ≤ 2) (hs : 3 ≤ p+q) :
    (3/4)*(p+q-2) ≤ p*q-(1+(p+q-2)*(p+q-2)/4) := by
  have L : 0 ≤ (2-p)*(2-q) := Rat.mul_nonneg (by grind) (by grind)
  have R : 0 ≤ (p+q-3)*(6-p-q) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem chord_reward (p q M : Rat) (hpq : 3 ≤ p+q) (hm : 0 ≤ M) :
    p*q ≤ p*q+(p+q-3)*M := by
  have H : 0 ≤ (p+q-3)*M := Rat.mul_nonneg (by grind) hm
  grind

/-- The remaining page factor after dropping all but the two largest spends. -/
theorem scale_product (xs : List Rat) (h0 : ∀ x ∈ xs, 0 ≤ x) (hs : xs.sum ≤ 1) :
    (2:Rat)^xs.length * (1-xs.sum/2) ≤ (xs.map (fun x => 2-x)).prod := by
  induction xs with
  | nil => simp <;> grind
  | cons a s ih =>
    have ha0 := h0 a (List.mem_cons_self ..)
    have hs0 : 0 ≤ s.sum := by
      apply list_sum_nonnegative
      intro x hx
      exact h0 x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons] at hs
    have hs1 : s.sum ≤ 1 := by grind
    have I := ih (fun x hx => h0 x (List.mem_cons_of_mem a hx)) hs1
    have H := Rat.mul_le_mul_of_nonneg_left I (show 0 ≤ 2-a by grind)
    have pos : 0 ≤ (2:Rat)^s.length := by
      exact Rat.pow_nonneg (a := 2) (by grind)
    have P := Rat.mul_nonneg ha0 hs0
    have Q := Rat.mul_nonneg P pos
    simp only [List.length_cons, List.map_cons, List.prod_cons, List.sum_cons,
      Rat.pow_succ]
    grind

theorem marked_threshold (k : Nat) :
    1 ≤ (2:Rat)^(3+k) * ((3/4):Rat)^(7+k) := by
  induction k with
  | zero => simp [Rat.pow_succ] <;> grind
  | succ k ih =>
    have H := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ (3/2:Rat) by grind)
    simp only [Nat.add_succ, Rat.pow_succ]
    grind

theorem sparse_marks :
    1 ≤ (2:Rat)^(3-3) * ((3/4):Rat)^0 ∧
    1 ≤ (2:Rat)^(4-3) * ((3/4):Rat)^2 ∧
    1 ≤ (2:Rat)^(5-3) * ((3/4):Rat)^4 := by
  simp [Rat.pow_succ] <;> grind

end BookArithmetic

#print axioms BookArithmetic.bonferroni
#print axioms BookArithmetic.capped_product
#print axioms BookArithmetic.capped_sum_squares
#print axioms BookArithmetic.pole_max_large
#print axioms BookArithmetic.pole_max_small
#print axioms BookArithmetic.page_lower
#print axioms BookArithmetic.chord_reward
#print axioms BookArithmetic.scale_product
#print axioms BookArithmetic.marked_threshold
#print axioms BookArithmetic.sparse_marks
