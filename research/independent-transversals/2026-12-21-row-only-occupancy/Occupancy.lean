import Std

namespace R72Occupancy

/-- A degree-three truncation that is submultiplicative over nonnegative sums. -/
def cubic (x : Rat) : Rat := 1 + x + (1/2 : Rat) * x^2 + (1/6 : Rat) * x^3

theorem cubic_pos (x : Rat) (hx : 0 ≤ x) : 0 < cubic x := by
  have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ 1/2 by grind) (Rat.pow_nonneg (n := 2) hx)
  have h3 := Rat.mul_nonneg (show (0 : Rat) ≤ 1/6 by grind) (Rat.pow_nonneg (n := 3) hx)
  unfold cubic
  grind

theorem cubic_submultiplicative (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cubic (x+y) ≤ cubic x * cubic y := by
  have nn (a b : Nat) (c : Rat) (hc : 0 ≤ c) :
      0 ≤ c * (x^a * y^b) :=
    Rat.mul_nonneg hc (Rat.mul_nonneg (Rat.pow_nonneg hx) (Rat.pow_nonneg hy))
  have h1 := nn 1 3 (1/6) (by grind)
  have h2 := nn 2 2 (1/4) (by grind)
  have h3 := nn 3 1 (1/6) (by grind)
  have h4 := nn 2 3 (1/12) (by grind)
  have h5 := nn 3 2 (1/12) (by grind)
  have h6 := nn 3 3 (1/36) (by grind)
  have he : cubic x * cubic y - cubic (x+y) =
      (1/6 : Rat) * (x^1*y^3) + (1/4 : Rat) * (x^2*y^2) + (1/6 : Rat) * (x^3*y^1) +
      (1/12 : Rat) * (x^2*y^3) + (1/12 : Rat) * (x^3*y^2) + (1/36 : Rat) * (x^3*y^3) := by
    unfold cubic
    grind
  grind

theorem one_trial (x : Rat) (hx : 0 ≤ x) :
    (1-x) * cubic x ≤ 1 := by
  have c2 := Rat.mul_nonneg (show (0 : Rat) ≤ 1/2 by grind) (Rat.pow_nonneg (n := 2) hx)
  have c3 := Rat.mul_nonneg (show (0 : Rat) ≤ 1/3 by grind) (Rat.pow_nonneg (n := 3) hx)
  have c4 := Rat.mul_nonneg (show (0 : Rat) ≤ 1/6 by grind) (Rat.pow_nonneg (n := 4) hx)
  have h : 1 - (1-x) * cubic x =
      (1/2 : Rat)*x^2 + (1/3 : Rat)*x^3 + (1/6 : Rat)*x^4 := by
    unfold cubic
    grind
  grind

def noHit : List Rat → Rat
  | [] => 1
  | a :: L => (1-a) * noHit L

theorem noHit_nonneg (L : List Rat) (hL : ∀ p ∈ L, p ≤ 1) :
    0 ≤ noHit L := by
  induction L with
  | nil => simp [noHit]; grind
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have h := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    exact Rat.mul_nonneg (by grind) h

private theorem list_sum_nonneg (L : List Rat) (hL : ∀ p ∈ L, 0 ≤ p) :
    0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hL a List.mem_cons_self
    have hb := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    rw [List.sum_cons]
    grind

theorem noHit_cubic (L : List Rat) (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1) :
    noHit L * cubic L.sum ≤ 1 := by
  induction L with
  | nil => simp [noHit, cubic]; grind
  | cons a L ih =>
    have ⟨ha0, ha1⟩ := hL a List.mem_cons_self
    have hr (p : Rat) (hp : p ∈ L) : 0 ≤ p ∧ p ≤ 1 := hL p (List.mem_cons_of_mem _ hp)
    have h0 := noHit_nonneg L (fun p hp => (hr p hp).2)
    have hs := list_sum_nonneg L (fun p hp => (hr p hp).1)
    have hm := cubic_submultiplicative a L.sum ha0 hs
    have ha : 0 ≤ 1-a := by grind
    have hb := Rat.mul_le_mul_of_nonneg_left hm (Rat.mul_nonneg ha h0)
    have hc := ih hr
    have hd := Rat.mul_nonneg h0 (Rat.le_of_lt (cubic_pos _ hs))
    change ((1-a) * noHit L) * cubic (a + L.sum) ≤ 1
    calc
      _ ≤ (1-a) * noHit L * (cubic a * cubic L.sum) := hb
      _ = ((1-a) * cubic a) * (noHit L * cubic L.sum) := by grind
      _ ≤ 1 * (noHit L * cubic L.sum) := Rat.mul_le_mul_of_nonneg_right (one_trial _ ha0) hd
      _ ≤ 1 := by simpa using hc

theorem cubic_hit_support (x : Rat) (hx : 0 ≤ x) (hcap : x ≤ 3/2) :
    1 ≤ (1-x/2) * cubic x := by
  have h0 : (0 : Rat) ≤ 3/2 := by grind
  have h2a := Rat.mul_le_mul_of_nonneg_left hcap hx
  have h2b := Rat.mul_le_mul_of_nonneg_right hcap h0
  have h2 : x^2 ≤ 9/4 := by grind
  have h3a := Rat.mul_le_mul_of_nonneg_right h2 hx
  have h3b := Rat.mul_le_mul_of_nonneg_left hcap (show (0 : Rat) ≤ 9/4 by grind)
  have h3 : x^3 ≤ 27/8 := by grind
  have hn : 0 ≤ 6 - x^2 - x^3 := by grind
  have hprod := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 1/12 by grind) hx) hn
  have he : (1-x/2)*cubic x - 1 = (1/12 : Rat)*x*(6-x^2-x^3) := by
    unfold cubic
    grind
  grind

/-- If total mass for a fragment is at most 3/2, it is occupied with at
least half of its total mass. The proof has no exponentials or real analysis. -/
theorem occupied_at_least_half (L : List Rat)
    (hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1) (hc : L.sum ≤ 3/2) :
    L.sum/2 ≤ 1-noHit L := by
  have hs := list_sum_nonneg L (fun p hp => (hL p hp).1)
  have h := Rat.le_trans (noHit_cubic L hL) (cubic_hit_support _ hs hc)
  have h' := Rat.le_of_mul_le_mul_right h (cubic_pos _ hs)
  grind

end R72Occupancy

#print axioms R72Occupancy.noHit_cubic
#print axioms R72Occupancy.occupied_at_least_half
