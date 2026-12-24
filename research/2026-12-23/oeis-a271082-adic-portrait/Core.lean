import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

namespace A271082AdicAudit

/-- Exact evaluation identity for the stopped trajectory polynomial.
    Steps record (power of 2, successor). Compare the prior #340 recurrence. -/
def remE (s z : Int) : List (Int × Int) → Int
  | [] => -s
  | (t, _) :: tail => s*z^tail.length + remE (s*t) z tail
def quo (x s z : Int) : List (Int × Int) → Int
  | [] => 0
  | (t,y) :: tail => s*x*z^tail.length + quo y (s*t) z tail
def stopped (x : Int) : List (Int × Int) → Prop
  | [] => x = 1
  | (t,y) :: tail => t*y = 3*x+1 ∧ stopped y tail

theorem quotient_eval (x s z : Int) (steps : List (Int × Int))
    (h : stopped x steps) :
    s*x*z^steps.length + remE s z steps = (z-3)*quo x s z steps := by
  induction steps generalizing x s with
  | nil =>
    simp [stopped] at h
    simp [h, remE, quo]
    omega
  | cons ent tail ih =>
    rcases ent with ⟨t,y⟩
    simp only [stopped] at h
    have hh := ih y (s*t) h.2
    simp only [List.length_cons, Int.pow_succ, remE, quo]
    grind

/-- The suffix numerator for a prescribed word (terminal power of 2 minus
    weighted digits), written in terms of the successively shorter suffix. -/
def numerator : List Int → Int
  | [] => 1
  | t :: ts => t*numerator ts - 3^ts.length

theorem numerator_stopped (x : Int) (steps : List (Int × Int))
    (h : stopped x steps) :
    numerator (steps.map Prod.fst) = 3^steps.length*x := by
  induction steps generalizing x with
  | nil => simpa [stopped, numerator] using h.symm
  | cons ent tail ih =>
    rcases ent with ⟨t,y⟩
    have hs := h
    simp only [stopped] at hs
    simp only [List.map_cons, numerator, List.length_map, List.length_cons, Int.pow_succ, ih y hs.2]
    grind

theorem not_three_dvd_successor (x y t : Int) (h : t*y=3*x+1) :
    ¬ (3 : Int) ∣ y := by
  intro hy
  obtain ⟨a, ha⟩ := hy
  have hx : 3*(t*a)=3*x+1 := by
    rw [ha] at h
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  omega

theorem not_three_dvd_twice (a : Int) (h : ¬ (3 : Int) ∣ a) :
    ¬ (3 : Int) ∣ (2*a) := by
  rintro ⟨b,hb⟩
  exact h ⟨a-b, by omega⟩

theorem not_three_dvd_twopower (a : Int) (n : Nat) (h : ¬ (3 : Int) ∣ a) :
    ¬ (3 : Int) ∣ (2^n*a) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Int.pow_succ]
    have hh : (2:Int)^n * 2 * a = 2*((2:Int)^n*a) := by grind
    rw [hh]
    exact not_three_dvd_twice _ ih

theorem mod_three_successor (x y t : Int) (h : t*y=3*x+1) :
    (t*y)%3=1 := by omega

theorem uniform_residue_bridge (n s c x target m j : Int) (h : s = n*x+c)
    (hq : s = n*target+c+n*m*j) (hn : n ≠ 0) : x=target+m*j := by
  have hh : n*x=n*(target+m*j) := by
    rw [Int.mul_add, ← Int.mul_assoc]
    omega
  exact Int.eq_of_mul_eq_mul_left hn hh

theorem scaled_twopower_exact (x : Int) (s : Nat) (h : x%2=1) :
    (2:Int)^s ∣ ((2:Int)^s*x) ∧ ¬ (2:Int)^(s+1) ∣ ((2:Int)^s*x) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro ⟨a,ha⟩
  rw [Int.pow_succ] at ha
  have hn : (2:Int)^s ≠ 0 := by exact Int.pow_ne_zero (by decide)
  have hh : (2:Int)^s*x=(2:Int)^s*(2*a) := by simpa [Int.mul_assoc] using ha
  have he : x=2*a := Int.eq_of_mul_eq_mul_left hn hh
  omega

theorem odd_preimage (x y t : Int) (he : t%2=0) (h : t*y=3*x+1) :
    x%2=1 := by
  have ht : t=2*(t/2) := by omega
  have hh : 2*((t/2)*y)=3*x+1 := by grind
  omega

theorem cancel_twice_odd_modulus (a b : Int) (h : a%2=1) (hb : a ∣ 2*b) :
    a ∣ b := by
  obtain ⟨v,hv⟩ := hb
  have ha : a=2*(a/2)+1 := by omega
  have h' : 2*b=2*((a/2)*v)+v := by grind
  have ht : v=2*(v/2) := by omega
  refine ⟨v/2, ?_⟩
  have hh : 2*b=2*(a*(v/2)) := by grind
  omega

theorem cancel_pow_two_odd_modulus (a b : Int) (e : Nat) (h : a%2=1)
    (hb : a ∣ (2:Int)^e*b) : a ∣ b := by
  induction e with
  | zero => simpa using hb
  | succ e ih =>
    rw [Int.pow_succ] at hb
    have hh : (2:Int)^e*2*b=2*((2:Int)^e*b) := by grind
    rw [hh] at hb
    exact ih (cancel_twice_odd_modulus _ _ h hb)

theorem suffix_divides_of_next (m c t u : Int) (hc : m ∣ c)
    (ht : ∃ e : Nat, t=(2:Int)^e) (hm : m%2=1) (h : m ∣ t*u-c) : m ∣ u := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨e, he⟩ := ht
  obtain ⟨b, hb⟩ := h
  apply cancel_pow_two_odd_modulus m u e hm
  refine ⟨a+b, ?_⟩
  grind

theorem three_cubing_increment (c q : Int) :
    (1+c*q)^3 - 1 = 3*c*q + 3*c^2*q^2 + c^3*q^3 := by
  grind

theorem three_power_odd (k : Nat) : (3:Int)^k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem tripling_lift_unit (c q r : Int) (h : q=3*r) :
    (1+c*q)^3 - 1 = 3*q*(c+3*(c^2*r+c^3*r^2)) := by
  have hh := three_cubing_increment c q
  grind

theorem newton_increments_positive (a b : Nat) (ha : 0<b) (hab : b≤a) (i : Nat) :
    (a*i+b-1)/b+1 ≤ (a*(i+1)+b-1)/b := by
  have he : a*(i+1)+b-1 = a*i+b-1+a := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [he]
  have hm : a*i+b-1+b ≤ a*i+b-1+a := by omega
  have hh := Nat.div_le_div_right (c := b) hm
  rwa [Nat.add_div_right (a*i+b-1) ha] at hh

theorem contact_outgoing_at_least_two (a b : Nat) (h : 0<b) (hab : b<a) (i q : Nat)
    (hq : a*i=b*q) : q+2 ≤ (a*(i+1)+b-1)/b := by
  apply (Nat.le_div_iff_mul_le h).2
  rw [Nat.mul_add, Nat.mul_one, hq, Nat.add_mul, Nat.mul_comm q b]
  have hl : 2*b≤a+b-1 := by omega
  omega

theorem ceil_contact (b q : Nat) (hb : 0<b) : (b*q+b-1)/b=q := by
  apply Nat.le_antisymm
  · have h : (b*q+b-1)/b < q+1 := (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q b]; omega)
    omega
  · apply (Nat.le_div_iff_mul_le hb).2
    rw [Nat.mul_comm q b]
    omega

theorem contact_lift_safe (h j u v : Nat) (h1 : h+1≤j) (hu : u≤1) (hv : v≤1)
    (hlift : u=1→h+2≤j) : h+u+1≤j+v := by
  by_cases q : u=1
  · have := hlift q
    omega
  · omega

theorem slope_one_rigidity (h0 hi hm i m : Nat) (hi_nonneg : h0+i ≤ hi)
    (hi_tail : hi+(m-i)≤hm) (hend : hm=h0+m) (hi_bound : i≤m) : hi=h0+i := by
  omega

theorem slopes_floor (s0 si i : Nat) (h : s0+i≤si) : i≤si-s0 := by
  omega

theorem three_val_bridge (x r a t q : Int) (h : 0<q) (hx : x=q*r) (hr : r=3*t+a)
    (ha : a=1 ∨ a=2) : q ∣ x ∧ ¬ (3*q) ∣ x := by
  refine ⟨⟨r,hx⟩, ?_⟩
  rintro ⟨w,hw⟩
  have he : q*r=q*(3*w) := by rw [← hx, hw]; simp [Int.mul_comm, Int.mul_left_comm]
  have hh : r=3*w := Int.eq_of_mul_eq_mul_left (by omega) he
  omega

theorem coefficient_affine (a d x w : Int) (i : Nat) (h : a=3^i*x+d) :
    3*a+w = 3^(i+1)*x+(3*d+w) := by
  rw [h, Int.pow_succ]
  grind

theorem residue_polynomial_at_escape (A B u m j : Int) (h : B= -u*A+m*j) :
    m ∣ (u*A+B) := ⟨j, by rw [h, Int.neg_mul]; omega⟩

theorem lift_unit_mod3 (c r : Int) :
    (c+3*(c^2*r+c^3*r^2))%3 = c%3 := by omega

example : quo 3 1 3 [(2,5),(16,1)] = 19 := by decide
example : numerator [4,8,16] = 459 := by decide
example : (0+2 : Nat)^9 % 27 = 26 := by decide

#print axioms quotient_eval
#print axioms numerator_stopped
#print axioms not_three_dvd_successor
#print axioms not_three_dvd_twopower
#print axioms mod_three_successor
#print axioms uniform_residue_bridge
#print axioms scaled_twopower_exact
#print axioms odd_preimage
#print axioms cancel_twice_odd_modulus
#print axioms cancel_pow_two_odd_modulus
#print axioms suffix_divides_of_next
#print axioms three_cubing_increment
#print axioms three_power_odd
#print axioms tripling_lift_unit
#print axioms newton_increments_positive
#print axioms contact_outgoing_at_least_two
#print axioms ceil_contact
#print axioms contact_lift_safe
#print axioms slope_one_rigidity
#print axioms slopes_floor
#print axioms three_val_bridge
#print axioms coefficient_affine
#print axioms residue_polynomial_at_escape
#print axioms lift_unit_mod3

end A271082AdicAudit
