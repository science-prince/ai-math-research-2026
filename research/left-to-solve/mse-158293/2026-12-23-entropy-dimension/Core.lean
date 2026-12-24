import Init

namespace Wider158293

def c (x : Int) : Int :=
  if x % 2 = 1 then 1 else if x % 4 = 0 then 2 else 0

def f (x : Int) : Int := (3 * x + c x) / 2

def dy (n : Nat) : Int := 2 ^ n

theorem dy_zero : dy 0 = 1 := rfl

theorem dy_succ (n : Nat) : dy (n + 1) = 2 * dy n := by
  unfold dy
  rw [Int.pow_succ, Int.mul_comm]

theorem c_one_iff (x : Int) : c x = 1 ↔ x % 2 = 1 := by
  unfold c
  split <;> (try split) <;> omega

theorem c_options (x : Int) : c x = 0 ∨ c x = 1 ∨ c x = 2 := by
  unfold c
  split <;> (try split) <;> omega

theorem f_affine (x : Int) : 2 * f x = 3 * x + c x := by
  unfold f c
  split <;> (try split) <;> omega

theorem branch_zero (t : Int) : f (4 * t) = 6 * t + 1 := by
  unfold f c
  have h : (4 * t) % 2 = 0 := by omega
  have h' : (4 * t) % 4 = 0 := by omega
  simp only [h, h', Int.reduceEq, if_false, if_true]
  omega

theorem branch_one (t : Int) : f (4 * t + 1) = 6 * t + 2 := by
  unfold f c
  have h : (4 * t + 1) % 2 = 1 := by omega
  simp only [h, if_true]
  omega

theorem branch_two (t : Int) : f (4 * t + 2) = 6 * t + 3 := by
  unfold f c
  have h : (4 * t + 2) % 2 = 0 := by omega
  have h' : (4 * t + 2) % 4 = 2 := by omega
  simp only [h, h', Int.reduceEq, if_false]
  omega

theorem branch_three (t : Int) : f (4 * t + 3) = 6 * t + 5 := by
  unfold f c
  have h : (4 * t + 3) % 2 = 1 := by omega
  simp only [h, if_true]
  omega

theorem admissible_pair (x : Int) : c x = 1 ∨ c (f x) = 1 := by
  rw [c_one_iff, c_one_iff]
  have h := f_affine x
  unfold c at h
  split at h <;> (try split at h) <;> omega

theorem inverse_branch (d x y : Int)
    (hc : d = 0 ∨ d = 1 ∨ d = 2)
    (ha : d = 1 ∨ y % 2 = 1)
    (h : 3 * x + d = 2 * y) : c x = d ∧ f x = y := by
  have hco : c x = d := by
    unfold c
    rcases hc with h0 | h1 | h2 <;> rcases ha with hp | hp <;>
      (try omega) <;> split <;> (try split) <;> omega
  have hf := f_affine x
  omega

theorem odd_cancel (k : Nat) (z : Int) : dy k ∣ 3 * z ↔ dy k ∣ z := by
  induction k generalizing z with
  | zero => simp [dy_zero]
  | succ k ih =>
    constructor
    · rintro ⟨t, ht⟩
      rw [dy_succ, Int.mul_assoc] at ht
      have hz : z = 2 * (z / 2) := by omega
      have h3 : dy k ∣ 3 * (z / 2) := ⟨t, by omega⟩
      obtain ⟨w, hw⟩ := (ih (z / 2)).mp h3
      exact ⟨w, by rw [dy_succ, Int.mul_assoc, ←hw]; exact hz⟩
    · exact Int.dvd_mul_of_dvd_right

theorem c_same_four {x y : Int} (h : (4 : Int) ∣ y - x) : c y = c x := by
  obtain ⟨k,hk⟩ := h
  have h2 : y % 2 = x % 2 := by omega
  have h4 : y % 4 = x % 4 := by omega
  simp only [c, h2, h4]

theorem c_zero_iff (x : Int) : c x = 0 ↔ x % 4 = 2 := by
  unfold c
  split <;> (try split) <;> omega

theorem c_two_iff (x : Int) : c x = 2 ↔ x % 4 = 0 := by
  unfold c
  split <;> (try split) <;> omega

theorem singleton_exact (x y : Int) :
    c y = c x ↔ dy (if c x = 1 then 1 else 2) ∣ y - x := by
  rcases c_options x with h | h | h
  · rw [h, if_neg (by decide : (0 : Int) ≠ 1), c_zero_iff, Int.dvd_iff_emod_eq_zero]
    change y % 4 = 2 ↔ (y - x) % 4 = 0
    have hx := (c_zero_iff x).mp h
    omega
  · rw [h, if_pos rfl, c_one_iff, Int.dvd_iff_emod_eq_zero]
    change y % 2 = 1 ↔ (y - x) % 2 = 0
    have hx := (c_one_iff x).mp h
    omega
  · rw [h, if_neg (by decide : (2 : Int) ≠ 1), c_two_iff, Int.dvd_iff_emod_eq_zero]
    change y % 4 = 0 ↔ (y - x) % 4 = 0
    have hx := (c_two_iff x).mp h
    omega

theorem one_step (x y : Int) (h : c y = c x) (n : Nat) :
    dy n ∣ f y - f x ↔ dy (n + 1) ∣ y - x := by
  have hb : 2 * (f y - f x) = 3 * (y - x) := by
    have hx := f_affine x
    have hy := f_affine y
    omega
  constructor
  · rintro ⟨t,ht⟩
    apply (odd_cancel (n + 1) (y - x)).mp
    exact ⟨t, by rw [←hb, ht, dy_succ, Int.mul_assoc]⟩
  · rintro ⟨t,ht⟩
    refine ⟨3*t, ?_⟩
    rw [dy_succ] at ht
    have hbt : 2 * (f y - f x) = 2 * (dy n * (3 * t)) := by
      rw [hb, ht]
      simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    exact (Int.mul_eq_mul_left_iff (by decide : (2 : Int) ≠ 0)).mp hbt

def depth : List Int → Nat
  | [] => 0
  | [d] => if d = 1 then 1 else 2
  | _ :: d :: w => depth (d :: w) + 1

def Agrees : List Int → Int → Prop
  | [], _ => True
  | d :: w, x => c x = d ∧ Agrees w (f x)

theorem positive_depth (d : Int) (w : List Int) : 0 < depth (d :: w) := by
  cases w with
  | nil => simp [depth]; split <;> decide
  | cons e u => simp [depth]

theorem four_dvd_grown (n : Nat) (h : 0 < n) : (4 : Int) ∣ dy (n + 1) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨dy n, ?_⟩
    rw [dy_succ, dy_succ]
    omega

theorem cylinder_exact (w : List Int) {x : Int} (hx : Agrees w x) (y : Int) :
    Agrees w y ↔ dy (depth w) ∣ y - x := by
  induction w generalizing x y with
  | nil => simp [Agrees, depth, dy_zero]
  | cons d w ih =>
    cases w with
    | nil =>
      have hd : c x = d := hx.1
      simpa [Agrees, depth, hd] using singleton_exact x y
    | cons e w =>
      have hdx : c x = d := hx.1
      have ht : Agrees (e :: w) (f x) := hx.2
      change (c y = d ∧ Agrees (e :: w) (f y)) ↔
        dy (depth (e :: w) + 1) ∣ y - x
      rw [ih ht (f y)]
      constructor
      · rintro ⟨hdy, hdf⟩
        exact (one_step x y (hdy.trans hdx.symm) _).mp hdf
      · intro hdiff
        have hcy : c y = c x := c_same_four
          (Int.dvd_trans (four_dvd_grown _ (positive_depth e w)) hdiff)
        exact ⟨hcy.trans hdx, (one_step x y hcy _).mpr hdiff⟩


theorem dy_mod_three (n : Nat) : dy n % 3 = 1 ∨ dy n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [dy_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem align_div_by_three (y d : Int) (n : Nat) :
    ∃ t : Int, (3 : Int) ∣ 2 * (y + dy n * t) - d := by
  have hh : (2*y-d) % 3 = 0 ∨ (2*y-d) % 3 = 1 ∨ (2*y-d) % 3 = 2 := by omega
  rcases hh with h0 | h1 | h2
  · exact ⟨0, by rw [Int.dvd_iff_emod_eq_zero]; simp; exact h0⟩
  · rcases dy_mod_three n with hq | hq
    · exact ⟨1, by rw [Int.dvd_iff_emod_eq_zero]; omega⟩
    · exact ⟨2, by rw [Int.dvd_iff_emod_eq_zero]; omega⟩
  · rcases dy_mod_three n with hq | hq
    · exact ⟨2, by rw [Int.dvd_iff_emod_eq_zero]; omega⟩
    · exact ⟨1, by rw [Int.dvd_iff_emod_eq_zero]; omega⟩

def valid : List Int → Prop
  | [] => True
  | [d] => d = 0 ∨ d = 1 ∨ d = 2
  | d :: e :: w =>
    (d = 0 ∨ d = 1 ∨ d = 2) ∧ (d = 1 ∨ e = 1) ∧ valid (e :: w)

theorem validity_of_agrees (w : List Int) (x : Int) (h : Agrees w x) : valid w := by
  induction w generalizing x with
  | nil => trivial
  | cons d w ih =>
    have hdx : c x = d := h.1
    have ht : Agrees w (f x) := h.2
    cases w with
    | nil =>
      change d = 0 ∨ d = 1 ∨ d = 2
      rw [←hdx]
      exact c_options x
    | cons e v =>
      have he : c (f x) = e := ht.1
      change (d = 0 ∨ d = 1 ∨ d = 2) ∧ (d = 1 ∨ e = 1) ∧ valid (e :: v)
      refine ⟨?_, ?_, ih (f x) ht⟩
      · simpa only [hdx] using c_options x
      · rw [←hdx, ←he]
        exact admissible_pair x

theorem valid_has_seed (w : List Int) (h : valid w) : ∃ x : Int, Agrees w x := by
  induction w with
  | nil => exact ⟨0, trivial⟩
  | cons d w ih =>
    cases w with
    | nil =>
      change d = 0 ∨ d = 1 ∨ d = 2 at h
      rcases h with h | h | h
      · subst d; exact ⟨2, by simp [Agrees, c]⟩
      · subst d; exact ⟨1, by simp [Agrees, c]⟩
      · subst d; exact ⟨0, by simp [Agrees, c]⟩
    | cons e v =>
      change (d = 0 ∨ d = 1 ∨ d = 2) ∧ (d = 1 ∨ e = 1) ∧ valid (e :: v) at h
      obtain ⟨y,hy⟩ := ih h.2.2
      let n := depth (e :: v)
      obtain ⟨t,ht⟩ := align_div_by_three y d n
      let z := y + dy n * t
      have hz : Agrees (e :: v) z :=
        (cylinder_exact (e :: v) hy z).mpr ⟨t, by dsimp [z,n]; omega⟩
      have ha : d = 1 ∨ z % 2 = 1 := by
        rcases h.2.1 with hd | he
        · exact Or.inl hd
        · exact Or.inr ((c_one_iff z).mp (hz.1.trans he))
      let x := (2*z-d)/3
      have hh := Int.ediv_mul_cancel ht
      change x * 3 = 2*z-d at hh
      have hin := inverse_branch d x z h.1 ha (by omega)
      exact ⟨x, hin.1, hin.2 ▸ hz⟩

theorem word_feasible (w : List Int) : (∃ x : Int, Agrees w x) ↔ valid w :=
  ⟨fun ⟨x,h⟩ => validity_of_agrees w x h, valid_has_seed w⟩

def orbit : Nat → Int → Int
  | 0, x => x
  | n+1, x => orbit n (f x)

def word : Nat → Int → List Int
  | 0, _ => []
  | n+1, x => c x :: word n (f x)

def offset : List Int → Int
  | [] => 0
  | d :: w => 3 ^ w.length * d + 2 * offset w

theorem word_length (n : Nat) (x : Int) : (word n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [word, ih]

theorem word_agrees (n : Nat) (x : Int) : Agrees (word n x) x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih (f x)⟩

theorem affine_exact (n : Nat) (x : Int) :
    dy n * orbit n x = 3 ^ n * x + offset (word n x) := by
  induction n generalizing x with
  | zero => simp [dy_zero, orbit, word, offset]
  | succ n ih =>
    rw [dy_succ, Int.mul_assoc, orbit, ih, Int.mul_add, ←Int.mul_assoc 2, Int.mul_comm 2 (3 ^ n),
      Int.mul_assoc, f_affine, Int.mul_add, Int.pow_succ, ←Int.mul_assoc, word, offset, word_length]
    omega

theorem positive_increase (x : Int) (h : 0 < x) : x < f x := by
  have hh := f_affine x
  rcases c_options x with hz | ho | ht <;> omega

theorem sharp_step_zero (A u b : Int)
    (hu : 3*A ≤ 5*u ∧ 5*u ≤ 7*A) (heq : 3*b = 2*u) :
    6*A ≤ 15*b ∧ 15*b ≤ 14*A := by omega

theorem sharp_step_one (A u b : Int)
    (hu : 2*A ≤ 5*u ∧ 5*u ≤ 8*A) (heq : 3*b = A+2*u) :
    3*A ≤ 5*b ∧ 5*b ≤ 7*A := by omega

theorem sharp_step_two (A u b : Int)
    (hu : 3*A ≤ 5*u ∧ 5*u ≤ 7*A) (heq : 3*b = 2*A+2*u) :
    16*A ≤ 15*b ∧ 15*b ≤ 24*A := by omega

#print axioms c_one_iff
#print axioms c_options
#print axioms f_affine
#print axioms branch_zero
#print axioms branch_one
#print axioms branch_two
#print axioms branch_three
#print axioms admissible_pair
#print axioms inverse_branch
#print axioms odd_cancel
#print axioms singleton_exact
#print axioms one_step
#print axioms cylinder_exact
#print axioms align_div_by_three
#print axioms validity_of_agrees
#print axioms valid_has_seed
#print axioms word_feasible
#print axioms word_length
#print axioms word_agrees
#print axioms affine_exact
#print axioms positive_increase
#print axioms sharp_step_zero
#print axioms sharp_step_one
#print axioms sharp_step_two

end Wider158293
