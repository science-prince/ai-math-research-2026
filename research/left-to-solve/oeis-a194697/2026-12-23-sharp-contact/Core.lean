import Init

namespace ToothpickContact

inductive D where
  | e | ne | n | nw | w | sw | s | se
  deriving DecidableEq

open D

def dx : D → Int
  | e | ne | se => 1
  | n | s => 0
  | nw | w | sw => -1

def dy : D → Int
  | n | ne | nw => 1
  | e | w => 0
  | sw | s | se => -1

def turn : D → D → Prop
  | e, ne | e, se | ne, e | ne, n | n, ne | n, nw
  | nw, n | nw, w | w, nw | w, sw | sw, w | sw, s
  | s, sw | s, se | se, s | se, e => True
  | _, _ => False

def axial : D → Bool
  | e | n | w | s => true
  | _ => false

def spin (d : D) : Int := dy d - dx d

theorem flip (d q : D) (h : turn d q) : axial q = !axial d := by
  cases d <;> cases q <;> simp_all [turn, axial]

theorem first_spin (d : D) (h : turn e d) : spin d ≤ 0 ∧ spin d % 2 = 0 := by
  cases d <;> simp_all [turn, spin, dx, dy]

theorem spin_upper (d : D) : spin d ≤ (if axial d then 1 else 2) := by
  cases d <;> decide

theorem spin_parity (d : D) : spin d % 2 = if axial d then 1 else 0 := by
  cases d <;> decide

theorem max_axis_heading (d : D) (a : axial d = true) (eq : spin d = 1) :
    d = n ∨ d = w := by
  cases d <;> simp_all [axial, spin, dx, dy]

theorem max_diagonal_heading (d : D) (a : axial d = false) (eq : spin d = 2) :
    d = nw := by
  cases d <;> simp_all [axial, spin, dx, dy]

theorem forced_first_axis (p q : D) (hp : turn e p) (hq : turn p q)
    (eq : spin p + spin q = 1) : p = ne ∧ q = n := by
  cases p <;> cases q <;> simp_all [turn, spin, dx, dy]

inductive Walk : Nat → D → Int → Prop where
  | one {d : D} : turn e d → Walk 1 d (spin d)
  | more {t : Nat} {d q : D} {a : Int} : Walk t d a → turn d q →
      Walk (t+1) q (a + spin q)

theorem walk_axis {m : Nat} {d : D} {a : Int} (h : Walk m d a) :
    m ≥ 1 ∧ axial d = (m % 2 == 0) := by
  induction h with
  | @one d ht => cases d <;> simp_all [turn, axial]
  | @more t d q a h hd ih =>
      refine ⟨by omega, ?_⟩
      rw [flip _ _ hd, ih.2]
      have w : (t+1)%2 = if t%2=0 then 1 else 0 := by
        split <;> omega
      simp [w]
      by_cases ht : t % 2 = 0 <;> simp [ht]

-- Arithmetic forms chosen to avoid an irrelevant negative first step.
def lim (t : Nat) : Int := 3 * ((t : Int) - 1) / 2

theorem walk_bound {m : Nat} {d : D} {a : Int} (h : Walk m d a) :
    a ≤ lim m ∧ a % 2 = (((m / 2 : Nat) : Int)) % 2 := by
  induction h with
  | one ht =>
      simpa [lim] using first_spin _ ht
  | @more t d q a h ht ih =>
      have A := (walk_axis (Walk.more h ht)).2
      have U := spin_upper q
      have P := spin_parity q
      rcases ih with ⟨ihb, ihp⟩
      by_cases e : (t+1)%2 = 0
      · have aq : axial q = true := by simpa [e] using A
        simp only [aq, if_true] at U P
        have b : 1 ≤ t := (walk_axis h).1
        simp only [lim, Int.natCast_add, Int.natCast_one, Int.natCast_ediv] at ihb ihp ⊢
        constructor <;> omega
      · have aq : axial q = false := A.trans (beq_eq_false_iff_ne.mpr e)
        simp only [aq, Bool.false_eq_true, if_false] at U P
        simp only [lim, Int.natCast_add, Int.natCast_one, Int.natCast_ediv] at ihb ihp ⊢
        constructor <;> omega

theorem lim_strict_on_positive (m t : Nat) (lt : m < t) :
    lim m < lim t := by
  unfold lim
  omega

theorem lim_step (t : Nat) :
    lim (t+1) - lim t = if (t+1)%2 = 0 then 1 else 2 := by
  unfold lim
  simp only [Int.natCast_add, Int.natCast_one]
  split <;> omega

theorem tight_walk_predecessor {m : Nat} {d q : D} {a : Int}
    (h : Walk m d a) (ht : turn d q)
    (eq : a+spin q = lim (m+1)) :
    a = lim m ∧ spin q = (if axial q then 1 else 2) := by
  have w := walk_bound h
  have hA := (walk_axis (Walk.more h ht)).2
  have s := lim_step m
  have u := spin_upper q
  by_cases hh : (m+1)%2 = 0
  · have he : axial q = true := by simpa [hh] using hA
    simp only [he, if_true] at u ⊢
    simp only [hh, if_true] at s
    omega
  · have he : axial q = false := hA.trans (beq_eq_false_iff_ne.mpr hh)
    simp only [he, Bool.false_eq_true, if_false] at u ⊢
    simp only [hh, if_false] at s
    omega

theorem contact_mod1 (q : Nat) :
    lim (2*q+1) + 1 = 3*((q : Int))+1 ∧
    lim (2*q+2) = 3*((q : Int))+1 ∧
    lim (2*q+3) = 3*((q : Int))+3 := by
  unfold lim
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

theorem contact_mod2 (q : Nat) :
    lim (2*q+2) + 1 = 3*((q : Int))+2 ∧
    lim (2*q+3) = 3*((q : Int))+3 := by
  unfold lim
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

theorem stage_even_gap_not_one (q : Nat) (d : D) (s : Int)
    (W : Walk (2*q+2) d s) :
    3*((q : Int))+1-s ≠ 1 := by
  have p := (walk_bound W).2
  simp only [Int.natCast_ediv, Int.natCast_add, Int.natCast_mul] at p
  omega

theorem shadow_window (h : Nat) (hn : 8 ≤ h) : 2*((h+2)/3)+1 ≤ h := by
  omega

-- If a new edge is supported above the old wall, so is its crossed
-- diagonal: the sum of the two endpoint heights is invariant.
theorem opp_same_height (x y : Int) (d : D) :
    (x+y) + (x+dx d+y+dy d) = (x+y+dy d) + (x+dx d+y) := by
  omega

theorem opp_half (p : D) (a : axial p = false) (d : Int)
    (h : 0 < d) (h' : 0 ≤ d-spin p) :
    0 < d-dy p ∨ 0 < d+dx p := by
  cases p <;> simp_all [axial, dx, dy, spin] <;> omega

theorem opp_gap_one (p : D) (a : axial p = false) (d : Int)
    (h : 1 ≤ d) (h' : -1 ≤ d-spin p) :
    (0 ≤ d-dy p ∧ 0 ≤ d+dx p) ∨ 1 < d-dy p ∨ 1 < d+dx p := by
  cases p <;> simp_all [axial, dx, dy, spin] <;> omega

theorem seam_pair (p d : D) (a : p = n ∨ p = w) (t : turn p d) :
    (0-spin d = -2 ∧ -dy d = -1 ∧ dx d = -1) ∨
    (0-spin d = 0 ∧ ((-dy d = -1 ∧ dx d = 1) ∨
      (-dy d = 1 ∧ dx d = -1))) := by
  cases a <;> subst p <;> cases d <;> simp_all [turn, dx, dy, spin]

theorem cross_duplicate (x y : Int) (h : x-y = 1) :
    (x-1,y+1) = (y,x) := by
  apply Prod.ext <;> dsimp <;> omega

theorem contact_for_odd_power (k h : Nat) (eq : h = 3*k+2) :
    2*((h+2)/3)+1 = 2*k+3 := by
  omega

theorem contact_for_even_power (k h : Nat) (eq : h = 3*k+1) :
    2*((h+2)/3)+1 = 2*k+3 := by
  omega

theorem front_height (r j : Nat) :
    (((2*r : Nat) : Int)-(j : Int)) +
      (2-(r : Int)-(j : Int)) = (r : Int)+2-2*(j : Int) := by
  simp only [Int.natCast_mul]
  omega

theorem front_admissible (r j : Nat) (hr : r ≥ 1)
    (hj : 2*j ≤ r+1) :
    0 < (r : Int)+2-2*(j : Int) ∧
    2-(r : Int)-(j : Int) ≤ 2*(2*(r : Int)-(j : Int)) := by
  omega

theorem no_gap_two_in_residue_support (i j : Nat)
    (h : i % 4 = 0 ∨ i % 4 = 3)
    (h' : j % 4 = 0 ∨ j % 4 = 3) : j ≠ i+2 := by
  omega


theorem chart_active (h x y : Int) (hh : h ≥ 1)
    (x1 : -h ≤ x) (_x2 : x ≤ h) (_y1 : -h ≤ y) (y2 : y ≤ h) :
    (((2*h+x,h+y) ≠ ((0 : Int),(0 : Int))) ∧
      (2*h+x ≤ 2*(h+y)) ∧ h+y ≤ 2*(2*h+x)) ↔ x ≤ 2*y := by
  constructor
  · intro a
    omega
  · intro a
    refine ⟨?_, by omega, by omega⟩
    intro e
    have q := congrArg Prod.fst e
    dsimp at q
    omega

theorem split_wall (x y : Int) (a : x ≤ 2*y) (l : -1 ≤ x+y) (u : x+y ≤ 0) :
    y ≥ 0 ∧ (x = -y ∨ x = -y-1) := by
  omega

theorem above_wall_edge (x y : Int) (d : D) (a : 0 < x+y) :
    -1 ≤ x+dx d+y+dy d ∧ 0 ≤ x+y+(x+dx d+y+dy d) := by
  cases d <;> simp [dx,dy] <;> omega

theorem pow2_ge_succ (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem stable_iff_base_shell (a c : Nat → Nat) (hc : c 1 = 2)
    (tr : ∀ k t : Nat, 3 ≤ k → 1 ≤ t → t ≤ 2*((2^k+2)/3) →
      a (2^(k+1)+1) = 4 → a (2^(k+1)+t) = 2*c t) :
    (∀ t : Nat, 1 ≤ t → ∃ K : Nat, ∀ k ≥ K, a (2^(k+1)+t) = 2*c t) ↔
      (∃ K : Nat, ∀ k ≥ K, a (2^(k+1)+1) = 4) := by
  constructor
  · intro all
    obtain ⟨K, h⟩ := all 1 (by omega)
    exact ⟨K, fun k hk => by simpa [hc] using h k hk⟩
  · rintro ⟨K,h⟩ t ht
    refine ⟨K+3*t+3, fun k hk => tr k t (by omega) ht ?_ (h k (by omega))⟩
    have u := pow2_ge_succ k
    omega


theorem dyadic_residue_three (k : Nat) :
    2^k % 3 = (if k%2 = 0 then 1 else 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have parity : k%2 = 0 ∨ k%2 = 1 := by omega
    rcases parity with e | e
    · have f : (k+1)%2 ≠ 0 := by omega
      simp [e,f]
    · have f : (k+1)%2 = 0 := by omega
      simp [e,f]

#print axioms flip
#print axioms first_spin
#print axioms spin_upper
#print axioms spin_parity
#print axioms max_axis_heading
#print axioms max_diagonal_heading
#print axioms forced_first_axis
#print axioms walk_axis
#print axioms walk_bound
#print axioms lim_strict_on_positive
#print axioms lim_step
#print axioms tight_walk_predecessor
#print axioms contact_mod1
#print axioms contact_mod2
#print axioms stage_even_gap_not_one
#print axioms shadow_window
#print axioms opp_same_height
#print axioms opp_half
#print axioms opp_gap_one
#print axioms seam_pair
#print axioms cross_duplicate
#print axioms contact_for_odd_power
#print axioms contact_for_even_power
#print axioms front_height
#print axioms front_admissible
#print axioms no_gap_two_in_residue_support
#print axioms chart_active
#print axioms split_wall
#print axioms above_wall_edge
#print axioms pow2_ge_succ
#print axioms stable_iff_base_shell
#print axioms dyadic_residue_three

end ToothpickContact
