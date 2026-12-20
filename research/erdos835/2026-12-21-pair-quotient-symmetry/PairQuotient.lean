import Std

namespace PairQuotient
theorem count_of_positive_entries (xs : List Nat) (h : ∀ n ∈ xs, 1 ≤ n) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
      have hx : 1 ≤ x := h x (by simp)
      have hxs : ∀ n ∈ xs, 1 ≤ n := by
        intro n hn
        exact h n (by simp [hn])
      have hl := ih hxs
      simp only [List.length_cons, List.sum_cons]
      omega

theorem fixed_free_swap_profile (t : Nat) (hf0 : 3 ≤ 17 - 2*t)
    (hf1 : 17 - 2*t ≤ 9) (h9 : 17-2*t ≠ 9) :
    t = 5 ∨ t = 6 ∨ t = 7 := by omega

theorem square_profile (c : Nat) (h : 2*c = 5 ∨ 2*c = 6 ∨ 2*c = 7) :
    c = 3 := by omega

theorem no_fourth_power_profile (c : Nat) :
    4*c ≠ 5 ∧ 4*c ≠ 6 ∧ 4*c ≠ 7 := by omega

theorem order_four_fixed_profile (t : Nat) (h : 12 + 2*t ≤ 17)
    (hf : 17 - (12 + 2*t) ≤ 5) (h5 : 17 - (12 + 2*t) ≠ 5) :
    17 - (12 + 2*t) = 1 ∨ 17 - (12 + 2*t) = 3 := by omega

def starCounts (t : Nat) : List Nat :=
  (List.range 8).filter (fun j => j ≤ t && 15 - 2*j ≤ 32 - 2*t)
theorem involution_star_filter :
    ((List.range 14).all fun i => (starCounts (i+1)).length ≥ 2) = true ∧
    starCounts 15 = [7] ∧ starCounts 16 = [] := by decide

theorem five_subset_count_obstruction (x : Nat) : 9*x ≠ 165 := by omega
theorem orbit_length_profiles (a b f : Nat)
    (h : 2*a+4*b+f=17) (g : 11 ≤ a+3*b) :
    (a=0 ∧ b=4 ∧ f=1) ∨ (a=2 ∧ b=3 ∧ f=1) := by omega

def nonzeroVectors : List Nat := (List.range 15).map (· + 1)
def planes : List (List Nat) :=
  nonzeroVectors.flatMap fun u =>
    (nonzeroVectors.filter fun v => u < v && v < (u ^^^ v)).map
      fun v => [u,v,u ^^^ v]
def admissible : List (List Nat) :=
  planes.filter (fun h => h.all (fun v => v % 4 != 0))
def oneOnBoth (v : Nat) : Bool := v % 4 == 3
def coversCoset (A B C : List Nat) : Bool :=
  nonzeroVectors.all fun v => !oneOnBoth v || A.contains v || B.contains v || C.contains v

theorem plane_fixture : planes.length = 35 ∧ admissible.length = 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem no_three_plane_coset_cover :
    (admissible.all fun A =>
     admissible.all fun B =>
       admissible.all fun C => !coversCoset A B C) = true := by decide

#print axioms count_of_positive_entries
#print axioms fixed_free_swap_profile
#print axioms square_profile
#print axioms no_fourth_power_profile
#print axioms order_four_fixed_profile
#print axioms involution_star_filter
#print axioms five_subset_count_obstruction
#print axioms orbit_length_profiles
#print axioms plane_fixture
#print axioms no_three_plane_coset_cover
end PairQuotient
