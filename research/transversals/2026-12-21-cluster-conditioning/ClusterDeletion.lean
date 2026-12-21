import Std

namespace ClusterDeletion

theorem weighted_budget {A : Type} (q W : A → Rat) (x B : Rat) (L : List A)
    (hq : ∀ a ∈ L, 0 ≤ q a) (hW : ∀ a ∈ L, x * W a ≤ B) :
    x * (L.map (fun a => q a * W a)).sum ≤ (L.map q).sum * B := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons a L ih =>
    have ha := Rat.mul_le_mul_of_nonneg_left
      (hW a (List.mem_cons_self ..)) (hq a (List.mem_cons_self ..))
    have ht := ih (fun b hb => hq b (List.mem_cons_of_mem a hb))
                  (fun b hb => hW b (List.mem_cons_of_mem a hb))
    have he : q a * (x * W a) = x * (q a * W a) := by grind
    rw [he] at ha
    simp only [List.map_cons, List.sum_cons, Rat.mul_add, Rat.add_mul]
    grind

/-- Abstract, denominator-free cluster deletion induction. The states are
sets of retained clusters in the application. Lists may include zero-weight
terms. The probability recurrence itself is justified separately. -/
theorem cavity_ratio {S A : Type}
    (size : S → Nat) (F : S → Rat) (erase : S → A → S) (valid : S → A → Prop)
    (L : S → A → List A) (q : A → A → Rat) (x : Rat) (hx : 0 < x)
    (hn : ∀ s, 0 ≤ F s) (hq : ∀ a b, 0 ≤ q a b)
    (hs : ∀ s a, valid s a → size (erase s a) < size s)
    (hv : ∀ s a, valid s a → ∀ b ∈ L s a, valid (erase s a) b)
    (hm : ∀ s a, valid s a → ((L s a).map (q a)).sum ≤ x * (1 - x))
    (hd : ∀ s a, valid s a →
      F (erase s a) -
        ((L s a).map (fun b => q a b * F (erase (erase s a) b))).sum ≤ F s)
    (s : S) (a : A) (ha : valid s a) : x * F (erase s a) ≤ F s := by
  suffices h : ∀ n : Nat, ∀ s, size s = n → ∀ a, valid s a → x * F (erase s a) ≤ F s by
    exact h _ s rfl a ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s he a ha
    have hsmall : size (erase s a) < n := he ▸ hs s a ha
    have hLoss := weighted_budget (q a) (fun b => F (erase (erase s a) b))
      x (F (erase s a)) (L s a) (fun b _ => hq a b)
      (fun b hb => ih _ hsmall (erase s a) rfl b (hv s a ha b hb))
    have hb' := Rat.mul_le_mul_of_nonneg_right (hm s a ha) (hn (erase s a))
    have hab := Rat.le_trans hLoss hb'
    have hc := Rat.mul_le_mul_of_nonneg_left (hd s a ha) (Rat.le_of_lt hx)
    apply Rat.le_of_mul_le_mul_left _ hx
    grind

/-- A chain ending in a singleton (mass 1) pays just one factor per
other state, rather than paying one also for the singleton. -/
theorem singleton_saving (F : Nat → Rat) (x : Rat) (hx : 0 ≤ x)
    (h1 : F 0 = 1) (hstep : ∀ j, x * F j ≤ F (j+1))
    (n : Nat) : x ^ n ≤ F n := by
  induction n with
  | zero =>
    have h0 : x ^ (0 : Nat) = 1 := by grind
    grind
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_left ih hx
    have h' := hstep n
    rw [Rat.pow_succ, Rat.mul_comm (x ^ n) x]
    exact Rat.le_trans h h'

theorem triangle_budget :
    3 / 2 - 6 * (55 / 224 : Rat) = 3 / 112 ∧
    4 * (1 - (55 / 224 : Rat)) = 169 / 56 ∧
    (3 / 112 : Rat) * (169 / 56)^2 = 85683 / 351232 ∧
    (85683 / 351232 : Rat) < 1 / 4 := by grind

theorem five_clique_budget :
    (4 : Rat) * (5 / 512) = 5 / 128 ∧
    (5 / 128 : Rat) ≤ (23 / 24) * (1 - (23 / 24 : Rat)) ∧
    (1 : Rat) - 10 * (63 / 512) + 15 * (63 / 512)^2 = -881 / 262144 ∧
    (63 / 512 : Rat) > 1 / 12 := by grind

theorem no_positive_scalar_cavity (a M : Rat) (ha : 1 / 12 < a) :
    ¬ M * M ≤ M - 3 * a := by
  intro h
  have hz : 0 ≤ (M - 1/2)*(M - 1/2) := by
    by_cases hh : 0 ≤ M - 1/2
    · exact Rat.mul_nonneg hh hh
    · have hu : 0 ≤ 1/2 - M := by grind
      have hh2 := Rat.mul_nonneg hu hu
      grind
  have hpoly : (M - 1/2)*(M - 1/2) = M*M - M + 1/4 := by grind
  grind

#print axioms weighted_budget
#print axioms cavity_ratio
#print axioms singleton_saving
#print axioms triangle_budget
#print axioms five_clique_budget
#print axioms no_positive_scalar_cavity

end ClusterDeletion
