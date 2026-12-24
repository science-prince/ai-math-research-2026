import Init

namespace IntegralMonodromy

/-- A primitive residue in (n/3,n/2).  Its double cosine gives the
    conjugate needed for the rational-angle obstruction. -/
theorem odd_index (n : Nat) (hn : 5 ≤ n) (ho : n % 2 = 1) :
    ∃ k : Nat, Nat.gcd n k = 1 ∧ n < 3*k ∧ 2*k < n := by
  let k := n / 2
  have he : n = 1 + 2*k := by dsimp [k]; omega
  refine ⟨k, ?_, by dsimp [k]; omega, by omega⟩
  conv => lhs; lhs; rw [he]
  rw [Nat.gcd_add_mul_right_left, Nat.gcd_one_left]

theorem four_index (n : Nat) (hn : 8 ≤ n) (ho : n % 4 = 0) :
    ∃ k : Nat, Nat.gcd n k = 1 ∧ n < 3*k ∧ 2*k < n := by
  let k := n / 2 - 1
  have he : n = 2 + 2*k := by dsimp [k]; omega
  have hk : k = 1 + 2*(n/4-1) := by dsimp [k]; omega
  refine ⟨k, ?_, by dsimp [k]; omega, by omega⟩
  conv => lhs; lhs; rw [he]
  rw [Nat.gcd_add_mul_right_left, hk, Nat.gcd_add_mul_left_right, Nat.gcd_one_right]

theorem two_index (n : Nat) (hn : 14 ≤ n) (ho : n % 4 = 2) :
    ∃ k : Nat, Nat.gcd n k = 1 ∧ n < 3*k ∧ 2*k < n := by
  let k := n / 2 - 2
  have he : n = 4 + 2*k := by dsimp [k]; omega
  have hk : k % 2 = 1 := by dsimp [k]; omega
  refine ⟨k, ?_, by dsimp [k]; omega, by omega⟩
  conv => lhs; lhs; rw [he]
  rw [Nat.gcd_add_mul_right_left]
  have h : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rw [show Nat.gcd 4 k = Nat.gcd (k % 4) 4 from Nat.gcd_add_one 3 k]
  rcases h with h | h <;> rw [h] <;> decide

theorem index_or_exception (n : Nat) (hn : 0 < n) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 10 ∨
      ∃ k : Nat, Nat.gcd n k = 1 ∧ n < 3*k ∧ 2*k < n := by
  by_cases ho : n % 2 = 1
  · by_cases h : 5 ≤ n
    · exact .inr (.inr (.inr (.inr (.inr (.inr (odd_index n h ho))))))
    · omega
  · by_cases hf : n % 4 = 0
    · by_cases h : 8 ≤ n
      · exact .inr (.inr (.inr (.inr (.inr (.inr (four_index n h hf))))))
      · omega
    · have ht : n % 4 = 2 := by omega
      by_cases h : 14 ≤ n
      · exact .inr (.inr (.inr (.inr (.inr (.inr (two_index n h ht))))))
      · omega

/-- In the closed original window the only possible exceptional orders
    and primitive indices are 1/4 and 3/10. -/
theorem endpoints_of_exceptions (a n : Nat) (hlo : n ≤ 5*a) (hhi : 10*a ≤ 3*n)
    (hg : Nat.gcd n a = 1) (he : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 10) :
    (n = 4 ∧ a = 1) ∨ (n = 10 ∧ a = 3) := by
  rcases he with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · have ha : a = 2 ∨ a = 3 := by omega
    rcases ha with rfl | rfl
    · have : Nat.gcd 10 2 = 2 := by decide
      rw [h, this] at hg
      contradiction
    · exact .inr ⟨h,rfl⟩

theorem original_window_index (a n : Nat) (hn : 0 < n)
    (hlo : n ≤ 5*a) (hhi : 10*a ≤ 3*n) (hg : Nat.gcd n a = 1) :
    (n = 4 ∧ a = 1) ∨ (n = 10 ∧ a = 3) ∨
      ∃ k : Nat, Nat.gcd n k = 1 ∧ n < 3*k ∧ 2*k < n := by
  rcases index_or_exception n hn with h | h | h | h | h | h | h
  · rcases endpoints_of_exceptions a n hlo hhi hg (Or.inl h) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · rcases endpoints_of_exceptions a n hlo hhi hg (.inr (.inl h)) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · rcases endpoints_of_exceptions a n hlo hhi hg (.inr (.inr (.inl h))) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · rcases endpoints_of_exceptions a n hlo hhi hg (.inr (.inr (.inr (.inl h)))) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · rcases endpoints_of_exceptions a n hlo hhi hg (.inr (.inr (.inr (.inr (.inl h))))) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · rcases endpoints_of_exceptions a n hlo hhi hg (.inr (.inr (.inr (.inr (.inr h))))) with g | g
    · exact .inl g
    · exact .inr (.inl g)
  · exact .inr (.inr h)

/-- On an orbit parametrized by Z, a branch sign word at the vertices
    in [L,M] flips only the edge starting at M, provided all edges
    start at indices >= L. -/
theorem edge_cut (L M k : Int) (hLM : L ≤ M) (hLk : L ≤ k) :
    (decide (L ≤ k ∧ k ≤ M) != decide (L ≤ k+1 ∧ k+1 ≤ M)) = decide (k = M) := by
  by_cases hg : k = M
  · have h1 : L ≤ k ∧ k ≤ M := by omega
    have h2 : ¬ (L ≤ k+1 ∧ k+1 ≤ M) := by omega
    rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true hg]
    rfl
  · by_cases h : k < M
    · have h1 : L ≤ k ∧ k ≤ M := by omega
      have h2 : L ≤ k+1 ∧ k+1 ≤ M := by omega
      simp [hg, h1, h2]
    · have h1 : ¬ (L ≤ k ∧ k ≤ M) := by omega
      have h2 : ¬ (L ≤ k+1 ∧ k+1 ≤ M) := by omega
      simp [hg, h1, h2]


def aff (flip : Bool) (b v : Int) : Int := if flip then b - v else b + v
def unaff (flip : Bool) (b v : Int) : Int := if flip then b - v else v - b

/-- Squaring a pole loop that also hits another germ's square-root
    branch point removes all reflecting coordinates. -/
theorem aff_square (flip : Bool) (b v : Int) :
    aff flip b (aff flip b v) = if flip then v else v + (b+b) := by
  cases flip <;> simp only [aff, Bool.false_eq_true, if_false, if_true] <;> omega

theorem aff_inverse (flip : Bool) (b v : Int) :
    aff flip b (unaff flip b v) = v := by
  cases flip <;> simp only [aff, unaff, Bool.false_eq_true, if_false, if_true] <;> omega

/-- Arbitrary affine offsets cancel in the commutator, including offsets
    caused by a simultaneous pole of another translated germ. -/
theorem commutator (flip : Bool) (b v d : Int) :
    aff flip b (unaff flip b (v-d) + d) =
      if flip then v - (d+d) else v := by
  cases flip <;> simp only [aff, unaff, Bool.false_eq_true, if_false, if_true] <;> omega

theorem commutator_isolation (flip : Bool) (b c v w d e : Int) :
    (aff flip b (unaff flip b (v-d) + d), aff flip c (unaff flip c (w-e) + e)) =
      if flip then (v-(d+d), w-(e+e)) else (v,w) := by
  simp [commutator]
  cases flip <;> rfl

/-- Two pole translations normalized to derivative coordinate 1 have
    determinant equal to the difference of their locations. -/
theorem pole_matrix_det (z p q : Int) :
    (z-p)*1-(z-q)*1 = q-p := by omega

theorem distinct_pole_directions (z p q : Int) (hpq : p ≠ q) :
    (z-p)*1-(z-q)*1 ≠ 0 := by rw [pole_matrix_det]; omega

theorem cyclotomic_mobius_pos (c : Rat) (h1 : 1 < c) (h2 : c < 2) :
    2 < c/(c-1) ∧ 0 < c/(c+1) ∧ c/(c+1) < 1 := by
  have hpos : 0 < c - 1 := (Rat.lt_iff_sub_pos 1 c).mp h1
  have hc : 0 < c := trans (by decide : (0 : Rat) < 1) h1
  have hpos' : 0 < c + 1 := by
    have hh := (Rat.add_lt_add_right (c := 1)).2 hc
    rw [Rat.zero_add] at hh
    exact trans (by decide : (0 : Rat) < 1) hh
  refine ⟨(Rat.lt_div_iff hpos).2 ?_, (Rat.lt_div_iff hpos').2 ?_, (Rat.div_lt_iff hpos').2 ?_⟩
  · have ee : (2 : Rat) = 1+1 := by
      exact_mod_cast (show (2 : Int) = 1+1 by omega)
    rw [ee, Rat.add_mul, Rat.one_mul]
    have hl : c-1 < 1 := (Rat.sub_lt_iff).2 (ee ▸ h2)
    have hh := (Rat.add_lt_add_left (c := c-1)).2 hl
    rw [Rat.sub_add_cancel] at hh
    exact hh
  · simpa only [Rat.zero_mul] using hc
  · simpa only [Rat.one_mul, Rat.add_zero] using
      ((Rat.add_lt_add_left (c := c)).2 (by decide : (0 : Rat) < 1))

#print axioms odd_index
#print axioms four_index
#print axioms two_index
#print axioms index_or_exception
#print axioms endpoints_of_exceptions
#print axioms original_window_index
#print axioms edge_cut
#print axioms aff_square
#print axioms aff_inverse
#print axioms commutator
#print axioms commutator_isolation
#print axioms pole_matrix_det
#print axioms distinct_pole_directions
#print axioms cyclotomic_mobius_pos

end IntegralMonodromy
