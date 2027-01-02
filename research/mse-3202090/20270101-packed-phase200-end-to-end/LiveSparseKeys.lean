import Init
namespace CubicFiniteSparseKeys

/-- Enumerate the indices of set bits in a window of width (2^d),
skipping empty halves rather than scanning the whole grid. -/
def positions : Nat → Nat → List Nat
  | 0, w => if w.testBit 0 then [0] else []
  | d+1, w => if w = 0 then [] else
      let k := 2 ^ d
      positions d (w &&& (2 ^ k - 1)) ++
        (positions d (w >>> k)).map (k+·)

theorem positions_zero (d : Nat) : positions d 0 = [] := by
  cases d <;> rfl

theorem mem_positions (d w j : Nat) :
    j ∈ positions d w ↔ j < 2 ^ d ∧ w.testBit j = true := by
  induction d generalizing w j with
  | zero =>
    constructor
    · intro h
      have e : j = 0 := by
        simp only [positions] at h
        split at h
        · exact List.mem_singleton.mp h
        · exact False.elim (List.not_mem_nil h)
      subst j
      by_cases b : w.testBit 0 = true
      · exact ⟨by decide, b⟩
      · simp only [positions, b] at h
        exact False.elim (List.not_mem_nil h)
    · intro h
      have e : j = 0 := by simpa using h.1
      subst j
      simp only [positions, h.2, if_true, List.mem_singleton]
  | succ d ih =>
    by_cases z : w = 0
    · subst w
      simp [positions_zero]
    rw [positions, if_neg z, List.mem_append, List.mem_map]
    change
      (j ∈ positions d (w &&& (2 ^ (2 ^ d) - 1)) ∨
        ∃ i, i ∈ positions d (w >>> (2 ^ d)) ∧ 2 ^ d + i = j) ↔
      j < 2 ^ (d+1) ∧ w.testBit j = true
    rw [Nat.pow_succ]
    have low (i : Nat) :
        i ∈ positions d (w &&& (2 ^ (2 ^ d) - 1)) ↔
        i < 2 ^ d ∧ w.testBit i = true := by
      rw [ih, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one]
      constructor
      · rintro ⟨h, b, _⟩
        exact ⟨h, b⟩
      · rintro ⟨h, b⟩
        exact ⟨h, b, decide_eq_true h⟩
    have high (i : Nat) :
        i ∈ positions d (w >>> (2 ^ d)) ↔
        i < 2 ^ d ∧ w.testBit (2 ^ d + i) = true := by
      rw [ih, Nat.testBit_shiftRight]
    rw [low]
    constructor
    · rintro (⟨h, b⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨by omega, b⟩
      · obtain ⟨h, b⟩ := (high i).mp hi
        exact ⟨by omega, b⟩
    · rintro ⟨h, b⟩
      by_cases h0 : j < 2 ^ d
      · exact Or.inl ⟨h0, b⟩
      · have e : 2 ^ d + (j - 2 ^ d) = j := by omega
        have h1 : j - 2 ^ d < 2 ^ d := by omega
        have b1 : w.testBit (2 ^ d + (j - 2 ^ d)) = true := by rwa [e]
        exact Or.inr ⟨_, (high _).mpr ⟨h1, b1⟩, e⟩

example : positions 4 0x9421 = [0, 5, 10, 12, 15] := by decide +kernel
example : positions 4 (0x10000 + 0x9421) = [0, 5, 10, 12, 15] := by decide +kernel
#print axioms mem_positions
end CubicFiniteSparseKeys
