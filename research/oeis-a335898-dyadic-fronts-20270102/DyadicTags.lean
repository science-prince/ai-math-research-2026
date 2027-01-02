import Init.Omega

/-! Standalone kernel checks of the period-three tag identities only. -/
namespace A335898DyadicTags

def tag (n : Nat) : Nat := if n % 3 = 0 then 1 else 0

def nextTag (u v : Nat) : Nat := if u = 0 ∧ v = 0 then 1 else 0

theorem tag_step (n : Nat) :
    nextTag (tag n) (tag (n+1)) = tag (n+2) := by
  have one : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases one with e | e | e <;>
    simp [tag, nextTag, Nat.add_mod, e]

theorem forced_tags
    (h : Nat → Nat) (L : Nat) (h0 : h 0 = 1) (h1 : h 1 = 0)
    (step : ∀ n, n+2 < L → h (n+2) = nextTag (h n) (h (n+1))) :
    ∀ j, j < L → h j = tag j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    cases j with
    | zero => simpa [tag] using h0
    | succ j =>
      cases j with
      | zero => simpa [tag] using h1
      | succ n =>
        change h (n+2) = tag (n+2)
        rw [step n hj, ih n (by omega) (by omega),
          ih (n+1) (by omega) (by omega), tag_step]

theorem clipped_tail
    (h : Nat → Nat) (N : Nat) (h0 : h 0 = 1) (h1 : h 1 = 0)
    (step : ∀ n, n+2 < N+2 → h (n+2) = nextTag (h n) (h (n+1)))
    (tail0 : h (N+2) = 0) (tail1 : h (N+3) = 0)
    (lengthRemainder : (N+2)%3 = 1 ∨ (N+2)%3 = 2) :
    h N + h (N+1) = 1 ∧
    h (N+1) + h (N+2) = (if (N+2)%3 = 1 then 1 else 0) ∧
    h (N+2) + h (N+3) = 0 := by
  have e0 := forced_tags h (N+2) h0 h1 step N (by omega)
  have e1 := forced_tags h (N+2) h0 h1 step (N+1) (by omega)
  rcases lengthRemainder with u | u
  · have n0 : N % 3 = 2 := by omega
    have n1 : (N+1) % 3 = 0 := by omega
    simp [e0, e1, tag, n0, n1, u, tail0, tail1]
  · have n0 : N % 3 = 0 := by omega
    have n1 : (N+1) % 3 = 1 := by omega
    simp [e0, e1, tag, n0, n1, u, tail0, tail1]

theorem binary_length_mod_three (k : Nat) :
    (4 * 2^k) % 3 = (if k%2=0 then 1 else 2) := by
  have powmod (j : Nat) : 2^j % 3 = (if j%2=0 then 1 else 2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one j with e | e
      · have ej : (j+1)%2 = 1 := by omega
        simp [ih, e, ej]
      · have ej : (j+1)%2 = 0 := by omega
        simp [ih, e, ej]
  rw [Nat.mul_mod, powmod]
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e]

#print axioms tag_step
#print axioms forced_tags
#print axioms clipped_tail
#print axioms binary_length_mod_three

end A335898DyadicTags
