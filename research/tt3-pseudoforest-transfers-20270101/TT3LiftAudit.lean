import Init

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace TT3LiftAudit

def plus {m : Nat} (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

theorem mod_add_form {m : Nat} (a b : Fin m) :
    (a.val + b.val) % m =
      if a.val + b.val < m then a.val + b.val else a.val + b.val - m := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val + b.val < m
  · simp [h, Nat.mod_eq_of_lt h]
  · have hm : m ≤ a.val + b.val := by omega
    have hbnd : a.val + b.val - m < m := by omega
    rw [Nat.mod_eq_sub_mod hm, Nat.mod_eq_of_lt hbnd]
    simp [h]

theorem plus_right_inj {m : Nat} (a b c : Fin m) (h : plus a b = plus a c) : b = c := by
  apply Fin.ext
  have e := congrArg Fin.val h
  change (a.val + b.val) % m = (a.val + c.val) % m at e
  have hb := b.isLt
  have hc := c.isLt
  rw [mod_add_form a b, mod_add_form a c] at e
  split at e <;> split at e <;> omega

theorem plus_comm {m : Nat} (a b : Fin m) : plus a b = plus b a := by
  apply Fin.ext
  simp [plus, Nat.add_comm]

theorem plus_left_inj {m : Nat} (a b c : Fin m) (h : plus a c = plus b c) : a = b := by
  apply plus_right_inj c a b
  rw [plus_comm c a, plus_comm c b]
  exact h

-- No distinct lifted tuples can share any of the three cross-module arcs.
theorem latin_arc_collision {m : Nat} (i j k l : Fin m)
    (h : (i = k ∧ j = l) ∨
         (i = k ∧ plus i j = plus k l) ∨
         (j = l ∧ plus i j = plus k l)) :
    i = k ∧ j = l := by
  rcases h with h | h | h
  · exact h
  · obtain ⟨h1, h2⟩ := h
    subst k
    exact ⟨rfl, plus_right_inj i j l h2⟩
  · obtain ⟨h1, h2⟩ := h
    subst l
    exact ⟨plus_left_inj i k j h2, rfl⟩

theorem six_count (m a : Nat) (ha : 2 * a + m = m * m) :
    (6 * m) * (6 * m) = 6 * (3 * (m * m) + 6 * a) + 3 * (6 * m) := by
  have e : 36 * (m * m) = 6 * (3 * (m * m) + 6 * a) + 3 * (6 * m) := by omega
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using e

theorem leave_target (n t e : Nat) (h : 6 * t + 2 * e = n * (n - 1)) (he : e ≤ n) :
    n * n ≤ 6 * t + 3 * n := by
  have eqn : n * n = n * (n - 1) + n := by
    cases n with
    | zero => rfl
    | succ k => simp [Nat.mul_succ]
  omega

def cell (b i j : Nat) : Bool := Nat.testBit b (3*i+j)
def valid (b : Nat) : Bool := (List.range 3).all fun i => 
  let R := (List.range 3).filter fun j => cell b i j
  decide (2 ≤ R.length)
def hitEach (b : Nat) : Bool := (List.range 3).all fun j => (List.range 3).any fun i => cell b i j
def match3 (b : Nat) : Bool :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)].any
    (fun (i,j,k) => cell b 0 i && cell b 1 j && cell b 2 k)
theorem hall3_table :
    ((List.range 512).all fun b => !(valid b && hitEach b) || match3 b) = true := by rfl

theorem degree_parity_surplus (m b t e : Nat)
    (baseline : 6*b + 9*m = 9*(m*m))
    (edgecount : 6*t + 2*e + 3*m = 9*(m*m))
    (odd_leave : 3*m ≤ 2*e) : 2*t ≤ 2*b + m := by omega

def path2 (b : Nat) : Bool :=
  let at' := fun i j =>
    if i < j then Nat.testBit b (j * (j-1) / 2 + i)
    else if i = j then false else !(Nat.testBit b (i * (i-1) / 2 + j))
  (List.range 4).any fun a => (List.range 4).any fun u =>
    (List.range 4).any fun v => a != v && at' a u && at' u v

theorem four_tournament_has_path : ((List.range 64).all path2) = true := by rfl

#print axioms degree_parity_surplus
#print axioms four_tournament_has_path
#print axioms latin_arc_collision
#print axioms six_count
#print axioms leave_target
#print axioms hall3_table
end TT3LiftAudit
