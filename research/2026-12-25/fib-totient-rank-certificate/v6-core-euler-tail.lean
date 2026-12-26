import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace WiderEulerCore

def numer (s : List Nat) : Nat := (s.map (fun p => p - 1)).prod

/-- Exact multiplication-only version of the Euler-factor / Bernoulli tail estimate. -/
theorem naturalTail (b : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) :
    b * s.prod ≤ b * numer s + s.length * s.prod := by
  induction s with
  | nil => simp [numer]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have hi := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    let D := s.prod
    let N := numer s
    let t := s.length
    change b * (a * D) ≤ b * ((a - 1) * N) + (t + 1) * (a * D)
    have le₀ : (a - 1) * (b * D) ≤ (a - 1) * (b * N + t * D) :=
      Nat.mul_le_mul_left _ hi
    have le₁ : (a - 1) * (t * D) + b * D ≤ (t + 1) * (a * D) := by
      calc
        _ ≤ a * (t * D) + a * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ha.2)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    calc
      b * (a * D) = (a - 1) * (b * D) + b * D := by
        calc
          _ = a * (b * D) := Nat.mul_left_comm b a D
          _ = ((a - 1) + 1) * (b * D) :=
            congrArg (fun c => c * (b * D)) (Nat.sub_add_cancel (Nat.one_le_of_lt ha.1)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a - 1) * (b * N + t * D) + b * D := Nat.add_le_add_right le₀ _
      _ = b * ((a - 1) * N) + ((a - 1) * (t * D) + b * D) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left le₁ _

theorem naturalTail_cap (b cap : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) (hcap : s.length ≤ cap) :
    b * s.prod ≤ b * numer s + cap * s.prod :=
  Nat.le_trans (naturalTail b s hs) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _)

#print axioms naturalTail
#print axioms naturalTail_cap

end WiderEulerCore
