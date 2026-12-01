import Trace

open OMA.S_oeis_a000079

namespace OMA.HailstoneCertificate

def drops (a b k : ℕ) : Bool :=
  match trace k a b with
  | none => false
  | some (A, B) => decide (A ≤ a ∧ B < b)

def stays (a b k : ℕ) : Bool :=
  match trace k a b with
  | none => false
  | some (A, B) => decide (a ≤ A ∧ b ≤ B)

theorem drops_sound (a b k : ℕ) (h : drops a b k = true) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) < a * t + b := by
  unfold drops at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : A ≤ a ∧ B < b := of_decide_eq_true h
    exact trace_descent k a b A B t ht hp.1 hp.2

theorem stays_sound (a b k : ℕ) (h : stays a b k = true) (t : ℕ) :
    a * t + b ≤ hailstoneStep^[k] (a * t + b) := by
  unfold stays at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : a ≤ A ∧ b ≤ B := of_decide_eq_true h
    rw [trace_sound k a b A B ht t]
    exact Nat.add_le_add (Nat.mul_le_mul_right t hp.1) hp.2

def firstDrop (a b k : ℕ) : Bool :=
  drops a b k && (List.range k).all (stays a b)

theorem firstDrop_sound (a b k : ℕ) (h : firstDrop a b k = true) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) < a * t + b ∧
      ∀ j < k, a * t + b ≤ hailstoneStep^[j] (a * t + b) := by
  have hh : drops a b k = true ∧ (List.range k).all (stays a b) = true := by
    simpa only [firstDrop, Bool.and_eq_true] using h
  refine ⟨drops_sound a b k hh.1 t, ?_⟩
  intro j hj
  exact stays_sound a b j (List.all_eq_true.mp hh.2 j (List.mem_range.mpr hj)) t

def contracts (m r k U C : ℕ) : Bool :=
  match trace k m r with
  | none => false
  | some (A, B) => decide (A ≤ U ∧ m * B ≤ U * r + C)

theorem contracts_sound (m r k U C : ℕ) (h : contracts m r k U C = true) (t : ℕ) :
    m * hailstoneStep^[k] (m * t + r) ≤ U * (m * t + r) + C := by
  unfold contracts at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : A ≤ U ∧ m * B ≤ U * r + C := of_decide_eq_true h
    rw [trace_sound k m r A B ht t]
    nlinarith [Nat.mul_le_mul_left m (Nat.mul_le_mul_right t hp.1)]

end OMA.HailstoneCertificate
