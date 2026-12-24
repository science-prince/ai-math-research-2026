import Init

namespace PontNeuf

/-- Nonincreasing partitions with largest part at least four can be stored as
    largest part, counts of two and three, and the residual list of parts >= 4.
    The ordering of that residual list is untouched by both maps. -/
structure Shape where
  top : Nat
  twos : Nat
  threes : Nat
  tail : List Nat
  deriving DecidableEq, Repr

def Weight (s : Shape) : Nat :=
  s.top + 2 * s.twos + 3 * s.threes + s.tail.sum

def EvenSide (s : Shape) : Prop :=
  4 ≤ s.top ∧ s.top % 2 = 0 ∧ 0 < s.threes ∧
    (∀ x ∈ s.tail, 4 ≤ x ∧ x ≤ s.top)

def OddSide (s : Shape) : Prop :=
  5 ≤ s.top ∧ s.top % 2 = 1 ∧ 0 < s.twos ∧
    (∀ x ∈ s.tail, 4 ≤ x ∧ x < s.top)

def forward (s : Shape) : Shape :=
  ⟨s.top + 1, s.twos + 1, s.threes - 1, s.tail⟩

def backward (s : Shape) : Shape :=
  ⟨s.top - 1, s.twos - 1, s.threes + 1, s.tail⟩

theorem forward_valid (s : Shape) (hs : EvenSide s) : OddSide (forward s) := by
  rcases hs with ⟨big, even, enough, tail⟩
  refine ⟨by simpa [forward] using Nat.succ_le_succ big, ?_, ?_, ?_⟩
  · dsimp [forward]; omega
  · dsimp [forward]; omega
  · intro x hx
    obtain ⟨lo, hi⟩ := tail x hx
    exact ⟨lo, Nat.lt_succ_of_le hi⟩

theorem backward_valid (s : Shape) (hs : OddSide s) : EvenSide (backward s) := by
  rcases hs with ⟨big, odd, enough, tail⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [backward]; omega
  · dsimp [backward]; omega
  · dsimp [backward]; omega
  · intro x hx
    obtain ⟨lo, hi⟩ := tail x hx
    refine ⟨lo, ?_⟩
    dsimp [backward]
    omega

theorem forward_weight (s : Shape) (hs : EvenSide s) : Weight (forward s) = Weight s := by
  rcases hs with ⟨_, _, enough, _⟩
  dsimp [Weight, forward]
  omega

theorem backward_weight (s : Shape) (hs : OddSide s) : Weight (backward s) = Weight s := by
  rcases hs with ⟨big, _, enough, _⟩
  dsimp [Weight, backward]
  omega

theorem backward_forward (s : Shape) (hs : EvenSide s) : backward (forward s) = s := by
  cases s with
  | mk top twos threes tail =>
    have e : 0 < threes := hs.2.2.1
    have hh : threes - 1 + 1 = threes := by omega
    simp [backward, forward, hh]

theorem forward_backward (s : Shape) (hs : OddSide s) : forward (backward s) = s := by
  cases s with
  | mk top twos threes tail =>
    have e : 0 < twos := hs.2.2.1
    have big : 5 ≤ top := hs.1
    have ht : top - 1 + 1 = top := by omega
    have h2 : twos - 1 + 1 = twos := by omega
    simp [forward, backward, ht, h2]

theorem forward_inj {a b : Shape} (ha : EvenSide a) (hb : EvenSide b)
    (eq : forward a = forward b) : a = b := by
  simpa [backward_forward a ha, backward_forward b hb] using congrArg backward eq

theorem odd_preimage (s : Shape) (hs : OddSide s) :
    ∃ t, EvenSide t ∧ Weight t = Weight s ∧ forward t = s := by
  exact ⟨backward s, backward_valid s hs, backward_weight s hs, forward_backward s hs⟩

theorem parity_partition {top : Nat} : top % 2 = 0 ∨ top % 2 = 1 := by omega

theorem largest_parity_equiv {degree total top : Nat} (ht : total = degree + 2)
    (hle : top ≤ total) : (total - top) % 2 = 0 ↔ degree % 2 = top % 2 := by
  omega

/-- After deleting two equal largest parts, restore the original sum by
    inserting that pair. This also works with >2 copies of the maximum. -/
theorem delete_tied_max_weight (top : Nat) (rest : List Nat) :
    (top :: top :: rest).sum = 2 * top + rest.sum := by
  simp only [List.sum_cons]
  omega

theorem delete_tied_max_inj (top : Nat) {a b : List Nat}
    (e : top :: top :: a = top :: top :: b) : a = b := by
  simpa using e

/-- Excluding degrees two and three from the main algebra leaves independent
    generators available to fill every gap except one. -/
theorem filler23 (r : Nat) (hr : 2 ≤ r) : ∃ a b : Nat, r = 2*a + 3*b := by
  by_cases h : r % 2 = 0
  · exact ⟨r / 2, 0, by omega⟩
  · exact ⟨(r - 3) / 2, 1, by omega⟩

/-- In the conjugate partition, largest = wall count + 2 and
    the residual degree is the number of legs. The upper limit excludes
    the all-trivalent vacuum term; the lower limit keeps >=2 walls. -/
theorem nonvacuum_range (d top : Nat) (ht : 2 ≤ top) :
    (4 ≤ top ∧ top ≤ d) ↔ (2 ≤ top - 2 ∧ 2 ≤ d - (top - 2)) := by
  omega

theorem singleton_index_vacuum (d top : Nat) (ht : 2 ≤ top)
    (hb : top ≤ d + 2) : d - (top - 2) = 0 ↔ top = d + 2 := by
  omega

#print axioms forward_valid
#print axioms backward_valid
#print axioms forward_weight
#print axioms backward_weight
#print axioms backward_forward
#print axioms forward_backward
#print axioms forward_inj
#print axioms odd_preimage
#print axioms parity_partition
#print axioms largest_parity_equiv
#print axioms delete_tied_max_weight
#print axioms delete_tied_max_inj
#print axioms filler23
#print axioms nonvacuum_range
#print axioms singleton_index_vacuum

end PontNeuf
