import Lean
namespace GapDigits
def between (i j : Nat) := i - j + (j - i)
theorem between_exact (i j k : Nat) :
    between i j = k ↔ i = j + k ∨ j = i + k := by
  unfold between
  omega
theorem between_small (i j k : Nat) :
    between i j < k ↔ i < j + k ∧ j < i + k := by
  unfold between
  omega

def Partner (s : Nat → Nat) (i : Nat) : Prop :=
  ∃ j, s j = s i ∧ between i j = s i + 1
def Safe (s : Nat → Nat) (i : Nat) : Prop :=
  (∀ j, j ≠ i → s j = s i → s i + 1 ≤ between i j)
def Legal (s : Nat → Nat) : Prop :=
  ∀ i, s i < 10 ∧ Partner s i ∧ Safe s i

def hasClose (l : List Nat) : Prop :=
  ∃ i j : Nat, i < l.length ∧ j < l.length ∧ i < j ∧
    l.getD i 0 = l.getD j 0 ∧ j - i ≤ l.getD i 0
def blocked (l : List Nat) (i : Nat) : Prop :=
  let d := l.getD i 0
  d + 1 ≤ i ∧ i + (d + 1) < l.length ∧
    l.getD (i - (d + 1)) 0 ≠ d ∧ l.getD (i + (d + 1)) 0 ≠ d
def forces (l : List Nat) (i : Nat) : Prop :=
  let d := l.getD i 0
  d + 1 ≤ i ∧ l.getD (i - (d + 1)) 0 ≠ d ∧ l.length ≤ i + (d + 1)
def futureOffset (l : List Nat) (i : Nat) : Nat :=
  i + (l.getD i 0 + 1) - l.length
def localPossible (l : List Nat) : Prop :=
  ¬ hasClose l ∧
  ¬ (∃ i, i < l.length ∧ blocked l i) ∧
  ¬ (∃ i, i < l.length ∧ forces l i ∧ l.getD i 0 = 0) ∧
  ¬ (∃ i j, i < l.length ∧ j < l.length ∧ forces l i ∧ forces l j ∧
    futureOffset l i = futureOffset l j ∧ l.getD i 0 ≠ l.getD j 0)
def word (m : Nat) : List Nat := 1 :: 2 :: List.replicate m 0

@[simp] theorem word_length (m : Nat) : (word m).length = m + 2 := by
  simp [word]
@[simp] theorem word_zero (m : Nat) : (word m).getD 0 0 = 1 := rfl
@[simp] theorem word_one (m : Nat) : (word m).getD 1 0 = 2 := rfl
theorem word_rest (m i : Nat) (h : 2 ≤ i) : (word m).getD i 0 = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [word, List.getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
theorem at_nonzero (m i : Nat) (h : (word m).getD i 0 ≠ 0) : i = 0 ∨ i = 1 := by
  by_cases hi : i < 2
  · omega
  · exact False.elim (h (word_rest m i (by omega)))
theorem word_not_close (m : Nat) : ¬ hasClose (word m) := by
  rintro ⟨i,j,_,_,hij,heq,hgap⟩
  have hpos : (word m).getD i 0 ≠ 0 := by omega
  have hjpos : (word m).getD j 0 ≠ 0 := by omega
  rcases at_nonzero m i hpos with hi | hi <;>
    rcases at_nonzero m j hjpos with hj | hj <;>
    rw [hi,hj] at hij heq <;> (first | omega | simp only [word_zero, word_one] at heq; omega)
theorem word_not_blocked (m i : Nat) : ¬ blocked (word m) i := by
  unfold blocked
  dsimp only
  intro h
  have hi : 2 ≤ i := by
    by_cases he : i < 2
    · have he2 : i = 0 ∨ i = 1 := by omega
      rcases he2 with rfl | rfl <;>
        simp only [word_zero, word_one] at h <;>
        have hh := h.1 <;> omega
    · omega
  have hd := word_rest m i hi
  simp only [hd] at h
  exact h.2.2.2 (word_rest m (i + (0 + 1)) (by omega))
theorem word_not_forces (m i : Nat) (hm : 3 ≤ m) (hi : i < (word m).length) :
    ¬ forces (word m) i := by
  unfold forces
  dsimp only
  intro h
  have hj : 2 ≤ i := by
    by_cases he : i < 2
    · have he2 : i = 0 ∨ i = 1 := by omega
      rcases he2 with rfl | rfl <;>
        simp only [word_zero, word_one] at h <;>
        have hh := h.1 <;> omega
    · omega
  have hd := word_rest m i hj
  simp only [hd, word_length] at h hi
  exact h.2.1 (word_rest m (i - (0+1)) (by omega))
theorem word_local_pass (m : Nat) (hm : 3 ≤ m) : localPossible (word m) := by
  refine ⟨word_not_close m, ?_, ?_, ?_⟩
  · rintro ⟨i,_,hi⟩
    exact word_not_blocked m i hi
  · rintro ⟨i,hi,h,_⟩
    exact word_not_forces m i hm hi h
  · rintro ⟨i,j,hi,_,h,_,_,_⟩
    exact word_not_forces m i hm hi h

def Occurs (s : Nat → Nat) (i : Nat) (w : List Nat) : Prop :=
  ∀ r < w.length, s (i+r) = w.getD r 0
theorem conflicting_left (s : Nat → Nat) (i : Nat)
    (h1 : s i = 1) (h2 : s (i+1) = 2)
    (h3 : s (i+2) ≠ 1) (h4 : s (i+4) ≠ 2) :
    ¬ (Partner s i ∧ Partner s (i+1)) := by
  rintro ⟨⟨j,hj,hj2⟩,⟨k,hk,hk2⟩⟩
  rw [h1, between_exact] at hj2
  rw [h2, between_exact] at hk2
  have hj' : i = j + 2 := by
    rcases hj2 with l | l
    · omega
    · have e : j = i + 2 := by omega
      exact False.elim (h3 (e ▸ (hj.trans h1)))
  have hk' : i = k + 2 := by
    rcases hk2 with l | l
    · omega
    · have e : k = i + 4 := by omega
      exact False.elim (h4 (e ▸ (hk.trans h2)))
  have eq : j = k := by omega
  have hn : s j = 1 := hj.trans h1
  rw [eq, hk, h2] at hn
  omega
theorem no_occurrence (s : Nat → Nat) (i m : Nat) (hm : 3 ≤ m) (hs : Legal s) :
    ¬ Occurs s i (word m) := by
  intro h
  have hs0 := h 0 (by simp only [word_length]; omega)
  have hs1 := h 1 (by simp only [word_length]; omega)
  have hs2 := h 2 (by simp only [word_length]; omega)
  have hs4 := h 4 (by simp only [word_length]; omega)
  rw [Nat.add_zero, word_zero] at hs0
  rw [word_one] at hs1
  rw [word_rest m 2 (by omega)] at hs2
  rw [word_rest m 4 (by omega)] at hs4
  exact conflicting_left s i hs0 hs1 (by omega) (by omega)
    ⟨(hs i).2.1,(hs (i+1)).2.1⟩

def periodic (i : Nat) : Nat :=
  if i % 10 = 0 ∨ i % 10 = 2 then 1
  else if i % 10 = 1 ∨ i % 10 = 4 then 2
  else if i % 10 = 3 ∨ i % 10 = 7 then 3
  else 0

theorem periodic_digit (i : Nat) : periodic i ≤ 3 := by
  unfold periodic
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem periodic_partner (i : Nat) : Partner periodic i := by
  have h : i % 10 = 0 ∨ i % 10 = 1 ∨ i % 10 = 2 ∨ i % 10 = 3 ∨ i % 10 = 4 ∨
      i % 10 = 5 ∨ i % 10 = 6 ∨ i % 10 = 7 ∨ i % 10 = 8 ∨ i % 10 = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · have hj : (i+2)%10 = 2 := by omega
    refine ⟨i+2, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i+3)%10 = 4 := by omega
    refine ⟨i+3, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i-2)%10 = 0 := by omega
    refine ⟨i-2, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i+4)%10 = 7 := by omega
    refine ⟨i+4, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i-3)%10 = 1 := by omega
    refine ⟨i-3, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i+1)%10 = 6 := by omega
    refine ⟨i+1, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i-1)%10 = 5 := by omega
    refine ⟨i-1, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i-4)%10 = 3 := by omega
    refine ⟨i-4, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i+1)%10 = 9 := by omega
    refine ⟨i+1, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega
  · have hj : (i-1)%10 = 8 := by omega
    refine ⟨i-1, ?_, ?_⟩
    · simp [periodic,h,hj]
    · simp [periodic, h, between] <;> omega

theorem periodic_safe (i : Nat) : Safe periodic i := by
  intro j different eq
  unfold periodic at *
  unfold between
  split <;> rename_i a <;> simp only [a, if_false, if_true] at eq
  · split at eq <;> try omega
    split at eq <;> try omega
    split at eq <;> omega
  · split <;> rename_i b <;> simp only [b, if_false, if_true] at eq
    · split at eq <;> try omega
      split at eq <;> try omega
      split at eq <;> omega
    · split <;> rename_i c <;> simp only [c, if_false, if_true] at eq
      · split at eq <;> try omega
        split at eq <;> try omega
        split at eq <;> omega
      · omega

theorem periodic_legal : Legal periodic := by
  intro i
  exact ⟨by have h := periodic_digit i; omega, periodic_partner i, periodic_safe i⟩

/-- The 21-cell window centred at i, padded on the left by the nondigit 10. -/
def sample (s : Nat → Nat) (i k : Nat) : Nat :=
  if i + k < 10 then 10 else s (i + k - 10)

theorem sample_center (s : Nat → Nat) (i : Nat) : sample s i 10 = s i := by
  unfold sample
  simp [show ¬ i+10 < 10 by omega]

def windowOK (s : Nat → Nat) (i : Nat) : Prop :=
  let d := sample s i 10
  d < 10 ∧
    (∃ k, k ≤ 20 ∧ sample s i k = d ∧ between k 10 = d+1) ∧
    (∀ k, k ≤ 20 → k ≠ 10 → sample s i k = d → d+1 ≤ between k 10)

theorem sample_real {s : Nat → Nat} {i k : Nat} (h : 10 ≤ i+k) :
    sample s i k = s (i+k-10) := by
  simp [sample, show ¬ i+k < 10 by omega]

theorem sample_nondigit {s : Nat → Nat} {i k : Nat} (h : i+k < 10) :
    sample s i k = 10 := by simp [sample,h]

theorem offset_preserves_distance {i k : Nat} (h : 10 ≤ i+k) :
    between i (i+k-10) = between k 10 := by
  unfold between
  omega

theorem legal_windows (s : Nat → Nat) : Legal s ↔ ∀ i, windowOK s i := by
  constructor
  · intro hs i
    have ⟨hd, hp, hsafe⟩ := hs i
    unfold windowOK
    rw [sample_center]
    refine ⟨hd, ?_, ?_⟩
    · rcases hp with ⟨j, hj, hdist⟩
      let k := j + 10 - i
      have hr : i+k-10 = j := by dsimp [k]; unfold between at hdist; omega
      have hn : 10 ≤ i+k := by dsimp [k]; unfold between at hdist; omega
      have hm : k ≤ 20 := by dsimp [k]; unfold between at hdist; omega
      refine ⟨k,hm,?_,?_⟩
      · rw [sample_real hn,hr,hj]
      · rw [← offset_preserves_distance hn,hr,hdist]
    · intro k hk hn he
      by_cases hb : i+k < 10
      · rw [sample_nondigit hb] at he
        omega
      · have hi : 10 ≤ i+k := by omega
        rw [sample_real hi] at he
        rw [← offset_preserves_distance hi]
        exact hsafe _ (by omega) he
  · intro hw i
    have hi := hw i
    unfold windowOK at hi
    rw [sample_center] at hi
    obtain ⟨hd,⟨k,hk,he,hbetween⟩,hSafe⟩ := hi
    refine ⟨hd, ?_, ?_⟩
    · have hr : 10 ≤ i+k := by
        by_cases h : i+k < 10
        · rw [sample_nondigit h] at he
          omega
        · omega
      exact ⟨i+k-10, by simpa only [sample_real hr] using he, by
        rw [offset_preserves_distance hr,hbetween]⟩
    · intro j hj he
      by_cases hh : s i + 1 ≤ between i j
      · exact hh
      · let k := j + 10 - i
        have hk : k ≤ 20 := by dsimp [k]; unfold between at hh; omega
        have hr : i+k-10 = j := by dsimp [k]; unfold between at hh; omega
        have hReal : 10 ≤ i+k := by dsimp [k]; unfold between at hh; omega
        have hn : k ≠ 10 := by omega
        have hSample : sample s i k = s i := by rw [sample_real hReal,hr,he]
        rw [← hr,offset_preserves_distance hReal]
        exact hSafe k hk hn hSample

def lengthTerm (n : Nat) : Nat := if n=0 then 1 else if n=1 then 9 else 10*n
def boundary : Nat → Nat
  | 0 => 0
  | n+1 => boundary n + lengthTerm n
theorem length_term_pos (n : Nat) : 0 < lengthTerm n := by
  unfold lengthTerm
  split <;> try omega
  split <;> omega

theorem length_term_strict (n : Nat) : lengthTerm n < lengthTerm (n+1) := by
  unfold lengthTerm
  split <;> rename_i hn
  · subst n
    decide
  · split <;> rename_i h
    · subst n
      decide
    · split <;> try omega
      split <;> omega

theorem boundary_div (n : Nat) (h : 2 ≤ n) : boundary n % 10 = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h2 : n=1
    · subst n
      decide
    · have hs : 2 ≤ n := by omega
      simp only [boundary, lengthTerm, show n ≠ 0 by omega, h2, if_false]
      have hi := ih hs
      omega
theorem boundary_next (n : Nat) : boundary (n+1) = boundary n + lengthTerm n := rfl
theorem boundary_step (n : Nat) : boundary n < boundary (n+1) := by
  rw [boundary_next]
  have h := length_term_pos n
  omega
theorem boundary_unbounded (n : Nat) : n ≤ boundary n := by
  induction n with
  | zero => decide
  | succ n ih => have h := boundary_step n; omega

theorem boundary_start_nonzero (n : Nat) : 0 < periodic (boundary n) := by
  by_cases h0 : n=0
  · subst n; decide
  by_cases h1 : n=1
  · subst n; decide
  have h2 : boundary n % 10 = 0 := boundary_div n (by omega)
  simp [periodic,h2]

/-- A terminal zero needs an adjacent zero. This is impossible if both neighbors are nonzero. -/
theorem zero_trailer_no_partner (s : Nat → Nat) (i : Nat)
    (ha : s i ≠ 0) (hb : s (i+1) = 0) (hc : s (i+2) ≠ 0) :
    ¬ Partner s (i+1) := by
  rintro ⟨j,hj,hgap⟩
  rw [hb, between_exact] at hgap
  rw [hb] at hj
  rcases hgap with h | h
  · have he : j = i := by omega
    exact ha (he ▸ hj)
  · have he : j = i+2 := by omega
    exact hc (he ▸ hj)

theorem no_whole_thirty (s : Nat → Nat) (i : Nat) (hs : Legal s)
    (ha : s i = 3) (hb : s (i+1) = 0) (hc : 0 < s (i+2)) : False :=
  zero_trailer_no_partner s i (by omega) hb (by omega) (hs (i+1)).2.1

theorem thirty_factor : Occurs periodic 7 [3,0] := by
  intro r hr
  have hh : r = 0 ∨ r = 1 := by simp at hr; omega
  rcases hh with rfl | rfl <;> decide

theorem thirty_recurrent (m : Nat) :
    periodic (7+10*m) = 3 ∧ periodic (8+10*m) = 0 := by
  have h7 : (7+10*m)%10 = 7 := by omega
  have h8 : (8+10*m)%10 = 8 := by omega
  simp [periodic,h7,h8]

theorem first_term_digits : Occurs periodic (boundary 0) [1] ∧ lengthTerm 0 = 1 := by
  constructor
  · intro r hr
    have he : r = 0 := by simp at hr; omega
    subst r
    decide
  · decide

theorem second_term_digits :
    Occurs periodic (boundary 1) [2,1,3,2,0,0,3,0,0] ∧ lengthTerm 1 = 9 := by
  refine ⟨?_,by decide⟩
  intro r hr
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by simp at hr; omega
  rcases h with h | h | h | h | h | h | h | h | h <;> subst r <;> decide

end GapDigits

#print axioms GapDigits.between_exact
#print axioms GapDigits.between_small
#print axioms GapDigits.word_length
#print axioms GapDigits.word_zero
#print axioms GapDigits.word_one
#print axioms GapDigits.word_rest
#print axioms GapDigits.at_nonzero
#print axioms GapDigits.word_not_close
#print axioms GapDigits.word_not_blocked
#print axioms GapDigits.word_not_forces
#print axioms GapDigits.word_local_pass
#print axioms GapDigits.conflicting_left
#print axioms GapDigits.no_occurrence
#print axioms GapDigits.periodic_digit
#print axioms GapDigits.periodic_partner
#print axioms GapDigits.periodic_safe
#print axioms GapDigits.periodic_legal
#print axioms GapDigits.sample_center
#print axioms GapDigits.sample_real
#print axioms GapDigits.sample_nondigit
#print axioms GapDigits.offset_preserves_distance
#print axioms GapDigits.legal_windows
#print axioms GapDigits.length_term_pos
#print axioms GapDigits.length_term_strict
#print axioms GapDigits.boundary_div
#print axioms GapDigits.boundary_next
#print axioms GapDigits.boundary_step
#print axioms GapDigits.boundary_unbounded
#print axioms GapDigits.boundary_start_nonzero
#print axioms GapDigits.zero_trailer_no_partner
#print axioms GapDigits.no_whole_thirty
#print axioms GapDigits.thirty_factor
#print axioms GapDigits.thirty_recurrent
#print axioms GapDigits.first_term_digits
#print axioms GapDigits.second_term_digits
