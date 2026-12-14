import Fast
open F22 R19
namespace VerifiedTen
def known (k : Nat) : Prop :=
  k=3 ∨ k=7 ∨ k=11 ∨ k=13 ∨ k=47 ∨ k=127 ∨ k=149 ∨ k=181 ∨ k=619 ∨ k=929
instance kn (k : Nat) : Decidable (known k) := by unfold known;infer_instance

def test (k d : Nat) : Bool :=
  if d=0 then decide (2 < M k ∧ iter (M k) k ≠ 32 % (M k))
  else if d=1 then decide (known k ∨ M k ≤ 1)
  else decide (1<d ∧ d<M k ∧ (M k)%d=0)

theorem passTest {k d : Nat} (h : test k d = true) (p : Pr (M k)) : known k := by
  have hh := p.1
  unfold test at h
  split at h
  · obtain ⟨lt,bad⟩ := of_decide_eq_true h
    exact False.elim (bad (necessary k p lt))
  · split at h
    · exact (of_decide_eq_true h).resolve_right (Nat.not_le_of_gt hh)
    · obtain ⟨dd,lt,dv⟩ := of_decide_eq_true h
      exact False.elim ((Nat.ne_of_lt lt) (primeDivisor p (Nat.dvd_of_mod_eq_zero dv) dd))

def run (i : Nat) : List Nat → Bool
  | [] => true
  | d :: l => test i d && run (i+1) l

def span (i j : Nat) : Prop := ∀ k, i≤k → k<j → Pr (M k) → known k

theorem sound (i j : Nat) (l : List Nat) (len : i+l.length = j)
    (h : run i l = true) : span i j := by
  induction l generalizing i with
  | nil => intro k lo hi; simp at len;omega
  | cons d l ih =>
    simp only [run,Bool.and_eq_true] at h
    rw [List.length_cons] at len
    intro k lo hi hk
    by_cases e : k=i
    · subst k; exact passTest h.1 hk
    · exact ih (i+1) (by omega) h.2 k (by omega) hi hk

theorem combine {i j k : Nat} (l : span i j) (r : span j k) : span i k := by
  intro n lo hi
  by_cases h : n<j
  · exact l n lo h
  · exact r n (by omega) hi
#print axioms sound
end VerifiedTen
