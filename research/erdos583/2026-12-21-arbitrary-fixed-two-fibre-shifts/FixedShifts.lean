import Std
namespace FixedShifts
theorem noOddAlternation (f : Nat → Bool) (m : Nat)
    (h : ∀ i, i < 2*m+1 → f (i+1) = !f i)
    (hper : f (2*m+1) = f 0) : False := by
  have ev : ∀ j, j ≤ m → f (2*j) = f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [show 2*(j+1)=2*j+1+1 by omega,
          h (2*j+1) (by omega), h (2*j) (by omega), ih (by omega)]
      simp
  have fin : f (2*m+1) = !f 0 := by
    rw [h (2*m) (by omega), ev m (Nat.le_refl _)]
  rw [hper] at fin
  cases he : f 0 <;> simp [he] at fin
theorem oddGoodCut (u : Nat → Nat) (m half : Nat)
    (hs : ∀ i, i < 2*m+1 → u i + u (i+1) < 2*half)
    (hper : u (2*m+1) = u 0) :
    ∃ i, i < 2*m+1 ∧ u i < half ∧ u (i+1) < half := by
  by_cases q : ∃ i, i < 2*m+1 ∧ u i < half ∧ u (i+1) < half
  · exact q
  · exfalso
    let f : Nat → Bool := fun i => decide (u i < half)
    apply noOddAlternation f m
    · intro i hi
      by_cases h0 : u i < half <;> by_cases h1 : u (i+1) < half
      · exact (q ⟨i, hi, h0, h1⟩).elim
      · simp [f, h0, h1]
      · simp [f, h0, h1]
      · have hh := hs i hi
        omega
    · exact congrArg (fun n => decide (n < half)) hper
def wrap (m x p : Nat) : Nat := if x+p<m then x+p else x+p-m
theorem boundedIntervalAnti {t x p q : Nat}
    (hx : x<2*t) (hp : p<t) (hq : q<t) :
    wrap (2*t) x p ≠ wrap (2*t) (wrap (2*t) x t) q := by
  unfold wrap
  split <;> split <;> split <;> omega
theorem complementDegree {s d : Nat} (hs : 4 ≤ s) (hd : d ≤ s)
    (h : s ≠ 4 ∨ d ≠ 4) : 3 ≤ 2*s-d-2 := by omega
#print axioms noOddAlternation
#print axioms oddGoodCut
#print axioms boundedIntervalAnti
#print axioms complementDegree
end FixedShifts
