import Std

namespace LowDegreeForest

theorem oddAbsorption {V : Type} {r : Nat} (C : V → Prop)
    (edge : V → V → Prop) (symm : ∀ {u w}, edge u w → edge w u)
    (z : V) (hz : ¬ C z) (old : V → Fin r) (two : V → Fin 2)
    (properOld : ∀ u w, ¬ C u → ¬ C w → edge u w → old u ≠ old w)
    (independent : ∀ u w, C u → C w → edge u z → edge w z → ¬ edge u w)
    (uniqueOld : ∀ u w, C u → ¬ C w → edge u z → edge u w →
      old w = old z → w = z)
    (properTwo : ∀ u w, C u → C w → ¬ edge u z → ¬ edge w z →
      edge u w → two u ≠ two w) :
    ∃ col : V → Nat, (∀ u, col u < r + 2) ∧
      (∀ u w, edge u w → col u ≠ col w) := by
  classical
  let f : V → Nat := fun u =>
    if C u then
      if edge u z then (old z).val else r + (two u).val
    else if u = z then r else (old u).val
  have bound (u : V) : f u < r + 2 := by
    by_cases cu : C u
    · by_cases ez : edge u z
      · simp [f, cu, ez]
        have := (old z).isLt
        omega
      · simp [f, cu, ez]
    · by_cases eq : u = z
      · simp [f, eq, hz]
      · simp [f, cu, eq]
        have := (old u).isLt
        omega
  have mixed (u w : V) (cu : C u) (cw : ¬ C w) (hw : edge u w) :
      f u ≠ f w := by
    by_cases eu : edge u z
    · by_cases wz : w = z
      · simp [f, cu, eu, wz, hz]
        have := (old z).isLt
        omega
      · simp [f, cu, cw, eu, wz]
        intro h
        exact wz (uniqueOld u w cu cw eu hw (Fin.ext h.symm))
    · have wz : w ≠ z := by
        intro h
        apply eu
        simpa [h] using hw
      simp [f, cu, cw, eu, wz]
      have v := (old w).isLt
      omega
  refine ⟨f, bound, ?_⟩
  intro u w e
  by_cases cu : C u <;> by_cases cw : C w
  · by_cases eu : edge u z <;> by_cases ew : edge w z
    · exact False.elim (independent u w cu cw eu ew e)
    · simp [f, cu, cw, eu, ew]
      have := (old z).isLt
      omega
    · simp [f, cu, cw, eu, ew]
      have := (old z).isLt
      omega
    · intro h
      apply properTwo u w cu cw eu ew e
      apply Fin.ext
      simp [f, cu, cw, eu, ew] at h
      exact h
  · exact mixed u w cu cw e
  · exact Ne.symm (mixed w u cw cu (symm e))
  · by_cases uz : u = z <;> by_cases wz : w = z
    · have oldDiff := properOld u w cu cw e
      exact False.elim (oldDiff (congrArg old (uz.trans wz.symm)))
    · simp [f, cw, uz, wz, hz]
      have := (old w).isLt
      omega
    · simp [f, cu, uz, wz, hz]
      have := (old u).isLt
      omega
    · intro h
      apply properOld u w cu cw e
      apply Fin.ext
      simpa [f, cu, cw, uz, wz] using h

theorem outsideBudget {k r : Nat} (h : k = r + 3) :
    k - 1 - 2 = r ∧ r + 2 < k := by omega

#print axioms oddAbsorption
#print axioms outsideBudget
end LowDegreeForest
