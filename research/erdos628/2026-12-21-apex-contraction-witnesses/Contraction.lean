import Std

namespace ApexContraction

theorem mono_of_two_color_star {V I : Type} (c : V → Fin 2) (v : V)
    (boundary : I → V) (hstar : ∀ i, c (boundary i) ≠ c v) :
    ∀ i j, c (boundary i) = c (boundary j) := by
  intro i j
  apply Fin.ext
  have hi : (c (boundary i)).val ≠ (c v).val := fun h => hstar i (Fin.ext h)
  have hj : (c (boundary j)).val ≠ (c v).val := fun h => hstar j (Fin.ext h)
  have hi' := (c (boundary i)).isLt
  have hj' := (c (boundary j)).isLt
  have hv := (c v).isLt
  omega

theorem descend_coloring {V W : Type} {n : Nat}
    (q : V → W) (eV : V → V → Prop) (eW : W → W → Prop)
    (hq : ∀ y, ∃ x, q x = y) (c : V → Fin n)
    (valid : ∀ ⦃x y⦄, eV x y → c x ≠ c y)
    (mono : ∀ ⦃x y⦄, q x = q y → c x = c y)
    (lift : ∀ ⦃x y⦄, eW x y → ∃ u v, eV u v ∧ q u = x ∧ q v = y) :
    ∃ d : W → Fin n, (∀ x, d (q x) = c x) ∧
                      (∀ ⦃x y⦄, eW x y → d x ≠ d y) := by
  classical
  let d : W → Fin n := fun y => c (Classical.choose (hq y))
  have hm : ∀ x, d (q x) = c x := by
    intro x
    unfold d
    exact mono (Classical.choose_spec (hq (q x)))
  refine ⟨d, hm, ?_⟩
  intro x y he
  obtain ⟨u, v, huv, hu, hv⟩ := lift he
  rw [← hu, ← hv, hm u, hm v]
  exact valid huv

theorem ascend_coloring {V W : Type} {n : Nat}
    (q : V → W) (eV : V → V → Prop) (eW : W → W → Prop)
    (mapE : ∀ ⦃x y⦄, eV x y → eW (q x) (q y))
    (c : W → Fin n) (valid : ∀ ⦃x y⦄, eW x y → c x ≠ c y) :
    ∀ ⦃x y⦄, eV x y → c (q x) ≠ c (q y) :=
  by
    intro x y h
    exact valid (mapE h)

theorem odd_hole_complement_budget {k r d : Nat}
    (hkr : k = r + 3) (complementLower : k ≤ d + 3)
    (complementUpper : d < r + 1) : d = r := by omega

theorem contraction_complement_budget {r d q : Nat}
    (h1 : r + 1 ≤ q) (h2 : q ≤ d + 1) (h3 : d ≤ r) :
    q = r + 1 ∧ d = r := by omega

end ApexContraction

#print axioms ApexContraction.mono_of_two_color_star
#print axioms ApexContraction.descend_coloring
#print axioms ApexContraction.ascend_coloring
#print axioms ApexContraction.odd_hole_complement_budget
#print axioms ApexContraction.contraction_complement_budget
