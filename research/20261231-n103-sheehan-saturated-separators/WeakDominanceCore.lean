import Init

namespace SheehanWideParity
/- Local weak-CID implications for the square of ports; parentheses record actual edge colours.
   I indexes the blocks; s and p stand for successor and predecessor.
   A, X, Y, Z, W are selection at anchor, ports 1,2,3,4 respectively.
   This kernel checks implications only, not connectivity or graph Hamiltonicity. -/
theorem noWeak {I : Type} (s p : I → I) (back : ∀ i, s (p i) = i)
    (A X Y Z W : I → Prop)
    (redA1 : ∀ i, A i → ¬ X i)
    (red4A : ∀ i, A (s i) → ¬ W i)
    (red12 : ∀ i, X i → ¬ Y i)
    (red23 : ∀ i, Z i → ¬ Y i)
    (red34 : ∀ i, Z i → ¬ W i)
    (dom1 : ∀ i, A i → Z i ∨ W (p i))
    (dom4a : ∀ i, A (s i) → Y i ∨ X (s i))
    (dom2 : ∀ i, Z i → W i ∨ A i)
    (dom4z : ∀ i, Z i → Y i ∨ X (s i))
    (domA1 : ∀ i, X i → Y i ∨ Z (s i))
    (dom3 : ∀ i, Y i → X i ∨ A (p i))
    (domA4 : ∀ i, W i → Y (s i) ∨ Z (s (s i))) :
    (∀ i, ¬ A i) ∧ (∀ i, ¬ X i) ∧ (∀ i, ¬ Y i) ∧ (∀ i, ¬ Z i) ∧ (∀ i, ¬ W i) := by
  have az (i) (ha : A i) : Z i := by
    have h := red4A (p i)
    rw [back] at h
    exact (dom1 i ha).resolve_right (h ha)
  have za (i) (hz : Z i) : A i :=
    (dom2 i hz).resolve_left (red34 i hz)
  have zx (i) (hz : Z i) : X (s i) :=
    (dom4z i hz).resolve_left (red23 i hz)
  have xz (i) (hx : X i) : Z (s i) :=
    (domA1 i hx).resolve_left (red12 i hx)
  have noA (i) : ¬ A i := by
    intro h
    have h₁ := zx i (az i h)
    have h₂ := za (s (s i)) (xz (s i) h₁)
    have h₃ := (dom4a (s i) h₂).resolve_right (redA1 (s (s i)) h₂)
    exact (red12 (s i) h₁) h₃
  have noZ (i) : ¬ Z i := fun hz => noA i (za i hz)
  have noX (i) : ¬ X i := fun hx => noZ (s i) (xz i hx)
  have noY (i) : ¬ Y i := by
    intro hy
    exact (dom3 i hy).elim (noX i) (noA (p i))
  have noW (i) : ¬ W i := by
    intro hw
    exact (domA4 i hw).elim (noY (s i)) (noZ (s (s i)))
  exact ⟨noA, noX, noY, noZ, noW⟩

#print axioms noWeak
end SheehanWideParity
