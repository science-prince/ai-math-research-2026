import Std

namespace WideH2LowSide

theorem recolorIndependent {V : Type} {n : Nat} (adj : V → V → Prop)
    (F : V → Prop) [DecidablePred F] (c : V → Fin n)
    (hp : ∀ ⦃u v⦄, adj u v → c u ≠ c v)
    (hF : ∀ ⦃u v⦄, F u → F v → ¬ adj u v) :
    ∃ d : V → Fin (n+1),
      (∀ ⦃u v⦄, adj u v → d u ≠ d v) ∧ (∀ v, F v → d v = Fin.last n) := by
  let d := fun v => if F v then Fin.last n else (c v).castSucc
  refine ⟨d, ?_, ?_⟩
  · intro u v huv
    by_cases hu : F u <;> by_cases hv : F v
    · exact (hF hu hv huv).elim
    · intro h
      have h' : n = (c v).val := congrArg Fin.val (by simpa [d, hu, hv] using h)
      have := (c v).isLt
      omega
    · intro h
      have h' : (c u).val = n := congrArg Fin.val (by simpa [d, hu, hv] using h)
      have := (c u).isLt
      omega
    · intro h
      apply hp huv
      have h' : (c u).castSucc = (c v).castSucc := by simpa [d, hu, hv] using h
      exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) h')
  · intro v hv
    simp [d, hv]

theorem pure_side_cardinality {k a b t beta : Nat}
    (hkb : a + b = k + 1) (ht : t ≤ b) (hp : k ≤ beta + t) :
    a ≤ beta + 1 ∧ (beta < a → t = b ∧ beta + t = k) := by omega

theorem single_vertex_forced {k t beta q : Nat}
    (hK : beta + t = k) (ht : 1 ≤ t) (h1 : q ≤ beta + 1)
    (h2 : k ≤ q + (t - 1)) : q = beta + 1 := by omega

theorem complement_exact {k a b q z : Nat}
    (hkb : a + b = k + 1) (hq : q = a)
    (hsep : z < b) (hpal : k ≤ q + z) : z + 1 = b := by omega

theorem one_fresh_fits {k a b z x : Nat}
    (hkb : a + b = k + 1) (ha : 3 ≤ a) (hz : z + 1 = b)
    (hx : x ≤ z + 1) : x + 1 ≤ k - 1 := by omega

theorem nonadjacent_pair_contradicts_rainbow {V : Type} [DecidableEq V]
    (adj : V → V → Prop) (n m : Nat) (hm : n+1 ≤ m)
    (c : V → Fin n) (hp : ∀ ⦃u v⦄, adj u v → c u ≠ c v)
    (S : V → Prop) (x y : V) (hx : S x) (hy : S y) (hxy : x ≠ y)
    (hirr : ∀ v, ¬ adj v v) (h₀ : ¬ adj x y) (h₁ : ¬ adj y x)
    (hr : ∀ d : V → Fin m, (∀ ⦃u v⦄, adj u v → d u ≠ d v) →
      ∀ ⦃u v⦄, S u → S v → d u = d v → u = v) : False := by
  let F : V → Prop := fun v => v = x ∨ v = y
  have hF : ∀ ⦃u v⦄, F u → F v → ¬ adj u v := by
    intro u v hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
    · exact hirr x
    · exact h₀
    · exact h₁
    · exact hirr y
  obtain ⟨d, hd, hf⟩ := recolorIndependent adj F c hp hF
  let e : V → Fin m := fun v => ⟨(d v).val, Nat.lt_of_lt_of_le (d v).isLt hm⟩
  apply hxy
  apply hr e (fun u v huv h => hd huv (Fin.ext (congrArg (fun z : Fin m => z.val) h))) hx hy
  have heq : d x = d y := (hf x (Or.inl rfl)).trans (hf y (Or.inr rfl)).symm
  exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) heq)

theorem uniform_cutoff {a b t : Nat}
    (h0 : t ≤ b → 2*a ≤ t) (h1 : t ≤ b → t ≠ 2*a) :
    min (2*a + 1) (b+1) ≤ t := by
  by_cases ht : t ≤ b
  · have := h0 ht
    have := h1 ht
    omega
  · omega

example : min (2*3+1) (6+1) = (7 : Nat) := by decide

end WideH2LowSide

#print axioms WideH2LowSide.recolorIndependent
#print axioms WideH2LowSide.pure_side_cardinality
#print axioms WideH2LowSide.single_vertex_forced
#print axioms WideH2LowSide.complement_exact
#print axioms WideH2LowSide.one_fresh_fits
#print axioms WideH2LowSide.nonadjacent_pair_contradicts_rainbow
#print axioms WideH2LowSide.uniform_cutoff
