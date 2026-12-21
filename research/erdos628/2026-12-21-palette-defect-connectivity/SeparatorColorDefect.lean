import Std

namespace SeparatorColorDefect

theorem pasteColorings {V C : Type} (adj : V → V → Prop)
    (X Y : V → Prop) [DecidablePred X] (p q : V → C)
    (hex : ∀ ⦃u v⦄, adj u v → (X u ∧ X v) ∨ (Y u ∧ Y v))
    (hp : ∀ ⦃u v⦄, X u → X v → adj u v → p u ≠ p v)
    (hq : ∀ ⦃u v⦄, Y u → Y v → adj u v → q u ≠ q v)
    (hmatch : ∀ v, X v → Y v → p v = q v) :
    ∃ c : V → C, ∀ ⦃u v⦄, adj u v → c u ≠ c v := by
  let c := fun v => if X v then p v else q v
  refine ⟨c, ?_⟩
  intro u v huv
  rcases hex huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa [c, hu, hv] using hp hu hv huv
  · have hY (w : V) (hw : Y w) : c w = q w := by
      by_cases h : X w
      · simpa [c, h] using hmatch w h hw
      · simp [c, h]
    simpa only [hY u hu, hY v hv] using hq hu hv huv

theorem fresh_bound {t s d m keep : Nat}
    (hsize : d + m ≤ t) (hχ : s ≤ m + keep) (hkeep : keep ≤ d) :
    d - keep ≤ t - s := by omega

theorem critical_side_bound {k q t s d keep : Nat}
    (hG : k ≤ q + (d - keep)) (hf : d - keep ≤ t - s) (hs : s ≤ t) :
    k + s ≤ q + t := by omega

theorem anchored_boundary {k q t s a r : Nat}
    (hside : k + s ≤ q + t) (hanchor : q ≤ r) (hkr : r + a = k) :
    a + s ≤ t := by omega

theorem small_boundary_sides {k a b t s x y : Nat}
    (hk : a + b = k + 1) (ht : t ≤ b) (hs : 1 ≤ s)
    (hx : k + s ≤ x + t) (hy : k + s ≤ y + t) :
    a ≤ x ∧ a ≤ y := by omega

theorem nonempty_clique_intersection {t r occupied : Nat}
    (ht : t ≤ r + 1) (hfit : r + occupied ≤ t) (hocc : 1 ≤ occupied) :
    occupied = 1 ∧ t = r + 1 := by omega

theorem threshold {k a b t s x y cA cB : Nat}
    (hk : a + b = k + 1) (ht : t ≤ b) (hs : 1 ≤ s)
    (hx : k + s ≤ x + t) (hy : k + s ≤ y + t)
    (hanchor : a + s ≤ t)
    (hNA : a ≤ y → cA < b) (hNB : a ≤ x → cB < b)
    (hpalette : k ≤ max cA cB + s) :
    a ≤ s ∧ 2 * a ≤ t := by
  obtain ⟨hxa, hya⟩ := small_boundary_sides hk ht hs hx hy
  have hL := hNA hya
  have hR := hNB hxa
  omega

theorem threshold_sharp {t s a : Nat}
    (hsize : a + s ≤ t) (hchrom : a ≤ s) (ht : t = 2 * a) :
    s = a := by omega

theorem cutoff {t s a b : Nat}
    (hCuts : t ≤ b → a ≤ s ∧ a + s ≤ t) :
    min (2 * a) (b + 1) ≤ t := by
  by_cases ht : t ≤ b
  · have h := hCuts ht
    omega
  · omega

example : min (2 * 3) (6 + 1) = (6 : Nat) := by decide
example : min (2 * 4) (7 + 1) = (8 : Nat) := by decide

end SeparatorColorDefect

#print axioms SeparatorColorDefect.pasteColorings
#print axioms SeparatorColorDefect.fresh_bound
#print axioms SeparatorColorDefect.critical_side_bound
#print axioms SeparatorColorDefect.anchored_boundary
#print axioms SeparatorColorDefect.small_boundary_sides
#print axioms SeparatorColorDefect.nonempty_clique_intersection
#print axioms SeparatorColorDefect.threshold
#print axioms SeparatorColorDefect.threshold_sharp
#print axioms SeparatorColorDefect.cutoff
