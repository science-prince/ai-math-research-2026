import PairMoment
open FiniteAvg PairMoment

namespace FourAverage

abbrev F4 := Nat → Nat → Nat → Nat → Rat

def A4 (m : Nat) (f : F4) : Rat :=
  A m (fun x => A m (fun y => A m (fun z => A m (f x y z))))

theorem four_add (m : Nat) (f g : F4) :
    A4 m (fun a b c d => f a b c d + g a b c d) = A4 m f + A4 m g := by
  simp only [A4, avg_add]

theorem four_sub (m : Nat) (f g : F4) :
    A4 m (fun a b c d => f a b c d - g a b c d) = A4 m f - A4 m g := by
  simp only [A4, avg_sub]

theorem four_scale (m : Nat) (x : Rat) (f : F4) :
    A4 m (fun a b c d => x * f a b c d) = x * A4 m f := by
  simp only [A4, avg_scale]

theorem four_const {m : Nat} (hm : 0 < m) (x : Rat) :
    A4 m (fun _ _ _ _ => x) = x := by
  simp only [A4, avg_const hm]

theorem four_mono {m : Nat} {f g : F4}
    (h : ∀ a < m, ∀ b < m, ∀ c < m, ∀ d < m, f a b c d ≤ g a b c d) :
    A4 m f ≤ A4 m g :=
  avg_mono (fun a ha => avg_mono (fun b hb => avg_mono (fun c hc => avg_mono (h a ha b hb c hc))))

theorem four_congr {m : Nat} {f g : F4}
    (h : ∀ a < m, ∀ b < m, ∀ c < m, ∀ d < m, f a b c d = g a b c d) :
    A4 m f = A4 m g :=
  avg_congr (fun a ha => avg_congr (fun b hb => avg_congr (fun c hc => avg_congr (h a ha b hb c hc))))

theorem swap01 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun a b c d => f b a c d) := by
  exact avg_swap m m (fun a b => A m (fun c => A m (f a b c)))

theorem swap12 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun a b c d => f a c b d) := by
  exact avg_congr (fun a _ => avg_swap m m (fun b c => A m (f a b c)))

theorem swap23 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun a b c d => f a b d c) := by
  exact avg_congr (fun a _ => avg_congr (fun b _ => avg_swap m m (f a b)))

theorem four_pair {m : Nat} (hm : 0 < m) (f : Nat → Nat → Rat) :
    A4 m (fun a b _ _ => f a b) = A2 m f := by
  simp only [A4, A2, avg_const hm]

theorem four_disjoint (m : Nat) (f g : Nat → Nat → Rat) :
    A4 m (fun a b c d => f a b * g c d) = A2 m f * A2 m g := by
  simp only [A4, A2, avg_scale, avg_const_mul]

theorem four_wedge {m : Nat} (hm : 0 < m) (f g : Nat → Nat → Rat) :
    A4 m (fun a b c _ => f a b * g a c) =
      A m (fun a => row m f a * row m g a) := by
  simp only [A4, row, avg_const hm, avg_scale, avg_const_mul]

theorem four_wedge_defect1 {m : Nat} (hm : 0 < m) (f g : Nat → Nat → Rat) :
    A4 m (fun a b c _ => (f a b * g a c) * col m f b) =
      A2 m (fun a b => f a b * row m g a * col m f b) := by
  simp only [A4, A2, row, avg_const hm]
  apply avg_congr
  intro a _
  apply avg_congr
  intro b _
  rw [avg_const_mul, avg_scale]

theorem four_wedge_defect2 {m : Nat} (hm : 0 < m) (f g : Nat → Nat → Rat) :
    A4 m (fun a b c _ => (f a b * g a c) * col m g c) =
      A2 m (fun a c => g a c * row m f a * col m g c) := by
  rw [swap12]
  rw [four_congr (g := fun a b c _ => (g a b * f a c) * col m g b) (by intros; grind)]
  exact four_wedge_defect1 hm g f

theorem wedge_reserve {m : Nat} (hm : 0 < m) (f g u v : Nat → Nat → Rat)
    (hf : ∀ a < m, ∀ b < m, 0 ≤ f a b)
    (hg : ∀ a < m, ∀ c < m, 0 ≤ g a c)
    (hu : ∀ b < m, col m f b + row m u b ≤ 1/2)
    (hv : ∀ c < m, col m g c + row m v c ≤ 1/2) :
    A2 m (fun a b => f a b * row m g a * col m f b)
      + A2 m (fun a c => g a c * row m f a * col m g c) ≤
    A4 m (fun a b c d => (f a b*g a c)*(1-u b d-v c d)) := by
  rw [← four_wedge_defect1 hm, ← four_wedge_defect2 hm, ← four_add]
  unfold A4
  apply avg_mono
  intro a ha
  apply avg_mono
  intro b hb
  apply avg_mono
  intro c hc
  simp only [avg_const hm, avg_scale, avg_sub]
  rw [← Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.mul_nonneg (hf a ha b hb) (hg a ha c hc))
  have H := hu b hb
  have J := hv c hc
  unfold row at H J
  grind

#print axioms FourAverage.wedge_reserve
end FourAverage
