import Std

namespace ExtensionFractional

def sumN (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sum_congr (f g : Nat → Rat) (n : Nat)
    (h : ∀ i < n, f i = g i) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : f n = g n := h n (by omega)
    rw [sumN, sumN, ih (fun i hi => h i (by omega)), he]

theorem sum_add (f g : Nat → Rat) (n : Nat) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => simp [sumN] <;> grind
  | succ n ih =>
    simp only [sumN, ih]
    grind

theorem sum_scale (f : Nat → Rat) (n : Nat) (c : Rat) :
    sumN (fun i => c * f i) n = c * sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN, ih]
    grind

theorem sum_swap (f : Nat → Nat → Rat) (m n : Nat) :
    sumN (fun i => sumN (f i) n) m = sumN (fun j => sumN (fun i => f i j) m) n := by
  induction n with
  | zero =>
    simp only [sumN]
    induction m with
    | zero => rfl
    | succ m hm => simp [sumN, hm] <;> grind
  | succ n ih =>
    simp only [sumN, sum_add, ih]

theorem sum_nonneg (f : Nat → Rat) (n : Nat)
    (h : ∀ i < n, 0 ≤ f i) : 0 ≤ sumN f n := by
  induction n with
  | zero => simp [sumN] <;> grind
  | succ n ih =>
    rw [sumN]
    have ha := ih (fun i hi => h i (by omega))
    have hb := h n (by omega)
    grind

def col (A : Nat → Nat → Rat) (y : Nat → Rat) (m j : Nat) : Rat :=
  sumN (fun i => y i * A i j) m

theorem dualUpper (A : Nat → Nat → Rat) (b z x y : Nat → Rat)
    (m n : Nat) (t : Rat)
    (hx : ∀ j < n, 0 ≤ x j)
    (hy : ∀ j < n, 0 ≤ col A y m j)
    (hz : sumN (fun i => y i*z i) m = 1)
    (hrow : ∀ i < m, b i = sumN (fun j => A i j*x j) n + z i*t) :
    t ≤ sumN (fun i => y i*b i) m := by
  have eb : sumN (fun i => y i*b i) m =
      sumN (fun i => y i*sumN (fun j => A i j*x j) n + t*(y i*z i)) m := by
    apply sum_congr
    intro i hi
    rw [hrow i hi]
    grind
  rw [sum_add, sum_scale _ _ t, hz, Rat.mul_one] at eb
  have ea : sumN (fun i => y i*sumN (fun j => A i j*x j) n) m =
      sumN (fun i => sumN (fun j => x j*(y i*A i j)) n) m := by
    apply sum_congr
    intro i _
    rw [← sum_scale]
    apply sum_congr
    intro j _
    grind
  rw [sum_swap] at ea
  have ec : sumN (fun j => sumN (fun i => x j*(y i*A i j)) m) n =
      sumN (fun j => x j*col A y m j) n := by
    apply sum_congr
    intro j _
    unfold col
    exact sum_scale _ _ _
  have hn : 0 ≤ sumN (fun j => x j*col A y m j) n :=
    sum_nonneg _ _ (fun j hj => Rat.mul_nonneg (hx j hj) (hy j hj))
  rw [ea, ec] at eb
  grind

end ExtensionFractional
#print axioms ExtensionFractional.dualUpper
