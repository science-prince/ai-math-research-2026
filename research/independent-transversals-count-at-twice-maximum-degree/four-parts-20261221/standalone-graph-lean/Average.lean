import Std
namespace FiniteAvg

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

theorem sum_const (c : Rat) (m : Nat) :
    sumN (fun _ => c) m = (m : Rat)*c := by
  induction m with
  | zero => simp [sumN]
  | succ m ih =>
    rw [sumN, ih, Rat.natCast_add]
    grind

def A (m : Nat) (f : Nat → Rat) : Rat := (m : Rat)⁻¹ * sumN f m

theorem avg_congr {m : Nat} {f g : Nat → Rat}
    (h : ∀ i < m, f i = g i) : A m f = A m g := by
  unfold A
  rw [sum_congr f g m h]

theorem avg_add (m : Nat) (f g : Nat → Rat) :
    A m (fun x => f x + g x) = A m f + A m g := by
  unfold A
  rw [sum_add]
  grind

theorem avg_scale (m : Nat) (c : Rat) (f : Nat → Rat) :
    A m (fun x => c * f x) = c * A m f := by
  unfold A
  rw [sum_scale]
  grind

theorem avg_neg (m : Nat) (f : Nat → Rat) :
    A m (fun x => - f x) = - A m f := by
  simpa only [Rat.neg_mul, Rat.one_mul] using avg_scale m (-1) f

theorem avg_sub (m : Nat) (f g : Nat → Rat) :
    A m (fun x => f x - g x) = A m f - A m g := by
  simp only [Rat.sub_eq_add_neg, avg_add, avg_neg]

theorem avg_const {m : Nat} (hm : 0 < m) (c : Rat) : A m (fun _ => c) = c := by
  unfold A
  rw [sum_const]
  have hn : (m : Rat) ≠ 0 := by
    exact_mod_cast (by omega : m ≠ 0)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hn, Rat.one_mul]

theorem avg_swap (m n : Nat) (f : Nat → Nat → Rat) :
    A m (fun x => A n (f x)) = A n (fun y => A m (fun x => f x y)) := by
  unfold A
  rw [sum_scale, sum_scale, sum_swap]
  grind

theorem avg_nonneg {m : Nat} {f : Nat → Rat}
    (h : ∀ i < m, 0 ≤ f i) : 0 ≤ A m f := by
  apply Rat.mul_nonneg _ (sum_nonneg f m h)
  by_cases hm : m = 0
  · subst m
    change (0 : Rat) ≤ (0 : Rat)⁻¹
    simp
  · have h : 0 < ((m : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have H := Rat.inv_pos.mpr h
    grind

theorem avg_mono {m : Nat} {f g : Nat → Rat}
    (h : ∀ i < m, f i ≤ g i) : A m f ≤ A m g := by
  have h' : 0 ≤ A m (fun i => g i-f i) := avg_nonneg (fun i hi => by have := h i hi; grind)
  rw [avg_sub] at h'
  grind

theorem avg_const_mul (m : Nat) (c : Rat) (f : Nat → Rat) :
    A m (fun x => f x * c) = A m f * c := by
  simpa only [Rat.mul_comm _ c] using avg_scale m c f

theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have ht := Rat.mul_nonneg h' h'
    grind

theorem variance {m : Nat} (hm : 0 < m) (f : Nat → Rat) :
    A m f * A m f ≤ A m (fun x => f x * f x) := by
  let u := A m f
  have H : 0 ≤ A m (fun x => (f x-u)*(f x-u)) := avg_nonneg (fun _ _ => sq_nonneg _)
  have hEq : A m (fun x => (f x-u)*(f x-u)) =
     A m (fun x => f x*f x) - 2*u*u + u*u := by
    rw [avg_congr (g := fun x => f x*f x - (2*u)*f x + u*u) (fun x _ => by grind)]
    rw [avg_add, avg_sub, avg_scale, avg_const hm]
  rw [hEq] at H
  change u*u ≤ _
  grind

end FiniteAvg
