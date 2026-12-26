import Init

namespace LuckyFence

abbrev Assignment := Int → Int

def equivariant (f : Assignment) (p : Int) : Prop :=
  ∀ x k : Int, f (x + p*k) = f x + p*k

def invariant (B : Int → Int → Prop) (p : Int) : Prop :=
  ∀ x y k : Int, B (x+p*k) (y+p*k) ↔ B x y

def stable (B : Int → Int → Prop) (f : Assignment) : Prop :=
  ∀ x y, B x y → y < f x → f y < x

theorem from_positive (B : Int → Int → Prop) (f : Assignment)
    (symB : ∀ x y, B x y → B y x)
    (noDiag : ∀ x, ¬ B x x)
    (inv : ∀ x, f (f x) = x)
    (h : ∀ x y, x < y → y < f x → B x y → f y < x) :
    stable B f := by
  intro x y hy hyf
  rcases Int.lt_trichotomy x y with a|a|a
  · exact h x y a hyf hy
  · cases a
    exact False.elim (noDiag _ hy)
  · by_cases p : f y < x
    · exact p
    · have ne : f y ≠ x := by
        intro e
        have z := inv y
        rw [e] at z
        omega
      have xf : x < f y := by omega
      have z := h y x a xf (symB x y hy)
      omega

theorem check_window (B : Int → Int → Prop) (f : Assignment) (P R : Int)
    (hP : 0<P)
    (hb : invariant B P) (hf : equivariant f P)
    (cap : ∀ x, f x ≤ x+R)
    (audit : ∀ x, 0≤x → x<P → ∀ d, -R≤d → x+d < f x →
      B x (x+d) → f (x+d) < x) :
    stable B f := by
  intro x y hbxy hy
  by_cases low : y < x-R
  · have z := cap y
    omega
  · let z := x%P
    let k := x/P
    let d := y-x
    have xeq : z+P*k = x := Int.emod_add_mul_ediv x P
    have yeq : (z+d)+P*k = y := by dsimp [d]; omega
    have ht := (hb z (z+d) k)
    rw [xeq, yeq] at ht
    have xfx := hf z k
    rw [xeq] at xfx
    have yfx := hf (z+d) k
    rw [yeq] at yfx
    have hn : 0≤z := Int.emod_nonneg _ (by omega)
    have hl : z<P := Int.emod_lt_of_pos _ hP
    have t := audit z hn hl d (by dsimp [d]; omega) (by omega) (ht.1 hbxy)
    omega

#print axioms from_positive
#print axioms check_window

end LuckyFence
