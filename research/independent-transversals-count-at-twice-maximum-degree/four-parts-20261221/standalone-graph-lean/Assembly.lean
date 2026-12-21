import Dense4
open FiniteAvg PairMoment FourAverage Dense4

namespace FourAssembly
set_option linter.unusedVariables false

theorem vertexMoment {m : Nat} (hm : 0 < m) (f g h : Nat → Rat) :
    (A m f + A m g + A m h)*(A m f + A m g + A m h) ≤
     A m (fun x => f x*f x) + A m (fun x => g x*g x) + A m (fun x => h x*h x)
        + 2*(A m (fun x => f x*g x)+A m (fun x => f x*h x)+A m (fun x => g x*h x)) := by
  have H := variance hm (fun x => f x + g x + h x)
  simp only [avg_add] at H
  have eq : A m (fun x => (f x+g x+h x)*(f x+g x+h x)) =
     A m (fun x => f x*f x + g x*g x + h x*h x +
          2*(f x*g x+f x*h x+g x*h x)) := by
    apply avg_congr
    intro i hi
    grind
  rw [eq] at H
  simp only [avg_add, avg_scale] at H
  exact H

theorem pair_split {m : Nat} (f : Nat → Nat → Rat)
    (u₁ u₂ v₁ v₂ : Nat → Rat)
    (hb : ∀ x < m, ∀ y < m, 0 ≤ f x y ∧ f x y ≤ 1)
    (hr : ∀ x < m, row m f x + (u₁ x + u₂ x) ≤ 1/2)
    (hs : ∀ y < m, col m f y + (v₁ y + v₂ y) ≤ 1/2)
    (hu : ∀ x < m, 0 ≤ u₁ x + u₂ x) (hv : ∀ y < m, 0 ≤ v₁ y + v₂ y) :
   (A m (fun x => row m f x * u₁ x) + A m (fun x => row m f x * u₂ x)
      + A m (fun y => col m f y * v₁ y) + A m (fun y => col m f y * v₂ y))/2
   - A2 m (fun x y => f x y * u₁ x * col m f y)
   - A2 m (fun x y => f x y * u₂ x * col m f y)
   - A2 m (fun x y => f x y * v₁ y * row m f x)
   - A2 m (fun x y => f x y * v₂ y * row m f x) ≤ E m f := by
   have K := pair_defect m f (fun x => u₁ x+u₂ x) (fun y => v₁ y+v₂ y) hb hr hs hu hv
   rw [pair_rearrange] at K
   simp only [Rat.mul_add, Rat.add_mul, avg_add, pair_add] at K
   grind

def cap0 (m : Nat) (G : Box) : Prop := ∀ x < m, row m G.a.val x + row m G.b.val x + row m G.c.val x ≤ 1/2
theorem meanCap0 (m : Nat) (hm : 0 < m) (G : Box) (h : cap0 m G) : A2 m G.a.val + A2 m G.b.val + A2 m G.c.val ≤ 1/2 := by
  have H : A m (fun x => row m G.a.val x + row m G.b.val x + row m G.c.val x) ≤ A m (fun _ => 1/2) := avg_mono h
  simpa only [avg_add, row_mean, col_mean, avg_const hm] using H
def cap1 (m : Nat) (G : Box) : Prop := ∀ x < m, col m G.a.val x + row m G.d.val x + row m G.e.val x ≤ 1/2
theorem meanCap1 (m : Nat) (hm : 0 < m) (G : Box) (h : cap1 m G) : A2 m G.a.val + A2 m G.d.val + A2 m G.e.val ≤ 1/2 := by
  have H : A m (fun x => col m G.a.val x + row m G.d.val x + row m G.e.val x) ≤ A m (fun _ => 1/2) := avg_mono h
  simpa only [avg_add, row_mean, col_mean, avg_const hm] using H
def cap2 (m : Nat) (G : Box) : Prop := ∀ x < m, col m G.b.val x + col m G.d.val x + row m G.f.val x ≤ 1/2
theorem meanCap2 (m : Nat) (hm : 0 < m) (G : Box) (h : cap2 m G) : A2 m G.b.val + A2 m G.d.val + A2 m G.f.val ≤ 1/2 := by
  have H : A m (fun x => col m G.b.val x + col m G.d.val x + row m G.f.val x) ≤ A m (fun _ => 1/2) := avg_mono h
  simpa only [avg_add, row_mean, col_mean, avg_const hm] using H
def cap3 (m : Nat) (G : Box) : Prop := ∀ x < m, col m G.c.val x + col m G.e.val x + col m G.f.val x ≤ 1/2
theorem meanCap3 (m : Nat) (hm : 0 < m) (G : Box) (h : cap3 m G) : A2 m G.c.val + A2 m G.e.val + A2 m G.f.val ≤ 1/2 := by
  have H : A m (fun x => col m G.c.val x + col m G.e.val x + col m G.f.val x) ≤ A m (fun _ => 1/2) := avg_mono h
  simpa only [avg_add, row_mean, col_mean, avg_const hm] using H
theorem pa (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.a.val x y)) = A2 m G.a.val := by
  rw [perm0123]
  exact four_pair hm _
theorem pb (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.b.val x z)) = A2 m G.b.val := by
  rw [perm0213]
  exact four_pair hm _
theorem pc (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.c.val x w)) = A2 m G.c.val := by
  rw [perm0231]
  exact four_pair hm _
theorem pd (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.d.val y z)) = A2 m G.d.val := by
  rw [perm2013]
  exact four_pair hm _
theorem pe (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.e.val y w)) = A2 m G.e.val := by
  rw [perm2031]
  exact four_pair hm _
theorem pf (m : Nat) (hm : 0 < m) (G : Box) : A4 m (fun x y z w => (G.f.val z w)) = A2 m G.f.val := by
  rw [perm2301]
  exact four_pair hm _
theorem opp0 (m : Nat) (G : Box) : A4 m (fun x y z w => (G.a.val x y)*(G.f.val z w)) = (A2 m G.a.val)*(A2 m G.f.val) := by
  rw [perm0123]
  exact four_disjoint m _ _
theorem opp1 (m : Nat) (G : Box) : A4 m (fun x y z w => (G.b.val x z)*(G.e.val y w)) = (A2 m G.b.val)*(A2 m G.e.val) := by
  rw [perm0213]
  exact four_disjoint m _ _
theorem opp2 (m : Nat) (G : Box) : A4 m (fun x y z w => (G.c.val x w)*(G.d.val y z)) = (A2 m G.c.val)*(A2 m G.d.val) := by
  rw [perm0231]
  exact four_disjoint m _ _
def w012 (m : Nat) (G : Box) : Rat := (A m (fun x => row m G.a.val x * row m G.b.val x))
def r012 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.a.val x y * row m G.b.val x * col m G.a.val y))
def r021 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.b.val x y * row m G.a.val x * col m G.b.val y))
def l012 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.a.val x y)*(G.b.val x z)*(1-(G.e.val y w)-(G.f.val z w)))
theorem meanw012 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.a.val x y)*(G.b.val x z))) = w012 m G := by
  rw [perm0123]
  exact four_wedge hm G.a.val G.b.val
theorem lowerl012 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap1 m G) (hk : cap2 m G) :
    r012 m G + r021 m G ≤ l012 m G := by
  have uj : ∀ x < m, col m G.a.val x + row m G.e.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.d x
    grind
  have uk : ∀ x < m, col m G.b.val x + row m G.f.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.d x
    grind
  have H := wedge_reserve hm G.a.val G.b.val G.e.val G.f.val
    (fun x _ y _ => (bit_bounds (G.a x y)).1)
    (fun x _ y _ => (bit_bounds (G.b x y)).1) uj uk
  have eqj : A2 m (fun x y => G.a.val x y * row m G.b.val x * col m G.a.val y) = r012 m G := by
    rfl
  have eqk : A2 m (fun x y => G.b.val x y * row m G.a.val x * col m G.b.val y) = r021 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l012
  rw [perm0123]
  exact H
def w013 (m : Nat) (G : Box) : Rat := (A m (fun x => row m G.a.val x * row m G.c.val x))
def r013 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.a.val x y * row m G.c.val x * col m G.a.val y))
def r031 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.c.val x y * row m G.a.val x * col m G.c.val y))
def l013 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.a.val x y)*(G.c.val x w)*(1-(G.d.val y z)-(G.f.val z w)))
theorem meanw013 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.a.val x y)*(G.c.val x w))) = w013 m G := by
  rw [perm0132]
  exact four_wedge hm G.a.val G.c.val
theorem lowerl013 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap1 m G) (hk : cap3 m G) :
    r013 m G + r031 m G ≤ l013 m G := by
  have uj : ∀ x < m, col m G.a.val x + row m G.d.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.e x
    grind
  have uk : ∀ x < m, col m G.c.val x + col m G.f.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.e x
    grind
  have H := wedge_reserve hm G.a.val G.c.val G.d.val (tr G.f.val)
    (fun x _ y _ => (bit_bounds (G.a x y)).1)
    (fun x _ y _ => (bit_bounds (G.c x y)).1) uj uk
  have eqj : A2 m (fun x y => G.a.val x y * row m G.c.val x * col m G.a.val y) = r013 m G := by
    rfl
  have eqk : A2 m (fun x y => G.c.val x y * row m G.a.val x * col m G.c.val y) = r031 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l013
  rw [perm0132]
  exact H
def w023 (m : Nat) (G : Box) : Rat := (A m (fun x => row m G.b.val x * row m G.c.val x))
def r023 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.b.val x y * row m G.c.val x * col m G.b.val y))
def r032 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.c.val x y * row m G.b.val x * col m G.c.val y))
def l023 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.b.val x z)*(G.c.val x w)*(1-(G.d.val y z)-(G.e.val y w)))
theorem meanw023 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.b.val x z)*(G.c.val x w))) = w023 m G := by
  rw [perm0312]
  exact four_wedge hm G.b.val G.c.val
theorem lowerl023 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap2 m G) (hk : cap3 m G) :
    r023 m G + r032 m G ≤ l023 m G := by
  have uj : ∀ x < m, col m G.b.val x + col m G.d.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.f x
    grind
  have uk : ∀ x < m, col m G.c.val x + col m G.e.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.f x
    grind
  have H := wedge_reserve hm G.b.val G.c.val (tr G.d.val) (tr G.e.val)
    (fun x _ y _ => (bit_bounds (G.b x y)).1)
    (fun x _ y _ => (bit_bounds (G.c x y)).1) uj uk
  have eqj : A2 m (fun x y => G.b.val x y * row m G.c.val x * col m G.b.val y) = r023 m G := by
    rfl
  have eqk : A2 m (fun x y => G.c.val x y * row m G.b.val x * col m G.c.val y) = r032 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l023
  rw [perm0312]
  exact H
def w102 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.a.val x * row m G.d.val x))
def r102 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.a.val x y * row m G.d.val y * row m G.a.val x))
def r120 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.d.val x y * col m G.a.val x * col m G.d.val y))
def l102 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.a.val x y)*(G.d.val y z)*(1-(G.c.val x w)-(G.f.val z w)))
theorem meanw102 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.a.val x y)*(G.d.val y z))) = w102 m G := by
  rw [perm1023]
  exact four_wedge hm (tr G.a.val) G.d.val
theorem lowerl102 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap2 m G) :
    r102 m G + r120 m G ≤ l102 m G := by
  have uj : ∀ x < m, row m G.a.val x + row m G.c.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.b x
    grind
  have uk : ∀ x < m, col m G.d.val x + row m G.f.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.b x
    grind
  have H := wedge_reserve hm (tr G.a.val) G.d.val G.c.val G.f.val
    (fun x _ y _ => (bit_bounds (G.a y x)).1)
    (fun x _ y _ => (bit_bounds (G.d x y)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.a.val) x y * row m G.d.val x * col m (tr G.a.val) y) = r102 m G := by
    rw [pair_swap m (fun x y => (tr G.a.val) x y * row m G.d.val x * col m (tr G.a.val) y)]
    rfl
  have eqk : A2 m (fun x y => G.d.val x y * row m (tr G.a.val) x * col m G.d.val y) = r120 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l102
  rw [perm1023]
  exact H
def w103 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.a.val x * row m G.e.val x))
def r103 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.a.val x y * row m G.e.val y * row m G.a.val x))
def r130 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.e.val x y * col m G.a.val x * col m G.e.val y))
def l103 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.a.val x y)*(G.e.val y w)*(1-(G.b.val x z)-(G.f.val z w)))
theorem meanw103 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.a.val x y)*(G.e.val y w))) = w103 m G := by
  rw [perm1032]
  exact four_wedge hm (tr G.a.val) G.e.val
theorem lowerl103 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap3 m G) :
    r103 m G + r130 m G ≤ l103 m G := by
  have uj : ∀ x < m, row m G.a.val x + row m G.b.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.c x
    grind
  have uk : ∀ x < m, col m G.e.val x + col m G.f.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.c x
    grind
  have H := wedge_reserve hm (tr G.a.val) G.e.val G.b.val (tr G.f.val)
    (fun x _ y _ => (bit_bounds (G.a y x)).1)
    (fun x _ y _ => (bit_bounds (G.e x y)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.a.val) x y * row m G.e.val x * col m (tr G.a.val) y) = r103 m G := by
    rw [pair_swap m (fun x y => (tr G.a.val) x y * row m G.e.val x * col m (tr G.a.val) y)]
    rfl
  have eqk : A2 m (fun x y => G.e.val x y * row m (tr G.a.val) x * col m G.e.val y) = r130 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l103
  rw [perm1032]
  exact H
def w123 (m : Nat) (G : Box) : Rat := (A m (fun x => row m G.d.val x * row m G.e.val x))
def r123 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.d.val x y * row m G.e.val x * col m G.d.val y))
def r132 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.e.val x y * row m G.d.val x * col m G.e.val y))
def l123 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.d.val y z)*(G.e.val y w)*(1-(G.b.val x z)-(G.c.val x w)))
theorem meanw123 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.d.val y z)*(G.e.val y w))) = w123 m G := by
  rw [perm3012]
  exact four_wedge hm G.d.val G.e.val
theorem lowerl123 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap2 m G) (hk : cap3 m G) :
    r123 m G + r132 m G ≤ l123 m G := by
  have uj : ∀ x < m, col m G.d.val x + col m G.b.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.f x
    grind
  have uk : ∀ x < m, col m G.e.val x + col m G.c.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.f x
    grind
  have H := wedge_reserve hm G.d.val G.e.val (tr G.b.val) (tr G.c.val)
    (fun x _ y _ => (bit_bounds (G.d x y)).1)
    (fun x _ y _ => (bit_bounds (G.e x y)).1) uj uk
  have eqj : A2 m (fun x y => G.d.val x y * row m G.e.val x * col m G.d.val y) = r123 m G := by
    rfl
  have eqk : A2 m (fun x y => G.e.val x y * row m G.d.val x * col m G.e.val y) = r132 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l123
  rw [perm3012]
  exact H
def w201 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.b.val x * col m G.d.val x))
def r201 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.b.val x y * col m G.d.val y * row m G.b.val x))
def r210 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.d.val x y * col m G.b.val y * row m G.d.val x))
def l201 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.b.val x z)*(G.d.val y z)*(1-(G.c.val x w)-(G.e.val y w)))
theorem meanw201 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.b.val x z)*(G.d.val y z))) = w201 m G := by
  rw [perm1203]
  exact four_wedge hm (tr G.b.val) (tr G.d.val)
theorem lowerl201 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap1 m G) :
    r201 m G + r210 m G ≤ l201 m G := by
  have uj : ∀ x < m, row m G.b.val x + row m G.c.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.a x
    grind
  have uk : ∀ x < m, row m G.d.val x + row m G.e.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.a x
    grind
  have H := wedge_reserve hm (tr G.b.val) (tr G.d.val) G.c.val G.e.val
    (fun x _ y _ => (bit_bounds (G.b y x)).1)
    (fun x _ y _ => (bit_bounds (G.d y x)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.b.val) x y * row m (tr G.d.val) x * col m (tr G.b.val) y) = r201 m G := by
    rw [pair_swap m (fun x y => (tr G.b.val) x y * row m (tr G.d.val) x * col m (tr G.b.val) y)]
    rfl
  have eqk : A2 m (fun x y => (tr G.d.val) x y * row m (tr G.b.val) x * col m (tr G.d.val) y) = r210 m G := by
    rw [pair_swap m (fun x y => (tr G.d.val) x y * row m (tr G.b.val) x * col m (tr G.d.val) y)]
    rfl
  rw [eqj, eqk] at H
  unfold l201
  rw [perm1203]
  exact H
def w203 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.b.val x * row m G.f.val x))
def r203 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.b.val x y * row m G.f.val y * row m G.b.val x))
def r230 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.f.val x y * col m G.b.val x * col m G.f.val y))
def l203 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.b.val x z)*(G.f.val z w)*(1-(G.a.val x y)-(G.e.val y w)))
theorem meanw203 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.b.val x z)*(G.f.val z w))) = w203 m G := by
  rw [perm1302]
  exact four_wedge hm (tr G.b.val) G.f.val
theorem lowerl203 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap3 m G) :
    r203 m G + r230 m G ≤ l203 m G := by
  have uj : ∀ x < m, row m G.b.val x + row m G.a.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.c x
    grind
  have uk : ∀ x < m, col m G.f.val x + col m G.e.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.c x
    grind
  have H := wedge_reserve hm (tr G.b.val) G.f.val G.a.val (tr G.e.val)
    (fun x _ y _ => (bit_bounds (G.b y x)).1)
    (fun x _ y _ => (bit_bounds (G.f x y)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.b.val) x y * row m G.f.val x * col m (tr G.b.val) y) = r203 m G := by
    rw [pair_swap m (fun x y => (tr G.b.val) x y * row m G.f.val x * col m (tr G.b.val) y)]
    rfl
  have eqk : A2 m (fun x y => G.f.val x y * row m (tr G.b.val) x * col m G.f.val y) = r230 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l203
  rw [perm1302]
  exact H
def w213 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.d.val x * row m G.f.val x))
def r213 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.d.val x y * row m G.f.val y * row m G.d.val x))
def r231 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.f.val x y * col m G.d.val x * col m G.f.val y))
def l213 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.d.val y z)*(G.f.val z w)*(1-(G.a.val x y)-(G.c.val x w)))
theorem meanw213 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.d.val y z)*(G.f.val z w))) = w213 m G := by
  rw [perm3102]
  exact four_wedge hm (tr G.d.val) G.f.val
theorem lowerl213 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap1 m G) (hk : cap3 m G) :
    r213 m G + r231 m G ≤ l213 m G := by
  have uj : ∀ x < m, row m G.d.val x + col m G.a.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.e x
    grind
  have uk : ∀ x < m, col m G.f.val x + col m G.c.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.e x
    grind
  have H := wedge_reserve hm (tr G.d.val) G.f.val (tr G.a.val) (tr G.c.val)
    (fun x _ y _ => (bit_bounds (G.d y x)).1)
    (fun x _ y _ => (bit_bounds (G.f x y)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.d.val) x y * row m G.f.val x * col m (tr G.d.val) y) = r213 m G := by
    rw [pair_swap m (fun x y => (tr G.d.val) x y * row m G.f.val x * col m (tr G.d.val) y)]
    rfl
  have eqk : A2 m (fun x y => G.f.val x y * row m (tr G.d.val) x * col m G.f.val y) = r231 m G := by
    rfl
  rw [eqj, eqk] at H
  unfold l213
  rw [perm3102]
  exact H
def w301 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.c.val x * col m G.e.val x))
def r301 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.c.val x y * col m G.e.val y * row m G.c.val x))
def r310 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.e.val x y * col m G.c.val y * row m G.e.val x))
def l301 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.c.val x w)*(G.e.val y w)*(1-(G.b.val x z)-(G.d.val y z)))
theorem meanw301 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.c.val x w)*(G.e.val y w))) = w301 m G := by
  rw [perm1230]
  exact four_wedge hm (tr G.c.val) (tr G.e.val)
theorem lowerl301 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap1 m G) :
    r301 m G + r310 m G ≤ l301 m G := by
  have uj : ∀ x < m, row m G.c.val x + row m G.b.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.a x
    grind
  have uk : ∀ x < m, row m G.e.val x + row m G.d.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.a x
    grind
  have H := wedge_reserve hm (tr G.c.val) (tr G.e.val) G.b.val G.d.val
    (fun x _ y _ => (bit_bounds (G.c y x)).1)
    (fun x _ y _ => (bit_bounds (G.e y x)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.c.val) x y * row m (tr G.e.val) x * col m (tr G.c.val) y) = r301 m G := by
    rw [pair_swap m (fun x y => (tr G.c.val) x y * row m (tr G.e.val) x * col m (tr G.c.val) y)]
    rfl
  have eqk : A2 m (fun x y => (tr G.e.val) x y * row m (tr G.c.val) x * col m (tr G.e.val) y) = r310 m G := by
    rw [pair_swap m (fun x y => (tr G.e.val) x y * row m (tr G.c.val) x * col m (tr G.e.val) y)]
    rfl
  rw [eqj, eqk] at H
  unfold l301
  rw [perm1230]
  exact H
def w302 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.c.val x * col m G.f.val x))
def r302 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.c.val x y * col m G.f.val y * row m G.c.val x))
def r320 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.f.val x y * col m G.c.val y * row m G.f.val x))
def l302 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.c.val x w)*(G.f.val z w)*(1-(G.a.val x y)-(G.d.val y z)))
theorem meanw302 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.c.val x w)*(G.f.val z w))) = w302 m G := by
  rw [perm1320]
  exact four_wedge hm (tr G.c.val) (tr G.f.val)
theorem lowerl302 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap0 m G) (hk : cap2 m G) :
    r302 m G + r320 m G ≤ l302 m G := by
  have uj : ∀ x < m, row m G.c.val x + row m G.a.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.b x
    grind
  have uk : ∀ x < m, row m G.f.val x + col m G.d.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.b x
    grind
  have H := wedge_reserve hm (tr G.c.val) (tr G.f.val) G.a.val (tr G.d.val)
    (fun x _ y _ => (bit_bounds (G.c y x)).1)
    (fun x _ y _ => (bit_bounds (G.f y x)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.c.val) x y * row m (tr G.f.val) x * col m (tr G.c.val) y) = r302 m G := by
    rw [pair_swap m (fun x y => (tr G.c.val) x y * row m (tr G.f.val) x * col m (tr G.c.val) y)]
    rfl
  have eqk : A2 m (fun x y => (tr G.f.val) x y * row m (tr G.c.val) x * col m (tr G.f.val) y) = r320 m G := by
    rw [pair_swap m (fun x y => (tr G.f.val) x y * row m (tr G.c.val) x * col m (tr G.f.val) y)]
    rfl
  rw [eqj, eqk] at H
  unfold l302
  rw [perm1320]
  exact H
def w312 (m : Nat) (G : Box) : Rat := (A m (fun x => col m G.e.val x * col m G.f.val x))
def r312 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.e.val x y * col m G.f.val y * row m G.e.val x))
def r321 (m : Nat) (G : Box) : Rat := (A2 m (fun x y => G.f.val x y * col m G.e.val y * row m G.f.val x))
def l312 (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => (G.e.val y w)*(G.f.val z w)*(1-(G.a.val x y)-(G.b.val x z)))
theorem meanw312 (m : Nat) (hm : 0 < m) (G : Box) : (A4 m (fun x y z w => (G.e.val y w)*(G.f.val z w))) = w312 m G := by
  rw [perm3120]
  exact four_wedge hm (tr G.e.val) (tr G.f.val)
theorem lowerl312 (m : Nat) (hm : 0 < m) (G : Box) (hj : cap1 m G) (hk : cap2 m G) :
    r312 m G + r321 m G ≤ l312 m G := by
  have uj : ∀ x < m, row m G.e.val x + col m G.a.val x ≤ 1/2 := by
    intro x hx; have H := hj x hx
    have J := row_nonneg m G.d x
    grind
  have uk : ∀ x < m, row m G.f.val x + col m G.b.val x ≤ 1/2 := by
    intro x hx; have H := hk x hx
    have J := col_nonneg m G.d x
    grind
  have H := wedge_reserve hm (tr G.e.val) (tr G.f.val) (tr G.a.val) (tr G.b.val)
    (fun x _ y _ => (bit_bounds (G.e y x)).1)
    (fun x _ y _ => (bit_bounds (G.f y x)).1) uj uk
  have eqj : A2 m (fun x y => (tr G.e.val) x y * row m (tr G.f.val) x * col m (tr G.e.val) y) = r312 m G := by
    rw [pair_swap m (fun x y => (tr G.e.val) x y * row m (tr G.f.val) x * col m (tr G.e.val) y)]
    rfl
  have eqk : A2 m (fun x y => (tr G.f.val) x y * row m (tr G.e.val) x * col m (tr G.f.val) y) = r321 m G := by
    rw [pair_swap m (fun x y => (tr G.f.val) x y * row m (tr G.e.val) x * col m (tr G.f.val) y)]
    rfl
  rw [eqj, eqk] at H
  unfold l312
  rw [perm3120]
  exact H
def probability (m : Nat) (G : Box) : Rat := A4 m (fun x y z w => bit !((G.a x y) || (G.b x z) || (G.c x w) || (G.d y z) || (G.e y w) || (G.f z w)))
def T (m : Nat) (G : Box) : Rat := A2 m G.a.val + A2 m G.b.val + A2 m G.c.val + A2 m G.d.val + A2 m G.e.val + A2 m G.f.val
def D (m : Nat) (G : Box) : Rat := (A2 m G.a.val)*(A2 m G.f.val) + (A2 m G.b.val)*(A2 m G.e.val) + (A2 m G.c.val)*(A2 m G.d.val)
def W (m : Nat) (G : Box) : Rat := w012 m G + w013 m G + w023 m G + w102 m G + w103 m G + w123 m G + w201 m G + w203 m G + w213 m G + w301 m G + w302 m G + w312 m G
def R (m : Nat) (G : Box) : Rat := (r012 m G + r021 m G) + (r013 m G + r031 m G) + (r023 m G + r032 m G) + (r102 m G + r120 m G) + (r103 m G + r130 m G) + (r123 m G + r132 m G) + (r201 m G + r210 m G) + (r203 m G + r230 m G) + (r213 m G + r231 m G) + (r301 m G + r310 m G) + (r302 m G + r320 m G) + (r312 m G + r321 m G)
def LL (m : Nat) (G : Box) : Rat := l012 m G + l013 m G + l023 m G + l102 m G + l103 m G + l123 m G + l201 m G + l203 m G + l213 m G + l301 m G + l302 m G + l312 m G
def E0 (m : Nat) (G : Box) : Rat := E m G.a.val + E m G.b.val + E m G.c.val + E m G.d.val + E m G.e.val + E m G.f.val
theorem graph_point (m : Nat) (hm : 0 < m) (G : Box) : 4 - 4*T m G + 4*D m G + W m G + LL m G ≤
    4*probability m G := by
  have H := four_mono (m := m) (fun x _ y _ z _ w _ =>
    point (G.a x y) (G.b x z) (G.c x w) (G.d y z) (G.e y w) (G.f z w))
  simp only [four_add, four_sub, four_scale, four_const hm] at H
  change 4 - 4*(A4 m (fun x y z w => (G.a.val x y)) + A4 m (fun x y z w => (G.b.val x z)) + A4 m (fun x y z w => (G.c.val x w)) + A4 m (fun x y z w => (G.d.val y z)) + A4 m (fun x y z w => (G.e.val y w)) + A4 m (fun x y z w => (G.f.val z w)))
    + 4*(A4 m (fun x y z w => (G.a.val x y)*(G.f.val z w)) + A4 m (fun x y z w => (G.b.val x z)*(G.e.val y w)) + A4 m (fun x y z w => (G.c.val x w)*(G.d.val y z)))
    + ((A4 m (fun x y z w => (G.a.val x y)*(G.b.val x z))) + (A4 m (fun x y z w => (G.a.val x y)*(G.c.val x w))) + (A4 m (fun x y z w => (G.b.val x z)*(G.c.val x w))) + (A4 m (fun x y z w => (G.a.val x y)*(G.d.val y z))) + (A4 m (fun x y z w => (G.a.val x y)*(G.e.val y w))) + (A4 m (fun x y z w => (G.d.val y z)*(G.e.val y w))) + (A4 m (fun x y z w => (G.b.val x z)*(G.d.val y z))) + (A4 m (fun x y z w => (G.b.val x z)*(G.f.val z w))) + (A4 m (fun x y z w => (G.d.val y z)*(G.f.val z w))) + (A4 m (fun x y z w => (G.c.val x w)*(G.e.val y w))) + (A4 m (fun x y z w => (G.c.val x w)*(G.f.val z w))) + (A4 m (fun x y z w => (G.e.val y w)*(G.f.val z w)))) + LL m G ≤ 4*probability m G at H
  rw [pa m hm G, pb m hm G, pc m hm G, pd m hm G, pe m hm G, pf m hm G] at H
  rw [opp0 m G, opp1 m G, opp2 m G] at H
  rw [meanw012 m hm G, meanw013 m hm G, meanw023 m hm G, meanw102 m hm G, meanw103 m hm G, meanw123 m hm G, meanw201 m hm G, meanw203 m hm G, meanw213 m hm G, meanw301 m hm G, meanw302 m hm G, meanw312 m hm G] at H
  exact H

theorem sum_R (m : Nat) (hm : 0 < m) (G : Box) (h0 : cap0 m G) (h1 : cap1 m G) (h2 : cap2 m G) (h3 : cap3 m G) : R m G ≤ LL m G := by
  unfold R LL
  have H012 := lowerl012 m hm G h1 h2
  have H013 := lowerl013 m hm G h1 h3
  have H023 := lowerl023 m hm G h2 h3
  have H102 := lowerl102 m hm G h0 h2
  have H103 := lowerl103 m hm G h0 h3
  have H123 := lowerl123 m hm G h2 h3
  have H201 := lowerl201 m hm G h0 h1
  have H203 := lowerl203 m hm G h0 h3
  have H213 := lowerl213 m hm G h1 h3
  have H301 := lowerl301 m hm G h0 h1
  have H302 := lowerl302 m hm G h0 h2
  have H312 := lowerl312 m hm G h1 h2
  grind
theorem avg_mul_comm (m : Nat) (f g : Nat → Rat) :
    A m (fun x => f x*g x) = A m (fun x => g x*f x) := by
  apply avg_congr
  intro x hx
  exact Rat.mul_comm _ _

theorem splita (m : Nat) (G : Box) (hi : cap0 m G) (hj : cap1 m G) :
    (w012 m G + w013 m G + w102 m G + w103 m G)/2 - r012 m G - r013 m G - r102 m G - r103 m G ≤ E m G.a.val := by
  have K := pair_split (m := m) G.a.val (row m G.b.val) (row m G.c.val) (row m G.d.val) (row m G.e.val)
    (fun x _ y _ => bit_bounds (G.a x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := row_nonneg m G.b x;
                    have K := row_nonneg m G.c x; grind)
    (fun x hx => by have J := row_nonneg m G.d x;
                    have K := row_nonneg m G.e x; grind)
  unfold w012 w013 w102 w103
  exact K
theorem splitb (m : Nat) (G : Box) (hi : cap0 m G) (hj : cap2 m G) :
    (w012 m G + w023 m G + w201 m G + w203 m G)/2 - r021 m G - r023 m G - r201 m G - r203 m G ≤ E m G.b.val := by
  have K := pair_split (m := m) G.b.val (row m G.a.val) (row m G.c.val) (col m G.d.val) (row m G.f.val)
    (fun x _ y _ => bit_bounds (G.b x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := row_nonneg m G.a x;
                    have K := row_nonneg m G.c x; grind)
    (fun x hx => by have J := col_nonneg m G.d x;
                    have K := row_nonneg m G.f x; grind)
  unfold w012 w023 w201 w203
  rw [avg_mul_comm m (row m G.a.val) (row m G.b.val)]
  exact K
theorem splitc (m : Nat) (G : Box) (hi : cap0 m G) (hj : cap3 m G) :
    (w013 m G + w023 m G + w301 m G + w302 m G)/2 - r031 m G - r032 m G - r301 m G - r302 m G ≤ E m G.c.val := by
  have K := pair_split (m := m) G.c.val (row m G.a.val) (row m G.b.val) (col m G.e.val) (col m G.f.val)
    (fun x _ y _ => bit_bounds (G.c x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := row_nonneg m G.a x;
                    have K := row_nonneg m G.b x; grind)
    (fun x hx => by have J := col_nonneg m G.e x;
                    have K := col_nonneg m G.f x; grind)
  unfold w013 w023 w301 w302
  rw [avg_mul_comm m (row m G.a.val) (row m G.c.val)]
  rw [avg_mul_comm m (row m G.b.val) (row m G.c.val)]
  exact K
theorem splitd (m : Nat) (G : Box) (hi : cap1 m G) (hj : cap2 m G) :
    (w102 m G + w123 m G + w201 m G + w213 m G)/2 - r120 m G - r123 m G - r210 m G - r213 m G ≤ E m G.d.val := by
  have K := pair_split (m := m) G.d.val (col m G.a.val) (row m G.e.val) (col m G.b.val) (row m G.f.val)
    (fun x _ y _ => bit_bounds (G.d x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := col_nonneg m G.a x;
                    have K := row_nonneg m G.e x; grind)
    (fun x hx => by have J := col_nonneg m G.b x;
                    have K := row_nonneg m G.f x; grind)
  unfold w102 w123 w201 w213
  rw [avg_mul_comm m (col m G.a.val) (row m G.d.val)]
  rw [avg_mul_comm m (col m G.b.val) (col m G.d.val)]
  exact K
theorem splite (m : Nat) (G : Box) (hi : cap1 m G) (hj : cap3 m G) :
    (w103 m G + w123 m G + w301 m G + w312 m G)/2 - r130 m G - r132 m G - r310 m G - r312 m G ≤ E m G.e.val := by
  have K := pair_split (m := m) G.e.val (col m G.a.val) (row m G.d.val) (col m G.c.val) (col m G.f.val)
    (fun x _ y _ => bit_bounds (G.e x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := col_nonneg m G.a x;
                    have K := row_nonneg m G.d x; grind)
    (fun x hx => by have J := col_nonneg m G.c x;
                    have K := col_nonneg m G.f x; grind)
  unfold w103 w123 w301 w312
  rw [avg_mul_comm m (col m G.a.val) (row m G.e.val)]
  rw [avg_mul_comm m (row m G.d.val) (row m G.e.val)]
  rw [avg_mul_comm m (col m G.c.val) (col m G.e.val)]
  exact K
theorem splitf (m : Nat) (G : Box) (hi : cap2 m G) (hj : cap3 m G) :
    (w203 m G + w213 m G + w302 m G + w312 m G)/2 - r230 m G - r231 m G - r320 m G - r321 m G ≤ E m G.f.val := by
  have K := pair_split (m := m) G.f.val (col m G.b.val) (col m G.d.val) (col m G.c.val) (col m G.e.val)
    (fun x _ y _ => bit_bounds (G.f x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := col_nonneg m G.b x;
                    have K := col_nonneg m G.d x; grind)
    (fun x hx => by have J := col_nonneg m G.c x;
                    have K := col_nonneg m G.e x; grind)
  unfold w203 w213 w302 w312
  rw [avg_mul_comm m (col m G.b.val) (row m G.f.val)]
  rw [avg_mul_comm m (col m G.d.val) (row m G.f.val)]
  rw [avg_mul_comm m (col m G.c.val) (col m G.f.val)]
  rw [avg_mul_comm m (col m G.e.val) (col m G.f.val)]
  exact K
theorem E_lower (m : Nat) (G : Box) (h0 : cap0 m G) (h1 : cap1 m G) (h2 : cap2 m G) (h3 : cap3 m G) : W m G - R m G ≤ E0 m G := by
  unfold W R E0
  have qa := splita m G h0 h1
  have qb := splitb m G h0 h2
  have qc := splitc m G h0 h3
  have qd := splitd m G h1 h2
  have qe := splite m G h1 h3
  have qf := splitf m G h2 h3
  grind
theorem moment_lower (m : Nat) (hm : 0 < m) (G : Box) :
    (A2 m G.a.val + A2 m G.b.val + A2 m G.c.val)*(A2 m G.a.val + A2 m G.b.val + A2 m G.c.val) + (A2 m G.a.val + A2 m G.d.val + A2 m G.e.val)*(A2 m G.a.val + A2 m G.d.val + A2 m G.e.val) + (A2 m G.b.val + A2 m G.d.val + A2 m G.f.val)*(A2 m G.b.val + A2 m G.d.val + A2 m G.f.val) + (A2 m G.c.val + A2 m G.e.val + A2 m G.f.val)*(A2 m G.c.val + A2 m G.e.val + A2 m G.f.val) ≤
    2*W m G + T m G/2 + 2*((A2 m G.a.val)*(A2 m G.a.val) + (A2 m G.b.val)*(A2 m G.b.val) + (A2 m G.c.val)*(A2 m G.c.val) + (A2 m G.d.val)*(A2 m G.d.val) + (A2 m G.e.val)*(A2 m G.e.val) + (A2 m G.f.val)*(A2 m G.f.val)) - E0 m G := by
  have U0 := vertexMoment hm (row m G.a.val) (row m G.b.val) (row m G.c.val)
  simp only [row_mean,col_mean] at U0
  have U1 := vertexMoment hm (col m G.a.val) (row m G.d.val) (row m G.e.val)
  simp only [row_mean,col_mean] at U1
  have U2 := vertexMoment hm (col m G.b.val) (col m G.d.val) (row m G.f.val)
  simp only [row_mean,col_mean] at U2
  have U3 := vertexMoment hm (col m G.c.val) (col m G.e.val) (col m G.f.val)
  simp only [row_mean,col_mean] at U3
  unfold W T E0 E w012 w013 w023 w102 w103 w123 w201 w203 w213 w301 w302 w312
  grind
theorem four_probability (m : Nat) (hm : 0 < m) (G : Box) (h0 : cap0 m G) (h1 : cap1 m G) (h2 : cap2 m G) (h3 : cap3 m G) : (1 : Rat)/8 ≤ probability m G := by
  apply FourParts.assemble (A2 m G.a.val) (A2 m G.b.val) (A2 m G.c.val) (A2 m G.d.val) (A2 m G.e.val) (A2 m G.f.val) (W m G) (E0 m G) (probability m G)
  · have K : 0 ≤ A2 m G.a.val ∧ 0 ≤ A2 m G.b.val ∧ 0 ≤ A2 m G.c.val ∧ 0 ≤ A2 m G.d.val ∧ 0 ≤ A2 m G.e.val ∧ 0 ≤ A2 m G.f.val := ⟨mean_nonneg m G.a, mean_nonneg m G.b, mean_nonneg m G.c, mean_nonneg m G.d, mean_nonneg m G.e, mean_nonneg m G.f⟩
    grind
  · exact meanCap0 m hm G h0
  · exact meanCap1 m hm G h1
  · exact meanCap2 m hm G h2
  · exact meanCap3 m hm G h3
  · exact moment_lower m hm G
  · have H := graph_point m hm G
    have J := sum_R m hm G h0 h1 h2 h3
    have K := E_lower m G h0 h1 h2 h3
    unfold T D at H
    grind
#print axioms FourAssembly.four_probability
end FourAssembly
