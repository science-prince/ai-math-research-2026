import Init

namespace DidoSaturation

def bit (d : Int) : Int := if d < 0 then -((-d) % 2) else d % 2
def half (d : Int) : Int := (d - bit d) / 2

theorem bit_small (d : Int) : -1 ≤ bit d ∧ bit d ≤ 1 := by
  unfold bit
  split <;> omega

theorem split_parity (d : Int) : bit d + 2 * half d = d := by
  unfold half bit
  split <;> omega

theorem half_bound (d R : Int) (hlo : -(2 * R + 1) ≤ d) (hhi : d ≤ 2 * R + 1) :
    -R ≤ half d ∧ half d ≤ R := by
  unfold half bit
  split <;> omega

def a (t : Int) : Int := t / 5 + (t % 5 - 3 * (t % 5 % 2)) / 2
def b (t : Int) : Int := t / 5 + t % 5 % 2

theorem split_five (t : Int) : 2 * a t + 3 * b t = t := by
  unfold a b
  omega

theorem coefficients (t R : Int) (hl : -R ≤ t) (hu : t ≤ R) :
    -(R / 5 + 2) ≤ a t ∧ a t ≤ R / 5 + 2 ∧
    -(R / 5 + 2) ≤ b t ∧ b t ≤ R / 5 + 2 := by
  unfold a b
  omega

theorem quarter_capacity (R : Int) (h : 40 ≤ R) : 4 * (R / 5 + 2) ≤ R := by
  omega

/-- The reflected pairs exactly complete a signed integer displacement. -/
theorem completion_horizontal (d : Int) :
    bit d + 2 * a (half d) + 2 * a (half d) + 3 * b (half d) + 3 * b (half d) = d ∧
    a (half d) + -(a (half d)) + b (half d) + -(b (half d)) = 0 := by
  have h := split_parity d
  have j := split_five (half d)
  omega

/-- All four coefficients in either coordinate correction fit a quarter-budget. -/
theorem completion_cap (R d : Int) (hR : 40 ≤ R) (hl : -(2 * R + 1) ≤ d)
    (hu : d ≤ 2 * R + 1) :
    -R ≤ 4 * a (half d) ∧ 4 * a (half d) ≤ R ∧
    -R ≤ 4 * b (half d) ∧ 4 * b (half d) ≤ R := by
  obtain ⟨h1,h2⟩ := half_bound d R hl hu
  have h3 := coefficients (half d) R h1 h2
  have h4 := quarter_capacity R hR
  omega

def rdirs : List (Int × Int) :=
  [(1,0),(0,1),(2,1),(2,-1),(3,1),(3,-1),(1,2),(-1,2),(1,3),(-1,3)]

def det (p q : Int × Int) : Int := p.1*q.2-p.2*q.1
def sqNorm (p : Int × Int) : Int := p.1*p.1+p.2*p.2

theorem reserved_norm : ∀ i : Fin 10, sqNorm (rdirs[i.val]'(by decide +revert)) ≤ 10 := by
  decide

theorem reserved_distinct : ∀ i j : Fin 10, i = j ∨
    det (rdirs[i.val]'(by decide +revert)) (rdirs[j.val]'(by decide +revert)) ≠ 0 := by
  decide

theorem two_residual (x y R : Int) (hx1 : -R ≤ x) (hx2 : x ≤ R)
    (hy1 : -R ≤ y) (hy2 : y ≤ R) :
    -(2 * R) ≤ x+y ∧ x+y ≤ 2*R := by
  omega

theorem three_residual (x y z R : Int) (hx1 : -(2*R) ≤ x) (hx2 : x ≤ 2*R)
    (hy1 : -(2*R) ≤ y) (hy2 : y ≤ 2*R)
    (hz1 : -(2*R) ≤ z) (hz2 : z ≤ 2*R) :
    -(6 * R) ≤ x+y+z ∧ x+y+z ≤ 6*R := by
  omega

theorem exact_half_prefix (p q R : Int) (h1 : -(6*R) ≤ p-q) (h2 : p-q ≤ 6*R) :
    -(6*R) ≤ 2*p-(p+q) ∧ 2*p-(p+q) ≤ 6*R := by
  omega

def tally (l : List Nat) : Nat := l.foldr (· + ·) 0

theorem missing_penalty (l : List Nat) (R : Nat) (h : ∀ a ∈ l, R ≤ 2*a) :
    l.length * R ≤ 2 * tally l := by
  induction l with
  | nil => simp [tally]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [tally, List.length_cons, Nat.add_mul, Nat.one_mul, List.foldr_cons] at *
    omega

theorem doubled_maximal_weight (step m R : Nat) (hm : 1 ≤ m)
    (hmax : R < (m + 1) * step) : R < 2 * (m * step) := by
  have hs : step ≤ m * step := by simpa using Nat.mul_le_mul_right step hm
  rw [Nat.add_mul, Nat.one_mul] at hmax
  omega

end DidoSaturation

#print axioms DidoSaturation.bit_small
#print axioms DidoSaturation.split_parity
#print axioms DidoSaturation.half_bound
#print axioms DidoSaturation.split_five
#print axioms DidoSaturation.coefficients
#print axioms DidoSaturation.quarter_capacity
#print axioms DidoSaturation.completion_horizontal
#print axioms DidoSaturation.completion_cap
#print axioms DidoSaturation.reserved_norm
#print axioms DidoSaturation.reserved_distinct
#print axioms DidoSaturation.two_residual
#print axioms DidoSaturation.three_residual
#print axioms DidoSaturation.exact_half_prefix
#print axioms DidoSaturation.missing_penalty
#print axioms DidoSaturation.doubled_maximal_weight
