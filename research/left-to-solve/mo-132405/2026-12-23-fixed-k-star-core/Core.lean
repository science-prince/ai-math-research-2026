import Lean

/-! Local arithmetic for MO 132405, not a formalization of its spectral theorem. -/
namespace TreeSpectrum

-- Global combinatorial accounting. hN, hE, hR and hA are edge counts
-- for an induced hub forest and the exterior forest with one tag per attachment.
theorem exterior_budget (n s v c r a e l : Nat)
    (hN : n = s + v) (hE : n = 1 + e + r + a)
    (hR : v = r + c) (hA : a = c + l) : s = 1 + e + l := by omega

theorem nonleaf_budget (k c r ell e : Nat)
    (hC : c ≤ k + r + ell) (hK : k = 1 + e + ell) :
    c + 1 ≤ r + 2 * k := by omega

theorem squared_bound_budget (k r : Nat) (hk : 2 ≤ k)
    (hnear : (r - 1) * (r - 1) ≤ k * k * (2 * (r + 2 * k - 2))) :
    r < 8 * k * k := by
  apply Nat.lt_of_not_ge
  intro h
  have h₂ : 2 * k ≤ k * k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right k hk
  have h₃ : 8 * (k * k) ≤ r := by grind
  have h₄ : 2 * k ≤ r := by omega
  have h₅ : 2 * (r + 2 * k - 2) ≤ 4 * r := by omega
  have h₆ := Nat.mul_le_mul_left (k * k) h₅
  have h₇ := Nat.mul_le_mul_right r h₃
  have h₈ : 2 * ((r - 1) * (r - 1)) ≤ r * r := by grind
  have hr : 5 ≤ r := by omega
  have h₉ : 2 * (r - 1) = r + (r - 2) := by omega
  have h₁₀ : 3 ≤ r - 2 := by omega
  have h₁₁ : 2 * r ≤ (r - 2) * (r - 1) := by
    have hm := Nat.mul_le_mul_right (r - 1) h₁₀
    omega
  have h₁₂ : r * r = r * (r - 1) + r := by
    have hh : r = (r - 1) + 1 := by omega
    calc
      r * r = r * ((r - 1) + 1) := congrArg (r * ·) hh
      _ = r * (r - 1) + r := by simp [Nat.mul_add]
  have h₁₃ : 2 * ((r - 1) * (r - 1)) =
      r * (r - 1) + (r - 2) * (r - 1) := by
    rw [← Nat.mul_assoc, h₉, Nat.add_mul]
  omega

-- Adding the exterior residual and unit fillers cannot compensate a strict
-- loss in a positively used component of the finite residual forest.
theorem add_gap {budget used budget' used' : Nat}
    (h : used < budget) (h' : used' ≤ budget') :
    used + used' < budget + budget' := by omega

theorem trace_deficit (n k large unit small : Nat)
    (htrace : large + unit + small + 2 = 2 * n)
    (hunit : unit + 2 * k = n) :
    large + small + 2 = n + 2 * k := by omega

-- A 2x2 leaf bundle is represented by its full degree and m=squared coupling.
theorem bundle_char (b m x : Rat) :
    (b - x) * (1 - x) - m = x*x - (b+1)*x + (b-m) := by grind

-- Entrywise content of the Schur pencil, checked after clearing denominators.
theorem pencil_diagonal (l m x : Rat) :
    (1-x)*(l+m-x)-m = (1-x)*l - x*(m+1) + x*x := by grind

theorem scaled_pencil (l a x : Rat) :
    (1-x)*l-x*a+x*x = (1-x)*l - x*(1-x)*a - x*x*(a-1) := by grind

-- Weyl identifies an ordered spectral shift u between 0 and max 1/D_i.
-- The scalar error has the correct sign and is bounded by a cubic term
-- plus u times a quadratic term, without using an asymptotic assumption.
theorem cubic_remainder_identity (nu lam u : Rat)
    (h : nu * (1-lam) = lam-u*lam*lam) :
    lam-nu+nu*nu = nu*(nu-lam)+u*lam*lam := by grind

theorem cubic_remainder_bounds (nu lam u : Rat)
    (h : nu * (1-lam) = lam-u*lam*lam)
    (hl : 0 ≤ lam) (hle : lam ≤ nu) (hu : 0 ≤ u) :
    0 ≤ lam-nu+nu*nu ∧ lam-nu+nu*nu ≤ nu*nu*nu + u*nu*nu := by
  have hn : 0 ≤ nu := Rat.le_trans hl hle
  have hg : 0 ≤ nu - lam := (Rat.le_iff_sub_nonneg lam nu).mp hle
  have hul : 0 ≤ u*lam := Rat.mul_nonneg hu hl
  have hull : 0 ≤ u*lam*lam := Rat.mul_nonneg hul hl
  have hgap : nu-lam ≤ nu*lam := by grind
  have hgap' : nu*lam ≤ nu*nu := Rat.mul_le_mul_of_nonneg_left hle hn
  have hweighted := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hgap hgap') hn
  have hul' := Rat.mul_le_mul_of_nonneg_left hle hu
  have hu2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hul' hl)
    (Rat.mul_le_mul_of_nonneg_left hle (Rat.mul_nonneg hu hn))
  rw [cubic_remainder_identity nu lam u h]
  constructor
  · exact Rat.add_nonneg (Rat.mul_nonneg hn hg) hull
  · have hsum := calc
      nu * (nu-lam) + u*lam*lam ≤ nu*(nu*nu) + u*lam*lam :=
        Rat.add_le_add_right.mpr hweighted
      _ ≤ nu*(nu*nu) + u*nu*nu := Rat.add_le_add_left.mpr hu2
    simpa only [Rat.mul_assoc] using hsum

-- One summand of A - S^2. Summing 2*S*t - S^2*a over ∑t=S and ∑a=1
-- yields the claimed exact allocation gap. This statement is denominator-free.
theorem allocation_gap_entry (s t a : Rat) :
    t*t - (2*s*t-s*s*a)*a = (t-s*a)*(t-s*a) := by grind

-- Strict improvement under concentration of two non-leaf core degrees.
theorem degree_concentration (a b : Rat) (ha : 1 < a) (hb : 1 < b) :
    a+b-1 < a*b := by
  have hh := Rat.mul_pos (show 0 < a - 1 by grind) (show 0 < b - 1 by grind)
  grind

-- For star degree r=t^2, B*/S^2 = 2r+2t. This is the positive coefficient
-- in S_k=n+2k-2-delta, not the coefficient in delta.
theorem star_coefficient (r t s : Rat) (h : s = r+t) :
    s*s*(2*r+2*t) = 2*s*s*s := by rw [h]; grind

-- The one-unit transfer of two peripheral allocations decreases their
-- squared discrepancy to a common target as soon as integer spread >= 2.
theorem balancing_square (x y z : Rat) :
    (x-z)*(x-z)+(y-z)*(y-z) -
      ((x-1-z)*(x-1-z)+(y+1-z)*(y+1-z)) = 2*(x-y-1) := by grind

-- Algebraic counterpart of (15), after x = h*eta/(1+h*eta).
theorem shifted_pencil_cleared (l a h eta : Rat) :
    (1+h*eta)*l-eta*(1+h*eta)*a+h*h*eta*eta =
      (1+h*eta)*(l-eta*a)+h*h*eta*eta := by grind

theorem star5_continuous_offsets :
    let gCenter : Rat := -2*6*6*6*(2+1)
    let gOuter : Rat := -2*6*6*6*(1+1/2)
    let avg : Rat := gCenter/3+4*gOuter/6
    (gCenter-avg)/(3*2*6*6) = -2 ∧ (gOuter-avg)/(6*2*6*6) = 1/2 := by dsimp; grind

theorem odd_square_integer (z : Int) :
    1 ≤ (2*z-1)*(2*z-1) ∧ ((2*z-1)*(2*z-1) = 1 ↔ z = 0 ∨ z = 1) := by
  by_cases h0 : z = 0
  · subst z; decide
  by_cases h1 : z = 1
  · subst z; decide
  have ho : z ≤ -1 ∨ 2 ≤ z := by omega
  rcases ho with ho | ho
  · have hz : 3 ≤ -(2*z-1) := by omega
    have hh : 9 ≤ -(2*z-1)*(-(2*z-1)) := Int.mul_le_mul hz hz (by omega) (by omega)
    have hh' : 9 ≤ (2*z-1)*(2*z-1) := by grind
    omega
  · have hz : 3 ≤ 2*z-1 := by omega
    have hh : 9 ≤ (2*z-1)*(2*z-1) := Int.mul_le_mul hz hz (by omega) (by omega)
    omega

def star5Cost (c p q r s : Int) : Int :=
  6*((c+2)*(c+2))+3*((2*p-1)*(2*p-1)+(2*q-1)*(2*q-1)+(2*r-1)*(2*r-1)+(2*s-1)*(2*s-1))

theorem star5_rational_lattice (c p q r s : Int) :
    12 ≤ star5Cost c p q r s ∧
    (star5Cost c p q r s = 12 ↔
      c = -2 ∧ (p=0 ∨ p=1) ∧ (q=0 ∨ q=1) ∧ (r=0 ∨ r=1) ∧ (s=0 ∨ s=1)) := by
  have hp := odd_square_integer p
  have hq := odd_square_integer q
  have hr := odd_square_integer r
  have hs := odd_square_integer s
  have hc : 0 ≤ (c+2)*(c+2) := by
    by_cases h : 0 ≤ c+2
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(c+2) := by omega
      have hh := Int.mul_nonneg hn hn
      grind
  have hc0 : ((c+2)*(c+2) = 0) ↔ c = -2 := by
    rw [Int.mul_eq_zero]; omega
  unfold star5Cost
  constructor
  · omega
  constructor
  · intro h
    have a : (c+2)*(c+2) = 0 := by omega
    have b : (2*p-1)*(2*p-1) = 1 := by omega
    have d : (2*q-1)*(2*q-1) = 1 := by omega
    have e : (2*r-1)*(2*r-1) = 1 := by omega
    have f : (2*s-1)*(2*s-1) = 1 := by omega
    exact ⟨hc0.mp a,hp.2.mp b,hq.2.mp d,hr.2.mp e,hs.2.mp f⟩
  · rintro ⟨a,b,d,e,f⟩
    rw [hc0.mpr a,hp.2.mpr b,hq.2.mpr d,hr.2.mpr e,hs.2.mpr f]
    decide

#print axioms exterior_budget
#print axioms nonleaf_budget
#print axioms squared_bound_budget
#print axioms add_gap
#print axioms trace_deficit
#print axioms bundle_char
#print axioms pencil_diagonal
#print axioms scaled_pencil
#print axioms cubic_remainder_identity
#print axioms cubic_remainder_bounds
#print axioms allocation_gap_entry
#print axioms degree_concentration
#print axioms star_coefficient
#print axioms balancing_square
#print axioms shifted_pencil_cleared
#print axioms star5_continuous_offsets
#print axioms odd_square_integer
#print axioms star5_rational_lattice

end TreeSpectrum
