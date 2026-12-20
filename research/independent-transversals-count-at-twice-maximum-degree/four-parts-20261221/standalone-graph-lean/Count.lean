import Assembly
open FiniteAvg PairMoment FourAverage Dense4 FourAssembly

namespace FourFiniteCount

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => natSum f n + f n

def flag (b : Bool) : Nat := if b then 1 else 0

def B (g : Box) (x y z w : Nat) : Bool :=
   !(g.a x y || g.b x z || g.c x w || g.d y z || g.e y w || g.f z w)

def independentCount (m : Nat) (g : Box) : Nat :=
  natSum (fun x => natSum (fun y => natSum (fun z =>
     natSum (fun w => flag (B g x y z w)) m) m) m) m

theorem bit_cast (b : Bool) : bit b = (flag b : Rat) := by cases b <;> rfl

theorem sum_cast (m : Nat) (f : Nat → Nat) :
    sumN (fun x => (f x : Rat)) m = (natSum f m : Rat) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumN, natSum, ih, Rat.natCast_add]

theorem probability_count (m : Nat) (G : Box) :
    probability m G = ((m : Rat)⁻¹)^4 * (independentCount m G : Rat) := by
  change A4 m (fun x y z w => bit (B G x y z w)) = _
  simp only [bit_cast, A4, A, sum_scale, sum_cast, independentCount]
  simp only [Rat.pow_succ, Rat.pow_zero]
  grind

def rowDegree (m : Nat) (G : Mat) (x : Nat) :=
    natSum (fun y => flag (G x y)) m
def colDegree (m : Nat) (G : Mat) (y : Nat) :=
    natSum (fun x => flag (G x y)) m

theorem row_count (m : Nat) (G : Mat) (x : Nat) :
    row m G.val x = (m : Rat)⁻¹*(rowDegree m G x : Rat) := by
  change (m : Rat)⁻¹ * sumN (fun y => bit (G x y)) m = _
  simp only [bit_cast, sum_cast, rowDegree]
theorem col_count (m : Nat) (G : Mat) (x : Nat) :
    col m G.val x = (m : Rat)⁻¹*(colDegree m G x : Rat) := by
  simp only [col, A, Mat.val, bit_cast, sum_cast, colDegree]

theorem rat_inv_pos (d : Nat) (hd : 0 < d) :
    0 < ((2*d : Nat) : Rat)⁻¹ :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))

theorem transpose_card (d n : Nat) (hd : 0 < d) (h : n ≤ d) :
    ((2*d : Nat) : Rat)⁻¹ * (n : Rat) ≤ 1/2 := by
  have hc : (n : Rat) ≤ (d : Rat) := by exact_mod_cast h
  have hp := rat_inv_pos d hd
  have H := Rat.mul_le_mul_of_nonneg_left hc (show 0 ≤ ((2*d : Nat) : Rat)⁻¹ by grind)
  have h2 : ((2*d : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2*d ≠ 0)
  have K := Rat.inv_mul_cancel ((2*d : Nat) : Rat) h2
  have hc2 : ((2*d : Nat) : Rat) = 2*(d : Rat) := by simp only [Rat.natCast_mul, Rat.natCast_ofNat]
  rw [hc2] at H K ⊢
  grind

theorem int_four_probability (d : Nat) (hd : 0 < d) (G : Box)
    (h0 : ∀ x < 2*d, rowDegree (2*d) G.a x + rowDegree (2*d) G.b x
      + rowDegree (2*d) G.c x ≤ d)
    (h1 : ∀ x < 2*d, colDegree (2*d) G.a x + rowDegree (2*d) G.d x
      + rowDegree (2*d) G.e x ≤ d)
    (h2 : ∀ x < 2*d, colDegree (2*d) G.b x + colDegree (2*d) G.d x
      + rowDegree (2*d) G.f x ≤ d)
    (h3 : ∀ x < 2*d, colDegree (2*d) G.c x + colDegree (2*d) G.e x
      + colDegree (2*d) G.f x ≤ d) : (1:Rat)/8 ≤ probability (2*d) G := by
  apply four_probability _ (by omega) G
  · intro x hx
    simp only [row_count, ← Rat.mul_add, ← Rat.natCast_add]
    exact transpose_card _ _ hd (h0 x hx)
  · intro x hx
    simp only [row_count, col_count, ← Rat.mul_add, ← Rat.natCast_add]
    exact transpose_card _ _ hd (h1 x hx)
  · intro x hx
    simp only [row_count, col_count, ← Rat.mul_add, ← Rat.natCast_add]
    exact transpose_card _ _ hd (h2 x hx)
  · intro x hx
    simp only [col_count, ← Rat.mul_add, ← Rat.natCast_add]
    exact transpose_card _ _ hd (h3 x hx)

theorem lower_from_prob (d : Nat) (hd : 0 < d) (G : Box)
    (hp : (1:Rat)/8 ≤ probability (2*d) G) :
    2*d^4 ≤ independentCount (2*d) G := by
  let m := ((2*d : Nat) : Rat)
  have hPos : 0 < m := Rat.natCast_pos.mpr (by omega)
  have hNZ : m ≠ 0 := by grind
  have invCancel := Rat.mul_inv_cancel m hNZ
  have hPowNonneg : 0 ≤ m^4 := Rat.pow_nonneg (by grind)
  have hMult := Rat.mul_le_mul_of_nonneg_left hp hPowNonneg
  rw [probability_count] at hMult
  change m^4*((1:Rat)/8) ≤ m^4 * (m⁻¹^4 * (independentCount (2*d) G : Rat)) at hMult
  have Hcancel : m^4 * m⁻¹^4 = 1 := by
    simp only [Rat.pow_succ, Rat.pow_zero]
    grind
  rw [← Rat.mul_assoc, Hcancel, Rat.one_mul] at hMult
  have hLeft : m^4 * ((1:Rat)/8) = ((2*d^4 : Nat) : Rat) := by
    unfold m
    simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat, Rat.pow_succ, Rat.pow_zero]
    grind
  rw [hLeft] at hMult
  exact_mod_cast hMult

theorem four_count (d : Nat) (hd : 0 < d) (G : Box)
    (h0 : ∀ x < 2*d, rowDegree (2*d) G.a x + rowDegree (2*d) G.b x
      + rowDegree (2*d) G.c x ≤ d)
    (h1 : ∀ x < 2*d, colDegree (2*d) G.a x + rowDegree (2*d) G.d x
      + rowDegree (2*d) G.e x ≤ d)
    (h2 : ∀ x < 2*d, colDegree (2*d) G.b x + colDegree (2*d) G.d x
      + rowDegree (2*d) G.f x ≤ d)
    (h3 : ∀ x < 2*d, colDegree (2*d) G.c x + colDegree (2*d) G.e x
      + colDegree (2*d) G.f x ≤ d) : 2*d^4 ≤ independentCount (2*d) G :=
  lower_from_prob d hd G (int_four_probability d hd G h0 h1 h2 h3)

end FourFiniteCount
#print axioms FourFiniteCount.four_count
