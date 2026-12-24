import Lean

namespace RadiusSeven
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The scalar radial-projection calculation; s is the other norm squared,
    and u its scalar product with the outward unit vector. -/
theorem radialProjection {B r s u : Rat} (hr : 0 < r) (hrB : r ≤ B)
    (hs : s ≤ B * B) (hc : B * B - 1 ≤ B * r)
    (sep : 1 ≤ r * r + s - 2 * r * u) :
    r * r + s - 2 * r * u ≤ B * B + s - 2 * B * u := by
  have hh : 0 ≤ r * (B + r - 2*u) := by grind
  have ht : 0 ≤ B + r - 2*u := by
    by_cases h : 0 ≤ B + r - 2*u
    · exact h
    · have hlt : B + r - 2*u < 0 := by grind
      have hm := Rat.mul_lt_mul_of_pos_left hlt hr
      grind
  have hm : 0 ≤ (B - r) * (B + r - 2*u) :=
    Rat.mul_nonneg (by grind) ht
  grind

/-- Squared distance at the clipping boundary with cos(delta) = 17/18. -/
theorem cutRadiusIdentity :
    (3 : Rat)^2 + ((8 : Rat)/3)^2 - 2*3*(8/3)*(17/18) = 1 := by
  decide +kernel

structure Charge where
  gap : Rat
  deficit : Rat
  fee : Rat

def gaps (l : List Charge) : Rat := (l.map Charge.gap).sum
def deficits (l : List Charge) : Rat := (l.map Charge.deficit).sum
def fees (l : List Charge) : Rat := (l.map Charge.fee).sum

theorem sumEnvelope (l : List Charge) (a b t : Rat)
    (h : ∀ x ∈ l, x.fee ≤ a + b*x.gap + t*x.deficit) :
    fees l ≤ (l.length : Rat)*a + b*gaps l + t*deficits l := by
  induction l with
  | nil =>
    simp [fees, gaps, deficits, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  | cons x xs ih =>
    have hc := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    simp only [fees, gaps, deficits, List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat] at *
    grind

theorem impossible15 (l : List Charge) (turn : Rat) (n : Rat)
    (hl : l.length = 15)
    (hturn : turn ≤ 6283186/1000000)
    (hs : gaps l ≤ 1259744/1000000)
    (hd : deficits l ≤ 58011/1000000)
    (henv : ∀ x ∈ l, x.fee ≤ 5/1000 + (125/100)*x.gap + (103/10)*x.deficit)
    (hn : n ≤ 1 + 15 + (35/10)*turn + fees l) : n < 42 := by
  have h := sumEnvelope l (5/1000) (125/100) (103/10) henv
  rw [hl] at h
  grind

theorem impossible16 (l : List Charge) (turn : Rat) (n : Rat)
    (hl : l.length = 16)
    (hturn : turn ≤ 6283186/1000000)
    (hs : gaps l ≤ 924848/1000000)
    (hd : deficits l ≤ 180040/1000000)
    (henv : ∀ x ∈ l, x.fee ≤ 15/1000 + (126/100)*x.gap + (875/100)*x.deficit)
    (hn : n ≤ 1 + 16 + (345/100)*turn + fees l) : n < 42 := by
  have h := sumEnvelope l (15/1000) (126/100) (875/100) henv
  rw [hl] at h
  grind

theorem impossible1718 (m : Nat) (turn f n : Rat)
    (hturn : turn ≤ 6283186/1000000)
    (hm : (m = 17 ∧ f ≤ 2274/1000) ∨ (m = 18 ∧ f ≤ 1070/1000))
    (hn : n ≤ 1 + (m : Rat) + (if m = 17 then 3435/1000 else 343/100)*turn + f) :
    n < 42 := by
  rcases hm with ⟨rfl,hf⟩ | ⟨rfl,hf⟩
  · grind
  · simp only [if_neg (by decide : ¬ 18 = 17)] at hn
    grind

abbrev IPoint := Int × Int
def dsq (p q : IPoint) : Int := (p.1-q.1)^2 + (p.2-q.2)^2
def witness38 : List IPoint := [(-7917, 3264),
     (-6392, 5699),
     (-8551, 463),
     (-4148, 7492),
     (-8223, -2391),
     (-5313, 2050),
     (-3788, 4485),
     (-1436, 8442),
     (-5850, -772),
     (-6969, -4976),
     (-1135, 5585),
     (-2448, 1843),
     (1436, 8442),
     (-4597, -3357),
     (-2985, -979),
     (170, 3026),
     (1738, 5585),
     (-4931, -7001),
     (0, 0),
     (4148, 7492),
     (-2550, -5373),
     (-939, -2995),
     (3043, 3026),
     (-2339, -8238),
     (3061, 153),
     (1885, -2468),
     (6392, 5699),
     (344, -5656),
     (5911, 2867),
     (517, -8548),
     (3193, -5026),
     (5930, -6),
     (4967, -2748),
     (3315, -7896),
     (8433, 1491),
     (5740, -6355),
     (8451, -1382),
     (7519, -4099)]

theorem witnessCount : witness38.length = 38 := by decide +kernel

theorem witnessNorm :
    ∀ p ∈ witness38, 49 * dsq p (0,0) ≤ 3593589930 := by
  have h : witness38.all (fun p => decide (49 * dsq p (0,0) ≤ 3593589930)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem witnessSep :
    witness38.Pairwise (fun p q => 404129705 ≤ 49 * dsq p q) := by
  decide +kernel
  
theorem witnessMargin : (3593589930 : Int) ≤ 36 * 10^8 ∧ 4 * 10^8 ≤ (404129705 : Int) := by
  decide +kernel

#print axioms radialProjection
#print axioms cutRadiusIdentity
#print axioms sumEnvelope
#print axioms impossible15
#print axioms impossible16
#print axioms impossible1718
#print axioms witnessCount
#print axioms witnessNorm
#print axioms witnessSep
#print axioms witnessMargin
end RadiusSeven
