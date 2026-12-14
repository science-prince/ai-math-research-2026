import Init
/- The signed-coordinate midpoint transform, on integer numerators.
Take s to be the square of the common denominator. The degree-two
inequalities below are already cleared of fractions. -/
namespace HalfTurn
abbrev Pt := Int × Int
abbrev I := Fin 14 × Bool
def mate (i : I) : I := (i.1, !i.2)
def add (a b : Pt) : Pt := (a.1+b.1, a.2+b.2)
def sub (a b : Pt) : Pt := (a.1-b.1, a.2-b.2)
def normSq (p : Pt) : Int := p.1^2+p.2^2
def distSq (p q : Pt) : Int := normSq (sub p q)
def M (p : I → Pt) (i : I) := add (p i) (p (mate i))
def V (p : I → Pt) (i : I) := sub (p i) (p (mate i))

theorem twice (i : I) : mate (mate i) = i := by simp [mate]

theorem subBound (a b : Pt) :
    normSq (sub a b) ≤ 2*(normSq a+normSq b) := by
  have h : normSq (sub a b) + normSq (add a b) = 2*(normSq a+normSq b) := by
    unfold normSq sub add
    dsimp only
    grind
  have h' : 0 ≤ normSq (add a b) := Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
  omega

theorem parallelogram (a b c d : Pt) :
    distSq (add a b) (add c d) + distSq (sub a b) (sub c d) =
    2 * (distSq a c + distSq b d) := by
  unfold distSq normSq add sub
  dsimp only
  grind

/-- Suppose the 28 centers have radius at most 5 and separation at least 2,
    in any pairing, and their pair midpoints have diameter ≤ 61/400.
    Then the signed differences are antipodal, have squared norm ≤100s
    and after rescaling by 25073/(50000√s) have pairwise distance >2. -/
theorem lift (p : I → Pt) (s : Int) (hs : 0 < s)
    (hb : ∀ i, normSq (p i) ≤ 25*s)
    (h : ∀ i j, i ≠ j → 4*s ≤ distSq (p i) (p j))
    (hm : ∀ i j, 400^2 * distSq (M p i) (M p j) ≤ 4*61^2*s) :
    (∀ i, V p (mate i) = (-(V p i).1, -(V p i).2)) ∧
    (∀ i, normSq (V p i) ≤ 100*s) ∧
    (∀ i j, i ≠ j → 4*50000^2*s < 25073^2 * distSq (V p i) (V p j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [V,twice,sub]; constructor <;> omega
  · intro i
    have := subBound (p i) (p (mate i))
    have a := hb i
    have b := hb (mate i)
    unfold V
    omega
  · intro i j hij
    have u := h i j hij
    have v := h (mate i) (mate j) (by
      intro e
      exact hij (by simpa [twice] using congrArg mate e))
    have w := hm i j
    have e : distSq (M p i) (M p j) + distSq (V p i) (V p j) =
        2*(distSq (p i) (p j) + distSq (p (mate i)) (p (mate j))) :=
      parallelogram _ _ _ _
    omega

#print axioms lift
end HalfTurn
