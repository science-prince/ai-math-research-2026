import Init.Data.Int.Order

set_option autoImplicit false

namespace A023393BinaryCycle
abbrev Mat := Bool → Bool → Int
abbrev State := Int × Int

def coord (p : State) : Bool → Int
  | false => p.1
  | true => p.2

/-- One min-plus transition followed by a suffix with costs p. -/
def step (M : Mat) (p : State) : State :=
  (min (M false false + p.1) (M false true + p.2),
   min (M true false + p.1) (M true true + p.2))

theorem step_le (M : Mat) (p : State) (x y : Bool) :
    coord (step M p) x ≤ M x y + coord p y := by
  cases x <;> cases y
  · exact Int.min_le_left _ _
  · exact Int.min_le_right _ _
  · exact Int.min_le_left _ _
  · exact Int.min_le_right _ _

def pathDP (mats : List Mat) (last : Bool → Int) : State :=
  mats.foldr step (last false,last true)

def pathCost (last : Bool → Int) : List (Mat × Bool) → Bool → Int
  | [], x => last x
  | (M,y)::rest, x => M x y + pathCost last rest y

theorem pathDP_le (last : Bool → Int) (es : List (Mat × Bool)) (x : Bool) :
    coord (pathDP (es.map Prod.fst) last) x ≤ pathCost last es x := by
  induction es generalizing x with
  | nil => cases x <;> exact Int.le_refl _
  | cons e es ih =>
    rcases e with ⟨M,y⟩
    change coord (step M (pathDP (es.map Prod.fst) last)) x ≤ M x y + pathCost last es y
    have H := step_le M (pathDP (es.map Prod.fst) last) x y
    exact Int.le_trans H (Int.add_le_add_left (ih y) (M x y))

def cycleDP (mats : List Mat) (last : Mat) : Int :=
  min (coord (pathDP mats (fun x => last x false)) false)
      (coord (pathDP mats (fun x => last x true)) true)

/-- A specific cyclic binary assignment cannot be cheaper than the two-state DP. -/
theorem cycleDP_le (last : Mat) (es : List (Mat × Bool)) (x : Bool) :
    cycleDP (es.map Prod.fst) last ≤ pathCost (fun y => last y x) es x := by
  cases x
  · exact Int.le_trans (Int.min_le_left _ _) (pathDP_le (fun y => last y false) es false)
  · exact Int.le_trans (Int.min_le_right _ _) (pathDP_le (fun y => last y true) es true)

#print axioms A023393BinaryCycle.step_le
#print axioms A023393BinaryCycle.pathDP_le
#print axioms A023393BinaryCycle.cycleDP_le
end A023393BinaryCycle
