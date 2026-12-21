import Std

/-!
Abstract kernel-checked gluing obstruction for the rigidity stage, with the
finite/design-specific hypotheses explicit. This does not formalize S(4,7,43),
the 42-point input, the group counts, or the original S(6,9,45) problem.

X is the common ground; the two extension points are the two Booleans. A point
derivative on Option X has none as its other distinguished point. The forward
relabeling and the lift of its inverse on common ground are given as hypotheses.
A shared test set W with uniqueness is also a hypothesis, not hidden arithmetic.
-/

set_option autoImplicit false
namespace Deeper.Rigidity

universe u
abbrev PSet (X : Type u) := X → Prop
abbrev Family (X : Type u) := PSet X → Prop

def im {X : Type u} (f : X → X) (A : PSet X) : PSet X :=
  fun y => ∃ x, A x ∧ f x = y

def included {X : Type u} (A B : PSet X) : Prop :=
  ∀ x, A x → B x

def extend {X : Type u} (side : Bool) (A : PSet (Option X)) : PSet (X ⊕ Bool)
  | Sum.inl x => A (some x)
  | Sum.inr b => if b = side then True else A none

def base {X : Type u} (W : PSet X) : PSet (X ⊕ Bool)
  | Sum.inl x => W x
  | Sum.inr _ => False

def der {X : Type u} (E : Family (X ⊕ Bool)) (side : Bool) :
    Family (Option X) :=
  fun A => E (extend side A)

def uniqueOn {X : Type u} (E : Family X) (W : PSet X) : Prop :=
  ∀ B C, E B → E C → included W B → included W C → B = C

theorem map_cancel {X : Type u} (f g : X → X)
    (h : ∀ x, f (g x) = x) (y : Option X) :
    Option.map f (Option.map g y) = y := by
  cases y with
  | none => rfl
  | some x =>
    change some (f (g x)) = some x
    rw [h x]

theorem image_cancel {X : Type u} (f g : X → X)
    (h : ∀ x, f (g x) = x) (A : PSet (Option X)) :
    im (Option.map f) (im (Option.map g) A) = A := by
  funext y
  apply propext
  constructor
  · rintro ⟨v, ⟨w, hw, hwv⟩, hvy⟩
    have eq : w = y := calc
      w = Option.map f (Option.map g w) := (map_cancel f g h w).symm
      _ = Option.map f v := congrArg (Option.map f) hwv
      _ = y := hvy
    exact eq ▸ hw
  · intro hy
    exact ⟨Option.map g y, ⟨y, hy, rfl⟩, map_cancel f g h y⟩

theorem base_in_extend {X : Type u} (b : Bool) (W : PSet X)
    (A : PSet (Option X)) (h : ∀ x, W x → A (some x)) :
    included (base W) (extend b A) := by
  intro x hx
  cases x with
  | inl x => exact h x hx
  | inr b => exact False.elim hx

/-- Cancel a relabeling of common points using a lift of its inverse.
    The same block lies wholly in the common ground, so extending it
    by either distinguished point violates uniqueness on W. -/
theorem no_two_rigid_derivatives {X : Type u}
    (E : Family (X ⊕ Bool)) (A : PSet (Option X)) (W : PSet X)
    (f g : X → X) (cancel : ∀ x, f (g x) = x)
    (forward : ∀ B, der E false B → der E true (im (Option.map f) B))
    (liftInverse : ∀ B, der E false B → der E false (im (Option.map g) B))
    (inFirst : der E false A) (noOtherPoint : ¬ A none)
    (testInA : ∀ x, W x → A (some x))
    (testUnique : uniqueOn E (base W)) : False := by
  have inSecond := forward _ (liftInverse _ inFirst)
  rw [image_cancel f g cancel A] at inSecond
  have equal := testUnique (extend false A) (extend true A) inFirst inSecond
    (base_in_extend false W A testInA) (base_in_extend true W A testInA)
  have atFirst : extend false A (Sum.inr false) := by
    simp [extend]
  have atSecond : extend true A (Sum.inr false) :=
    (congrFun equal (Sum.inr false)) ▸ atFirst
  apply noOtherPoint
  simpa [extend] using atSecond

#print axioms image_cancel
#print axioms no_two_rigid_derivatives

end Deeper.Rigidity

