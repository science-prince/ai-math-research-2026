import Lean
universe u v
def S (α : Type u) := α → Prop
instance : Membership α (S α) := ⟨fun A x => A x⟩
def image (r : α → β) (A : S α) : S β := fun y => ∃ x ∈ A, r x = y
infixr:80 " '' " => image
def As (A : S α) := {x // x ∈ A}
inductive Swap {α : Type u} : α × α → α × α → Prop
  | refl (p) : Swap p p
  | swap (x y) : Swap (x,y) (y,x)
def P (α : Type u) := Quot (@Swap α)
def pair (x y : α) : P α := Quot.mk _ (x,y)
def P.map (r : α → β) : P α → P β :=
  Quot.lift (fun p => pair (r p.1) (r p.2)) (fun _ _ h => by
    cases h with
    | refl _ => rfl
    | swap x y => exact Quot.sound (Swap.swap (r x) (r y)))
@[simp] theorem P.map_mk (r : α → β) (x y : α) :
    (pair x y).map r = pair (r x) (r y) := rfl
def H {α : Type u} (c : P α → Fin (k+1)) (A : S α) (i : Fin (k+1)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (pair x y) = i
def up (r : α → β) (h : j ≤ k) (c : P β → Fin (j+1)) (p : P α) : Fin (k+1) :=
  ⟨c (p.map r), by have := (c (p.map r)).isLt; omega⟩
def S.Pairwise (A : S α) (p : α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → p x y
protected theorem S.Pairwise.image {A : S α} {r : α → β} {p : β → β → Prop}
    (h : A.Pairwise (fun x y => p (r x) (r y))) : (r '' A).Pairwise p := by
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ n
  exact h a b fun q => n (congrArg r q)

def LargersimpM (col : P α → Fin (k+1)) (baseA : S α → Prop) (threeA : S α → Prop) : Prop :=
  (∃ A : S α, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col (pair x y) = 0) ∧ baseA A) ∨
  (∃ (i : Fin k) (A : S α), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col (pair x y) = i.succ) ∧ threeA A)
theorem shapesimpM {α : Type u} {β : Type v} (r : α → β)
    (baseA threeA : S α → Prop) (baseB threeB : S β → Prop)
    (baseTransport : ∀ A, baseA A → baseB (r '' A))
    (threeTransport : ∀ A, threeA A → threeB (r '' A))
    (threePair : ∀ A, threeA A → ∃ x y : As A, x ≠ y)
    (l : j ≤ k) (h : ∀ col, LargersimpM (k:=k) col baseA threeA) (c : P β → Fin (j+1)) :
    LargersimpM c baseB threeB := by
  obtain ⟨A,m,t⟩ | ⟨i,A,m,t⟩ := h fun p => ⟨c (p.map r), by omega⟩
  refine .inl ⟨r '' A,?_,?_⟩
  rotate_left 2
  refine .inr ⟨⟨i,?_⟩,r '' A,?_,?_⟩
  rotate_left 3
  any_goals
    apply S.Pairwise.image
    intro
    simp at m
    grind
  · exact baseTransport _ t
  · have ⟨⟨x,a⟩,⟨y,b⟩,n⟩ := threePair _ t
    grind [m x a y b (by grind)]
  · exact threeTransport _ t
#print axioms shapesimpM

