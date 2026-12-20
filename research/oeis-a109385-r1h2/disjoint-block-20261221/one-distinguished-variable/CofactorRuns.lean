
import Std
namespace CofactorRuns

inductive Tag where
  | lo | hi | both
  deriving DecidableEq

def extension : Tag → Tag → Prop
  | a, b => a=b ∨ b=.both

def holds {α : Type} (A B : α → Prop) (t : Tag) (x : α) : Prop :=
  match t with
  | .lo => A x
  | .hi => B x
  | .both => A x ∧ B x

def prime {α : Type} (E : α → α → Prop) (A : α → Prop) (x : α) : Prop :=
  A x ∧ ∀ y, E x y → A y → y=x

def primeExt {α : Type} (E : α → α → Prop)
    (A B : α → Prop) (t : Tag) (x : α) : Prop :=
  holds A B t x ∧ ∀ u y, extension t u → E x y →
    holds A B u y → u=t ∧ y=x

theorem lo_class {α : Type} (E : α → α → Prop)
    (he : ∀ x, E x x) (A B : α → Prop) (x : α) :
    primeExt E A B .lo x ↔ prime E A x ∧ ¬ B x := by
  constructor
  · rintro ⟨h, max⟩
    exact ⟨⟨h,fun y hE hB => (max .lo y (.inl rfl) hE hB).2⟩,
      fun hB => Tag.noConfusion (max .both x (.inr rfl) (he x) ⟨h,hB⟩).1⟩
  · rintro ⟨⟨h,max⟩,notB⟩
    refine ⟨h,?_⟩
    intro u y hu hE hY
    cases hu with
    | inl q =>
      subst u
      exact ⟨rfl,max y hE hY⟩
    | inr q =>
      subst u
      have eq := max y hE hY.1
      subst y
      exact (notB hY.2).elim

theorem hi_class {α : Type} (E : α → α → Prop)
    (he : ∀ x, E x x) (A B : α → Prop) (x : α) :
    primeExt E A B .hi x ↔ prime E B x ∧ ¬ A x := by
  constructor
  · rintro ⟨h, max⟩
    exact ⟨⟨h,fun y hE hB => (max .hi y (.inl rfl) hE hB).2⟩,
      fun hA => Tag.noConfusion (max .both x (.inr rfl) (he x) ⟨hA,h⟩).1⟩
  · rintro ⟨⟨h,max⟩,notA⟩
    refine ⟨h,?_⟩
    intro u y hu hE hY
    cases hu with
    | inl q =>
      subst u
      exact ⟨rfl,max y hE hY⟩
    | inr q =>
      subst u
      have eq := max y hE hY.2
      subst y
      exact (notA hY.1).elim

theorem both_class {α : Type} (E : α → α → Prop)
    (A B : α → Prop) (x : α) :
    primeExt E A B .both x ↔ prime E (fun y => A y ∧ B y) x := by
  constructor
  · rintro ⟨h,max⟩
    exact ⟨h,fun y hE hA => (max .both y (.inl rfl) hE hA).2⟩
  · rintro ⟨h,max⟩
    refine ⟨h,?_⟩
    intro u y hu hE hY
    have qu : u=.both := hu.elim Eq.symm id
    subst u
    exact ⟨rfl,max y hE hY⟩

theorem scaled1 (k M x y z : Nat)
    (hx : x ≤ M) (hy : (k+1)*y ≤ k*M) (hz : (k+1)*z ≤ k*M) :
    (k+1)*(x+y+z) ≤ (3*k+1)*M := by
  have h := Nat.mul_le_mul_left (k+1) hx
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
  omega

theorem scaled2 (k M x y z : Nat)
    (hx : x ≤ M) (hy : y ≤ M) (hz : (k+1)*z ≤ k*M) :
    (k+1)*(x+y+z) ≤ (3*k+2)*M := by
  have h1 := Nat.mul_le_mul_left (k+1) hx
  have h2 := Nat.mul_le_mul_left (k+1) hy
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
  omega

end CofactorRuns
#print axioms CofactorRuns.lo_class
#print axioms CofactorRuns.hi_class
#print axioms CofactorRuns.both_class
#print axioms CofactorRuns.scaled1
#print axioms CofactorRuns.scaled2
