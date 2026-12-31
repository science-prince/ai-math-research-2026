import Lean

/- Tactic-shape validation of the two injective-image transports.
   M represents the already-proved stock cardinality API, not a new axiom.
   This snippet is not a Mathlib import or a submission. -/
namespace WiderA5Transport

def Set (α : Type) := α → Prop
def setOf {α : Type} (p : α → Prop) : Set α := p
syntax "{" ident " | " term "}" : term
macro_rules | `({ $x:ident | $p }) => `(setOf (fun $x => $p))

namespace Set
instance : Membership α (Set α) := ⟨fun s x => s x⟩
@[ext] theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  funext fun a => propext (h a)

def image (f : α → β) (s : Set α) : Set β := setOf fun b => ∃ a, a ∈ s ∧ f a = b
infixr:90 " '' " => image
@[simp] theorem mem_setOf {α : Type} {p : α → Prop} {a : α} : a ∈ setOf p ↔ p a := Iff.rfl
@[simp] theorem mem_image {f : α → β} {s : Set α} {b : β} :
    b ∈ f '' s ↔ ∃ a, a ∈ s ∧ f a = b := Iff.rfl

def InjOn (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃a₁ a₂⦄, a₁ ∈ s → a₂ ∈ s → f a₁ = f a₂ → a₁ = a₂
end Set

theorem _root_.Function.Injective.injOn {f : α → β} (h : f.Injective) {s : Set α} :
    s.InjOn f := fun _ _ _ _ he => h he



class CardinalModel where
  count : {α : Type} → Set α → Nat
  image_count : ∀ {α β : Type} {s : Set α} {f : α → β}, s.InjOn f → count (f '' s) = count s

def Set.ncard [CardinalModel] (s : Set α) : Nat := CardinalModel.count s
theorem Set.InjOn.ncard_image [CardinalModel] {s : Set α} {f : α → β} (h : s.InjOn f) :
    (f '' s).ncard = s.ncard := CardinalModel.image_count h

class SetLike (A : Type) (B : outParam Type) where
  coe : A → Set B
  coe_injective : Function.Injective coe

instance [SetLike A B] : CoeTC A (Set B) := ⟨SetLike.coe⟩

structure Finset (α : Type) where
  carrier : Set α

namespace Finset
instance : SetLike (Finset α) α where
  coe := carrier
  coe_injective := fun ⟨_⟩ ⟨_⟩ h => congrArg Finset.mk h

theorem coe_injective {α : Type} : Function.Injective (fun s : Finset α => (s : Set α)) :=
  SetLike.coe_injective

def image (s : Finset α) (f : α → β) : Finset β := ⟨f '' (s : Set α)⟩
def univ : Finset α := ⟨setOf fun _ => True⟩
def card [CardinalModel] (s : Finset α) : Nat := (s : Set α).ncard
end Finset

theorem Set.ncard_coe_finset [CardinalModel] (s : Finset α) :
    (s : Set α).ncard = s.card := rfl

structure Subgroup (α : Type) where
  carrier : Set α

instance : SetLike (Subgroup α) α where
  coe := Subgroup.carrier
  coe_injective := fun ⟨_⟩ ⟨_⟩ h => congrArg Subgroup.mk h

def IsCyclic (sub : α → Subgroup α) (H : Subgroup α) := ∃ g, sub g = H

theorem Subgroup.isCyclic_iff_exists_zpowers_eq_top (sub : α → Subgroup α) (H : Subgroup α) :
    IsCyclic sub H ↔ ∃ g : α, sub g = H := Iff.rfl

def toFinset (s : Set α) : Finset α := ⟨s⟩
def cyclicCard [CardinalModel] (sub : α → Subgroup α) : Nat := {H | IsCyclic sub H}.ncard

open Finset
theorem revisedTransport [CardinalModel] (sub : α → Subgroup α) (n : Nat)
    (h : (univ.image fun g => toFinset (sub g : Set α)).card = n) :
    cyclicCard sub = n := by
  change {H | _}.ncard = _
  rw [← SetLike.coe_injective.injOn.ncard_image, ← h, ← Set.ncard_coe_finset,
    ← coe_injective.injOn.ncard_image]
  congr 1
  ext
  show (∃ H, IsCyclic sub H ∧ (H : Set α) = _) ↔
    ∃ S : Finset α, (∃ g, True ∧ toFinset (sub g : Set α) = S) ∧ (S : Set α) = _
  simp only [Subgroup.isCyclic_iff_exists_zpowers_eq_top, true_and]
  constructor
  · rintro ⟨H, ⟨g, rfl⟩, hH⟩
    exact ⟨toFinset (sub g : Set α), ⟨g, rfl⟩, hH⟩
  · rintro ⟨S, ⟨g, rfl⟩, hS⟩
    exact ⟨sub g, ⟨g, rfl⟩, hS⟩

#print axioms revisedTransport

end WiderA5Transport
