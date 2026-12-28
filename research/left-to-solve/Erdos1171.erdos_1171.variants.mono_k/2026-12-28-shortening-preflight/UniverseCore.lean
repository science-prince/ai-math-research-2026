import Lean
universe u v
def S (α : Type u) := α → Prop
instance : Membership α (S α) := ⟨fun A x => A x⟩
def image (r : α → β) (A : S α) : S β := fun y => ∃ x ∈ A, r x = y
infixr:80 " '' " => image
abbrev As (A : S α) := {x // x ∈ A}
structure E (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
instance : CoeFun (E α β) (fun _ => α → β) := ⟨E.toFun⟩
theorem E.inj (r : E α β) : Function.Injective r := by
  intro x y h
  simpa only [r.left_inv] using congrArg r.invFun h
noncomputable def E.image (e : E α β) (A : S α) : E (As A) (As (e '' A)) := by
  classical
  let f : As A → As (e '' A) := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  let g : As (e '' A) → As A := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  refine ⟨f,g,?_,?_⟩
  · intro x
    exact Subtype.ext (e.inj (Classical.choose_spec (f x).2).2)
  · intro y
    exact Subtype.ext (Classical.choose_spec y.2).2
structure RI {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) extends E α β where
  map_rel_iff' : ∀ {a b}, s (toE a) (toE b) ↔ r a b
instance {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop} : CoeFun (RI r s) (fun _ => α → β) := ⟨fun r => r.1⟩
class WO (α : Type u) (r : α → α → Prop) : Prop where
  ok : True
instance [LT α] : WO α LT.lt := ⟨trivial⟩
instance {A : S α} [LT α] : LT (As A) := ⟨fun x y => x.1 < y.1⟩
abbrev O.{w} : Type (w+1) := ULift.{w+1} Nat
@[irreducible] def olift.{x,y} (o : O.{y}) : O.{max x y} := ⟨o.down⟩
@[simp] theorem olift_inj.{x,y} {a b : O.{y}} : olift.{x,y} a = olift.{x,y} b ↔ a = b := by
  unfold olift
  constructor
  · intro q; cases a; cases b; cases q; rfl
  · intro q; cases q; rfl
@[irreducible] def ot {α : Type u} (r : α → α → Prop) [WO α r] : O.{u} := ⟨0⟩
notation "ty " α:70 => @ot α LT.lt inferInstance
@[irreducible] def oBase.{x} : O.{x} := ⟨0⟩
@[simp] theorem liftBase.{x,y} : olift.{x,y} (oBase.{y}) = oBase.{max x y} := by
  unfold olift oBase
  rfl
variable (lift_type_eq : ∀ {α : Type u} {β : Type v} {r s} [WO α r] [WO β s],
  olift.{v,u} (ot r) = olift.{u,v} (ot s) ↔ Nonempty (RI r s))
def W.{z} : Type z := ULift Nat
instance : LT W := ⟨fun x y => x.down < y.down⟩
class HasIso {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop) : Prop where
  exists_iso : Nonempty (RI r s)
instance : HasIso (LT.lt : W.{u} → W.{u} → Prop) (LT.lt : W.{v} → W.{v} → Prop) := by
  refine ⟨⟨⟨⟨fun x => ⟨x.down⟩,fun y => ⟨y.down⟩,?_,?_⟩,?_⟩⟩⟩
  · intro x; cases x; rfl
  · intro y; cases y; rfl
  · intro a b; rfl
theorem with_extra.{x,y,z} {a : Type x} {b : Type y} {r s} [WO a r] [WO b s] [H : HasIso r s] :
    olift.{max y z,x} (ot r) = olift.{max x z,y} (ot s) ↔ Nonempty (RI r s) := by
  constructor
  · intro; exact H.exists_iso
  · intro; unfold olift ot; rfl
theorem infer_unused_lift_level {G : Prop}
    (ok : RI (LT.lt : W.{u} → W.{u} → Prop) (LT.lt : W.{v} → W.{v} → Prop) → G) : G := by
  let ⟨r⟩ := (@with_extra.{_,_,0} W W LT.lt LT.lt).1 (by unfold olift ot; rfl)
  exact ok r
#print axioms infer_unused_lift_level

theorem explicit_lift_binding
    {α : Type u} {β : Type v} [LT α] [LT β]
    (r : RI (LT.lt : α → α → Prop) (LT.lt : β → β → Prop))
    (A : S α) (t : ty (As A) = oBase.{u}) : ty (As (r '' A)) = oBase.{v} := by
  letI : HasIso (LT.lt : As A → As A → Prop) (LT.lt : As (r '' A) → As (r '' A) → Prop) :=
    ⟨⟨⟨r.1.image A,r.2⟩⟩⟩
  rw [← olift_inj.{u}, ← with_extra (r := LT.lt) |>.2 ⟨⟨r.1.image A,r.2⟩⟩]
  simp [t]
#print axioms explicit_lift_binding
