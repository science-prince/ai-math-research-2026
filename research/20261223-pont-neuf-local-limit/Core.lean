import Init

namespace PontNeufMultiplicity

/-- A coordinate of a colored monomial: degree, threshold, multiplicity. -/
structure Slot where
  w : Nat
  k : Nat
  e : Nat

def Weight : List Slot → Nat
  | [] => 0
  | s :: ss => s.w * s.e + Weight ss

def Cost : List Slot → Nat
  | [] => 0
  | s :: ss => s.w * s.k + Cost ss

def Context : List Slot → List (Nat × Nat)
  | [] => []
  | s :: ss => (s.w, s.k) :: Context ss

def Meets : List Slot → Prop
  | [] => True
  | s :: ss => s.k ≤ s.e ∧ Meets ss

def Add : List Slot → List Slot
  | [] => []
  | s :: ss => { s with e := s.e + s.k } :: Add ss

def Remove : List Slot → List Slot
  | [] => []
  | s :: ss => { s with e := s.e - s.k } :: Remove ss

theorem add_meets (ss : List Slot) : Meets (Add ss) := by
  induction ss with
  | nil => trivial
  | cons s ss ih =>
    exact ⟨by change s.k ≤ s.e + s.k; omega, ih⟩

theorem add_context (ss : List Slot) : Context (Add ss) = Context ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [Add, Context, ih]

theorem remove_context (ss : List Slot) : Context (Remove ss) = Context ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [Remove, Context, ih]

theorem add_weight (ss : List Slot) : Weight (Add ss) = Weight ss + Cost ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp [Add, Weight, Cost, Nat.mul_add, ih]
    omega

theorem remove_add (ss : List Slot) : Remove (Add ss) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | mk w k e => simp [Add, Remove, ih]

theorem add_remove (ss : List Slot) (h : Meets ss) : Add (Remove ss) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | mk w k e =>
      change k ≤ e ∧ Meets ss at h
      simp [Add, Remove, ih h.2, Nat.sub_add_cancel h.1]

theorem remove_cost (ss : List Slot) : Cost (Remove ss) = Cost ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [Remove, Cost, ih]

theorem remove_weight (ss : List Slot) (h : Meets ss) :
    Weight (Remove ss) + Cost ss = Weight ss := by
  have e := add_weight (Remove ss)
  rw [add_remove _ h, remove_cost] at e
  exact e.symm

theorem add_injective {a b : List Slot} (h : Add a = Add b) : a = b := by
  simpa only [remove_add] using congrArg Remove h

/-- Threshold-shift bijection at a fixed degree and fixed colored context.
    It certifies the joint-tail finite counting shift in the paper proof. -/
theorem threshold_shift (ctx : List (Nat × Nat)) (d n : Nat) :
    (∀ s, Context s = ctx → Cost s = d → Weight s = n →
       ∃ t, (Context t = ctx ∧ Meets t ∧ Weight t = n + d ∧ Remove t = s) ∧
         ∀ u, (Context u = ctx ∧ Meets u ∧ Weight u = n + d ∧ Remove u = s) → u = t) ∧
    (∀ t, Context t = ctx → Cost t = d → Weight t = n + d → Meets t →
       ∃ s, (Context s = ctx ∧ Weight s = n ∧ Add s = t) ∧
         ∀ u, (Context u = ctx ∧ Weight u = n ∧ Add u = t) → u = s) := by
  constructor
  · intro s hc hd hw
    refine ⟨Add s, ⟨(add_context s).trans hc, add_meets s, ?_, remove_add s⟩, ?_⟩
    · rw [add_weight, hw, hd]
    · intro t ht
      rw [← ht.2.2.2, add_remove t ht.2.1]
  · intro t hc hd hw hm
    refine ⟨Remove t, ⟨(remove_context t).trans hc, ?_, add_remove t hm⟩, ?_⟩
    · have hh := remove_weight t hm
      omega
    · intro s hs
      rw [← hs.2.2, remove_add]

/-- Exact degree translation for a single marked generator. -/
theorem single_shift (w k e base : Nat) (h : k ≤ e) :
    base + w * e = (base + w * (e - k)) + w * k := by
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel h]

#print axioms add_meets
#print axioms add_context
#print axioms remove_context
#print axioms add_weight
#print axioms remove_add
#print axioms add_remove
#print axioms remove_cost
#print axioms remove_weight
#print axioms add_injective
#print axioms threshold_shift
#print axioms single_shift

end PontNeufMultiplicity
