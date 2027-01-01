import Init

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CyclicTradeWitnesses

abbrev F := Fin 11
abbrev Square := F → F → F
abbrev Patch := List (Nat × Nat × Nat)

def toF (n : Nat) : F := ⟨n % 11, Nat.mod_lt _ (by decide)⟩
def cyclic (r c : F) : F := toF (r.val + c.val)
def patched (ps : Patch) (r c : F) : F :=
  match ps.find? (fun x => x.1 == r.val && x.2.1 == c.val) with
  | none => cyclic r c
  | some x => toF x.2.2

def injective (f : F → F) : Prop := ∀ x y : F, f x = f y → x = y
instance (f : F → F) : Decidable (injective f) := by unfold injective; infer_instance

def latin (L : Square) : Prop :=
  (∀ r : F, injective (L r)) ∧ (∀ c : F, injective (fun r => L r c))
instance (L : Square) : Decidable (latin L) := by unfold latin; infer_instance

def witness (t : List Nat) (r : F) : F := toF (t[r.val]?.getD 0)
def trans (L : Square) (t : F → F) : Prop :=
  injective t ∧ injective (fun r => L r (t r))
instance (L : Square) (t : F → F) : Decidable (trans L t) := by unfold trans; infer_instance

def col (d : Fin 9) (b r : F) : F := toF (((d.val + 1) * r.val) + b.val)
def blocked (L : Square) : Prop :=
  ∀ d : Fin 9, ∀ b : F, ∃ r : F, L r (col d b r) ≠ cyclic r (col d b r)
instance (L : Square) : Decidable (blocked L) := by unfold blocked; infer_instance

def distance (L : Square) : Nat :=
  ((List.range 11).flatMap fun r =>
    (List.range 11).filter fun c => L (toF r) (toF c) != cyclic (toF r) (toF c)).length

theorem all_cyclic_affine : ∀ d : Fin 9, ∀ b : F, trans cyclic (col d b) := by decide

theorem keep_affine (L : Square) (d : Fin 9) (b : F)
    (h : ∀ r : F, L r (col d b r) = cyclic r (col d b r)) :
    trans L (col d b) := by
  refine ⟨(all_cyclic_affine d b).1, ?_⟩
  intro r s e
  exact (all_cyclic_affine d b).2 r s ((h r).symm.trans (e.trans (h s)))

def v20_1 : Patch := [(0, 0, 1), (0, 1, 5), (0, 2, 4), (0, 4, 7), (0, 5, 9), (0, 7, 0), (0, 9, 2), (1, 0, 2), (1, 1, 1), (2, 0, 4), (2, 2, 2), (3, 1, 7), (3, 4, 4), (4, 0, 0), (4, 1, 4), (4, 5, 5), (4, 7, 2), (4, 9, 9), (6, 1, 2), (6, 7, 7)]
def v20_1_w : List Nat := [0,8,1,4,7,2,5,3,9,10,6]
theorem v20_1_audit :
    latin (patched v20_1) ∧ trans (patched v20_1) (witness v20_1_w) ∧
    blocked (patched v20_1) ∧ distance (patched v20_1) = 20 := by decide
#print axioms v20_1_audit

def v20_2 : Patch := [(0, 0, 4), (0, 1, 3), (0, 3, 7), (0, 4, 5), (0, 5, 9), (0, 7, 0), (0, 9, 1), (1, 3, 5), (1, 4, 4), (2, 1, 5), (2, 3, 3), (3, 1, 1), (3, 9, 4), (4, 0, 0), (4, 1, 4), (4, 3, 9), (4, 5, 5), (4, 7, 7), (6, 3, 4), (6, 9, 9)]
def v20_2_w : List Nat := [0,1,9,2,7,3,4,5,6,8,10]
theorem v20_2_audit :
    latin (patched v20_2) ∧ trans (patched v20_2) (witness v20_2_w) ∧
    blocked (patched v20_2) ∧ distance (patched v20_2) = 20 := by decide
#print axioms v20_2_audit

def v21_1 : Patch := [(0, 0, 1), (0, 1, 5), (0, 2, 4), (0, 4, 7), (0, 5, 9), (0, 7, 2), (0, 9, 0), (1, 0, 2), (1, 1, 1), (2, 0, 4), (2, 2, 2), (2, 7, 0), (2, 9, 9), (3, 1, 7), (3, 4, 4), (4, 0, 0), (4, 1, 4), (4, 5, 5), (4, 7, 9), (6, 1, 2), (6, 7, 7)]
def v21_1_w : List Nat := [0,2,8,1,5,6,3,10,7,4,9]
theorem v21_1_audit :
    latin (patched v21_1) ∧ trans (patched v21_1) (witness v21_1_w) ∧
    blocked (patched v21_1) ∧ distance (patched v21_1) = 21 := by decide
#print axioms v21_1_audit

def v21_2 : Patch := [(0, 0, 4), (0, 1, 3), (0, 3, 9), (0, 4, 5), (0, 5, 7), (0, 7, 0), (0, 9, 1), (1, 3, 5), (1, 4, 4), (2, 1, 5), (2, 3, 3), (2, 5, 9), (2, 7, 7), (3, 1, 1), (3, 9, 4), (4, 0, 0), (4, 1, 4), (4, 5, 5), (4, 7, 9), (6, 3, 4), (6, 9, 9)]
def v21_2_w : List Nat := [0,1,3,2,7,6,4,5,10,8,9]
theorem v21_2_audit :
    latin (patched v21_2) ∧ trans (patched v21_2) (witness v21_2_w) ∧
    blocked (patched v21_2) ∧ distance (patched v21_2) = 21 := by decide
#print axioms v21_2_audit

def v23Split_1 : Patch := [(0, 0, 2), (0, 2, 3), (0, 3, 7), (0, 7, 0), (1, 2, 4), (1, 3, 3), (2, 0, 4), (2, 2, 2), (4, 0, 0), (4, 3, 4), (4, 7, 7), (3, 0, 9), (8, 0, 3), (1, 0, 8), (5, 0, 1), (9, 0, 5), (2, 6, 9), (3, 6, 3), (8, 6, 8), (9, 7, 9), (2, 7, 8), (1, 7, 1), (5, 7, 5)]
def v23Split_1_w : List Nat := [0,4,1,9,2,10,5,3,6,7,8]
theorem v23Split_1_audit :
    latin (patched v23Split_1) ∧ trans (patched v23Split_1) (witness v23Split_1_w) ∧
    blocked (patched v23Split_1) ∧ distance (patched v23Split_1) = 23 := by decide
#print axioms v23Split_1_audit

#print axioms all_cyclic_affine
#print axioms keep_affine
end CyclicTradeWitnesses
