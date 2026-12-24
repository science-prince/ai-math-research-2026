import Lean

/-! Finite kernel checks for marked Greg-tree skeletons. This file does not
formalize EGFs, analytic transfer, or probability convergence. -/

namespace GregSkeleton

inductive Vertex where
  | mark (children : Nat)
  | branch (aboveTwo : Nat)
  deriving Inhabited, DecidableEq

def marked : List Vertex → Nat
  | [] => 0
  | .mark _ :: vs => 1 + marked vs
  | .branch _ :: vs => marked vs

def neutral : List Vertex → Nat
  | [] => 0
  | .mark _ :: vs => neutral vs
  | .branch _ :: vs => 1 + neutral vs

def outSum : List Vertex → Nat
  | [] => 0
  | .mark k :: vs => k + outSum vs
  | .branch e :: vs => e + 2 + outSum vs

def markedArity : List Vertex → Nat
  | [] => 0
  | .mark k :: vs => k + markedArity vs
  | .branch _ :: vs => markedArity vs

def branchExcess : List Vertex → Nat
  | [] => 0
  | .mark _ :: vs => branchExcess vs
  | .branch e :: vs => e + branchExcess vs

def defect (vs : List Vertex) : Nat := markedArity vs + branchExcess vs

theorem vertex_count (vs : List Vertex) :
    vs.length = marked vs + neutral vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp only [List.length_cons, marked, neutral] <;> omega

theorem outSum_charge (vs : List Vertex) :
    outSum vs = 2 * neutral vs + defect vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v <;> simp only [outSum, neutral, defect, markedArity, branchExcess]
    all_goals unfold defect at ih; omega

theorem marked_eq_branch_plus_one_plus_defect (vs : List Vertex)
    (h : outSum vs + 1 = vs.length) :
    marked vs = neutral vs + 1 + defect vs := by
  have hv := vertex_count vs
  have ho := outSum_charge vs
  omega

theorem branch_bound (vs : List Vertex) (h : outSum vs + 1 = vs.length) :
    neutral vs + 1 ≤ marked vs := by
  have hh := marked_eq_branch_plus_one_plus_defect vs h
  omega

theorem stem_and_edge_slots (vs : List Vertex)
    (h : outSum vs + 1 = vs.length) :
    (outSum vs + 1) + 1 + defect vs = 2 * marked vs := by
  have hv := vertex_count vs
  have hh := marked_eq_branch_plus_one_plus_defect vs h
  omega

theorem defect_zero_iff (vs : List Vertex) :
    defect vs = 0 ↔ markedArity vs = 0 ∧ branchExcess vs = 0 := by
  unfold defect
  omega

theorem defect_one_iff (vs : List Vertex) :
    defect vs = 1 ↔ ((markedArity vs = 1 ∧ branchExcess vs = 0) ∨
                    (markedArity vs = 0 ∧ branchExcess vs = 1)) := by
  unfold defect
  omega

theorem sampled_child_count_le (vs : List Vertex) (k : Nat)
    (h : Vertex.mark k ∈ vs) : k ≤ markedArity vs := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst v
      simp [markedArity]
    · have hi := ih hm
      cases v <;> simp only [markedArity] <;> omega

theorem above_two_le (vs : List Vertex) (e : Nat)
    (h : Vertex.branch e ∈ vs) : e ≤ branchExcess vs := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst v
      simp [branchExcess]
    · have hi := ih hm
      cases v <;> simp only [branchExcess] <;> omega

theorem sampled_internal_and_nonbinary_force_two (vs : List Vertex)
    (k e : Nat) (hk : Vertex.mark (k + 1) ∈ vs)
    (he : Vertex.branch (e + 1) ∈ vs) : 2 ≤ defect vs := by
  have hm := sampled_child_count_le vs (k + 1) hk
  have hb := above_two_le vs (e + 1) he
  unfold defect
  omega

theorem zero_defect_all_marked_leaves (vs : List Vertex) (k : Nat)
    (h : defect vs = 0) (hm : Vertex.mark k ∈ vs) : k = 0 := by
  have hh := (defect_zero_iff vs).mp h
  have hb := sampled_child_count_le vs k hm
  omega

theorem zero_defect_all_branches_binary (vs : List Vertex) (e : Nat)
    (h : defect vs = 0) (hb : Vertex.branch e ∈ vs) : e = 0 := by
  have hh := (defect_zero_iff vs).mp h
  have hm := above_two_le vs e hb
  omega

def positiveMarks : List Vertex → Nat
  | [] => 0
  | .mark 0 :: vs => positiveMarks vs
  | .mark (_ + 1) :: vs => positiveMarks vs + 1
  | .branch _ :: vs => positiveMarks vs

def highBranches : List Vertex → Nat
  | [] => 0
  | .mark _ :: vs => highBranches vs
  | .branch 0 :: vs => highBranches vs
  | .branch (_ + 1) :: vs => highBranches vs + 1

theorem positiveMarks_le_charge (vs : List Vertex) :
    positiveMarks vs ≤ markedArity vs := by
  induction vs with
  | nil => decide
  | cons v vs ih =>
    cases v with
    | mark k => cases k <;> simp only [positiveMarks, markedArity] <;> omega
    | branch e => exact ih

theorem highBranches_le_charge (vs : List Vertex) :
    highBranches vs ≤ branchExcess vs := by
  induction vs with
  | nil => decide
  | cons v vs ih =>
    cases v with
    | mark k => exact ih
    | branch e => cases e <;> simp only [highBranches, branchExcess] <;> omega

theorem charge_pos_iff_positiveMarks (vs : List Vertex) :
    0 < markedArity vs ↔ 0 < positiveMarks vs := by
  induction vs with
  | nil => decide
  | cons v vs ih =>
    cases v with
    | mark k => cases k <;> simp only [positiveMarks, markedArity] <;> omega
    | branch e => exact ih

theorem charge_pos_iff_highBranches (vs : List Vertex) :
    0 < branchExcess vs ↔ 0 < highBranches vs := by
  induction vs with
  | nil => decide
  | cons v vs ih =>
    cases v with
    | mark k => exact ih
    | branch e => cases e <;> simp only [highBranches, branchExcess] <;> omega

theorem charge_one_exactly_one_unary_mark (vs : List Vertex)
    (h : markedArity vs = 1) :
    positiveMarks vs = 1 ∧ (∀ k, Vertex.mark k ∈ vs → k ≤ 1) := by
  have hp := positiveMarks_le_charge vs
  have hh : 0 < positiveMarks vs := (charge_pos_iff_positiveMarks vs).mp (by omega)
  constructor
  · omega
  · intro k hk
    have hle := sampled_child_count_le vs k hk
    omega

theorem excess_one_exactly_one_ternary_branch (vs : List Vertex)
    (h : branchExcess vs = 1) :
    highBranches vs = 1 ∧ (∀ e, Vertex.branch e ∈ vs → e ≤ 1) := by
  have hp := highBranches_le_charge vs
  have hh : 0 < highBranches vs := (charge_pos_iff_highBranches vs).mp (by omega)
  constructor
  · omega
  · intro e he
    have hle := above_two_le vs e he
    omega

def putIn (x : Nat) : List (List Nat) → List (List (List Nat))
  | [] => []
  | b :: bs => ((x :: b) :: bs) :: ((putIn x bs).map (b :: ·))

def partitions : List Nat → List (List (List Nat))
  | [] => [[]]
  | x :: xs => (partitions xs).flatMap (fun bs => ([x] :: bs) :: putIn x bs)

def deleteOne : List Nat → List (List Nat)
  | [] => []
  | x :: xs => xs :: (deleteOne xs).map (x :: ·)

structure Profile where
  b : Nat
  markKids : Nat
  extra : Nat
  deriving DecidableEq, Repr

def addP (p q : Profile) : Profile :=
  ⟨p.b + q.b, p.markKids + q.markKids, p.extra + q.extra⟩

def chooseChildren : List (List Profile) → List Profile
  | [] => [⟨0, 0, 0⟩]
  | xs :: xss => xs.flatMap (fun x => (chooseChildren xss).map (addP x))

def profiles : Nat → List Nat → List Profile
  | 0, _ => []
  | fuel + 1, labels =>
    (deleteOne labels).flatMap (fun rest =>
      (partitions rest).flatMap (fun blocks =>
        (chooseChildren (blocks.map (profiles fuel))).map
          (fun p => ⟨p.b, p.markKids + blocks.length, p.extra⟩))) ++
    ((partitions labels).filter (2 ≤ ·.length)).flatMap (fun blocks =>
      (chooseChildren (blocks.map (profiles fuel))).map
        (fun p => ⟨p.b + 1, p.markKids, p.extra + (blocks.length - 2)⟩))

def census (r : Nat) : List Profile := profiles r (List.range r)
def numberOf (r b a e : Nat) : Nat :=
  ((census r).filter (· == ⟨b, a, e⟩)).length

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem finite_totals : [1, 2, 3, 4].map (fun r => (census r).length) =
    [1, 3, 22, 262] := by decide
theorem finite_binary : [1, 2, 3, 4].map (fun r => numberOf r (r - 1) 0 0) =
    [1, 1, 3, 15] := by decide
theorem finite_unary_mark : [2, 3, 4].map (fun r => numberOf r (r - 2) 1 0) =
    [2, 9, 60] := by decide
theorem finite_ternary_branch : [2, 3, 4].map (fun r => numberOf r (r - 2) 0 1) =
    [0, 1, 10] := by decide
theorem finite_all_charge :
    ([1, 2, 3, 4].all (fun r => (census r).all
      (fun p => p.b + 1 + p.markKids + p.extra == r))) = true := by decide

#print axioms vertex_count
#print axioms outSum_charge
#print axioms marked_eq_branch_plus_one_plus_defect
#print axioms branch_bound
#print axioms stem_and_edge_slots
#print axioms defect_zero_iff
#print axioms defect_one_iff
#print axioms sampled_child_count_le
#print axioms above_two_le
#print axioms sampled_internal_and_nonbinary_force_two
#print axioms zero_defect_all_marked_leaves
#print axioms zero_defect_all_branches_binary
#print axioms positiveMarks_le_charge
#print axioms highBranches_le_charge
#print axioms charge_pos_iff_positiveMarks
#print axioms charge_pos_iff_highBranches
#print axioms charge_one_exactly_one_unary_mark
#print axioms excess_one_exactly_one_ternary_branch
#print axioms finite_totals
#print axioms finite_binary
#print axioms finite_unary_mark
#print axioms finite_ternary_branch
#print axioms finite_all_charge

end GregSkeleton
