import Std
set_option autoImplicit false

namespace WaleckiRepair
universe u
variable {α : Type u}

/-- Consecutive ordered pairs. Undirected counting below identifies both orders. -/
def edges : List α → List (α × α)
  | x :: y :: ys => (x,y) :: edges (y :: ys)
  | _ => []

theorem edges_stitch (q : List α) (x : α) (r : List α) :
    edges (q ++ x :: r) = edges (q ++ [x]) ++ edges (x :: r) := by
  induction q with
  | nil => simp [edges]
  | cons a q ih =>
      cases q with
      | nil => simp [edges]
      | cons b q =>
          change (a,b) :: edges ((b::q) ++ x::r) =
            (a,b) :: (edges ((b::q) ++ [x]) ++ edges (x::r))
          rw [ih]

theorem edges_append_of_last (m r : List α) (x : α) (h : m.getLast? = some x) :
    edges (m ++ r) = edges m ++ edges (x :: r) := by
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp h
  simpa [List.append_assoc] using edges_stitch q x r

def disjoint (p q : List α) : Prop := ∀ a ∈ p, ∀ b ∈ q, a ≠ b

theorem three_part_nodup (p m q : List α) (h : (p ++ m ++ q).Nodup)
    (p' q' : List α) (hp' : p'.Nodup) (hq' : q'.Nodup)
    (hpl : ∀ a ∈ p', a ∈ p) (hqr : ∀ a ∈ q', a ∈ q) :
    (p' ++ m ++ q').Nodup := by
  obtain ⟨hpm,_,hd⟩ := List.nodup_append.mp h
  obtain ⟨_,hm,hpm'⟩ := List.nodup_append.mp hpm
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hp',hm,?_⟩,hq',?_⟩
  · intro a ha b hb
    exact hpm' a (hpl a ha) b hb
  · intro a ha b hb
    refine hd a (List.mem_append.mpr ?_) b (hqr b hb)
    rcases List.mem_append.mp ha with h | h
    · exact Or.inl (hpl a h)
    · exact Or.inr h

/-- List pieces not including the splice points: a singleton core is allowed. -/
structure Repair (α : Type u) where
  oldL : List α
  oldR : List α
  newL : List α
  newR : List α
  coreHead : α
  coreTail : List α
  coreLast : α
  end_matches : (coreHead :: coreTail).getLast? = some coreLast
  old_simple : (oldL ++ (coreHead :: coreTail) ++ oldR).Nodup
  left_simple : newL.Nodup
  right_simple : newR.Nodup
  left_subset : ∀ a ∈ newL, a ∈ oldL
  right_subset : ∀ a ∈ newR, a ∈ oldR

namespace Repair
def old (r : Repair α) : List α := r.oldL ++ (r.coreHead :: r.coreTail) ++ r.oldR
def new (r : Repair α) : List α := r.newL ++ (r.coreHead :: r.coreTail) ++ r.newR
def coreEdges (r : Repair α) : List (α × α) := edges (r.coreHead :: r.coreTail)
def oldSideEdges (r : Repair α) : List (α × α) :=
  edges (r.oldL ++ [r.coreHead]) ++ edges (r.coreLast :: r.oldR)
def newSideEdges (r : Repair α) : List (α × α) :=
  edges (r.newL ++ [r.coreHead]) ++ edges (r.coreLast :: r.newR)

theorem simple (r : Repair α) : r.new.Nodup :=
  three_part_nodup r.oldL (r.coreHead :: r.coreTail) r.oldR r.old_simple r.newL r.newR
    r.left_simple r.right_simple r.left_subset r.right_subset

theorem oldEdgeSplit (r : Repair α) :
    edges r.old = edges (r.oldL ++ [r.coreHead]) ++ r.coreEdges ++ edges (r.coreLast :: r.oldR) := by
  unfold old coreEdges
  rw [List.append_assoc]
  change edges (r.oldL ++ r.coreHead :: (r.coreTail ++ r.oldR)) = _
  rw [edges_stitch]
  change edges (r.oldL ++ [r.coreHead]) ++ edges ((r.coreHead :: r.coreTail) ++ r.oldR) = _
  rw [edges_append_of_last (r.coreHead :: r.coreTail) r.oldR r.coreLast r.end_matches]
  exact (List.append_assoc _ _ _).symm

theorem newEdgeSplit (r : Repair α) :
    edges r.new = edges (r.newL ++ [r.coreHead]) ++ r.coreEdges ++ edges (r.coreLast :: r.newR) := by
  unfold new coreEdges
  rw [List.append_assoc]
  change edges (r.newL ++ r.coreHead :: (r.coreTail ++ r.newR)) = _
  rw [edges_stitch]
  change edges (r.newL ++ [r.coreHead]) ++ edges ((r.coreHead :: r.coreTail) ++ r.newR) = _
  rw [edges_append_of_last (r.coreHead :: r.coreTail) r.newR r.coreLast r.end_matches]
  exact (List.append_assoc _ _ _).symm

def edgeMultiplicity [DecidableEq α] (e : α × α) (L : List (α × α)) : Nat :=
  L.countP fun f => (decide (f.1=e.1 ∧ f.2=e.2) || decide (f.1=e.2 ∧ f.2=e.1))

theorem oneBalance [DecidableEq α] (r : Repair α) (e : α × α) :
    edgeMultiplicity e (edges r.old) + edgeMultiplicity e r.newSideEdges =
      edgeMultiplicity e (edges r.new) + edgeMultiplicity e r.oldSideEdges := by
  rw [oldEdgeSplit, newEdgeSplit]
  simp only [edgeMultiplicity, oldSideEdges, newSideEdges, List.countP_append]
  omega

def total [DecidableEq α] (e : α × α) (f : Repair α → List (α × α)) :
    List (Repair α) → Nat
  | [] => 0
  | r::rs => edgeMultiplicity e (f r) + total e f rs

theorem globalBalance [DecidableEq α] (rs : List (Repair α)) (e : α × α) :
    total e (edges ∘ old) rs + total e newSideEdges rs =
      total e (edges ∘ new) rs + total e oldSideEdges rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
      simp only [total, Function.comp_apply]
      have h := oneBalance r e
      omega

/-- If the original rows cover each edge once and a designated subset is discarded
    by the replacements, the new rows retain each other edge once. -/
theorem exactResidual [DecidableEq α] (rs : List (Repair α)) (e : α × α)
    (hOld : total e (edges ∘ old) rs = 1)
    (hSubset : total e newSideEdges rs ≤ total e oldSideEdges rs) :
    total e (edges ∘ new) rs =
      1 - (total e oldSideEdges rs - total e newSideEdges rs) := by
  have hb := globalBalance rs e
  omega

theorem empty_if_no_old [DecidableEq α] (rs : List (Repair α)) (e : α × α)
    (hOld : total e (edges ∘ old) rs = 0)
    (hSubset : total e newSideEdges rs ≤ total e oldSideEdges rs) :
    total e (edges ∘ new) rs = 0 := by
  have hb := globalBalance rs e
  omega

theorem countBound (rs : List (Repair α)) (m : Nat) (h : rs.length ≤ m) :
    ((rs.map new).filter (fun row => row.length > 1)).length ≤ m :=
  Nat.le_trans (List.length_filter_le _ _) (by simpa using h)

def retainedRows (rs : List (Repair α)) : List (List α) :=
  (rs.map new).filter (fun row => row.length > 1)

theorem edges_short (p : List α) (h : p.length ≤ 1) : edges p = [] := by
  cases p with
  | nil => rfl
  | cons a p =>
      cases p with
      | nil => rfl
      | cons b p =>
          simp only [List.length_cons] at h
          omega

theorem empty_filter_edges (rows : List (List α)) :
    (rows.filter (fun row => row.length > 1)).flatMap edges = rows.flatMap edges := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      by_cases h : 1 < row.length
      · simp [h, ih]
      · simp [h, ih, edges_short row (by omega : row.length ≤ 1)]

theorem total_flatMap [DecidableEq α] (rs : List (Repair α)) (e : α × α)
    (f : Repair α → List (α × α)) :
    total e f rs = edgeMultiplicity e (rs.flatMap f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [total, List.flatMap_cons, edgeMultiplicity, List.countP_append] at *
      rw [ih]

theorem retainedCounts [DecidableEq α] (rs : List (Repair α)) (e : α × α) :
    edgeMultiplicity e ((retainedRows rs).flatMap edges) = total e (edges ∘ new) rs := by
  simp only [retainedRows, empty_filter_edges, List.flatMap_map, total_flatMap]
  rfl

theorem retainedSimple (rs : List (Repair α)) (p : List α) (hp : p ∈ retainedRows rs) :
    p.Nodup := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact r.simple

/-- The stored replacement rows, with trivial paths removed, realize the exact
    changed undirected edge inventory without exceeding the number of original rows. -/
theorem repairedPartition [DecidableEq α] (rs : List (Repair α)) (m : Nat)
    (hSize : rs.length ≤ m) (g : α × α → Bool)
    (hOld : ∀ e, total e (edges ∘ old) rs = if g e then 1 else 0)
    (hSubset : ∀ e, total e newSideEdges rs ≤ total e oldSideEdges rs) :
    ∃ rows : List (List α), rows.length ≤ m ∧ (∀ p ∈ rows, p.Nodup) ∧
      ∀ e, edgeMultiplicity e (rows.flatMap edges) =
        (if g e then 1 else 0) - (total e oldSideEdges rs - total e newSideEdges rs) := by
  refine ⟨retainedRows rs, countBound rs m hSize, retainedSimple rs, ?_⟩
  intro e
  rw [retainedCounts]
  by_cases he : g e = true
  · have ho := hOld e
    simp only [he, if_true] at ho ⊢
    exact exactResidual rs e ho (hSubset e)
  · have ho := hOld e
    simp [he] at ho ⊢
    exact empty_if_no_old rs e ho (hSubset e)

#print axioms edges_stitch
#print axioms three_part_nodup
#print axioms simple
#print axioms oldEdgeSplit
#print axioms newEdgeSplit
#print axioms globalBalance
#print axioms exactResidual
#print axioms empty_if_no_old
#print axioms countBound
#print axioms repairedPartition
end Repair
end WaleckiRepair
