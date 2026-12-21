import Std
namespace Shore
inductive Role where
  | oddSite | hidden | singleCap | pairedCap | donor (i : Nat) | recipient (i : Nat)
  deriving DecidableEq

def endsAt (t : Nat) : Role → Nat
  | .oddSite | .singleCap => 1
  | .hidden | .pairedCap => 0
  | .donor i => if i < t then 0 else 1
  | .recipient i => if i < t then 2 else 1

def blankAt (t : Nat) (r : Role) : Prop :=
  r = .hidden ∨ r = .pairedCap ∨ ∃ j < t, r = .donor j

theorem blank_iff (t : Nat) (r : Role) : endsAt t r = 0 ↔ blankAt t r := by
  cases r <;> simp [blankAt, endsAt, ite_eq_left_iff] <;> split <;> simp

theorem safe_recipient {V : Type} (role : V → Role) (adj : V → V → Prop)
    (v : V) (t : Nat)
    (noH : ∀ u, adj v u → role u ≠ .hidden)
    (noC : ∀ u, adj v u → role u ≠ .pairedCap)
    (noD : ∀ u j, adj v u → j < t → role u ≠ .donor j)
    (u : V) (hu : adj v u) : 0 < endsAt t (role u) := by
  apply Nat.pos_of_ne_zero
  intro hz
  rcases (blank_iff _ _).mp hz with h | h | ⟨j, hj, h⟩
  · exact noH u hu h
  · exact noC u hu h
  · exact noD u j hu hj h

theorem stage_counts (i : Nat) :
    endsAt i (.donor i) = 1 ∧ endsAt (i + 1) (.donor i) = 0 ∧
    endsAt i (.recipient i) = 1 ∧ endsAt (i + 1) (.recipient i) = 2 := by
  simp [endsAt]

theorem other_roles_unchanged (i : Nat) {r : Role}
    (h1 : r ≠ .donor i) (h2 : r ≠ .recipient i) :
    endsAt (i+1) r = endsAt i r := by
  cases r <;> simp_all [endsAt] <;> split <;> split <;> omega

theorem fan_count {sources reachableNeighbors nonblankNeighbors : Nat}
    (hcover : sources + nonblankNeighbors ≤ reachableNeighbors)
    (hmore : reachableNeighbors < sources + nonblankNeighbors) : False := by omega

def markSafe {V : Type} (mark : V → Prop) (p : List V) : Prop :=
  ∀ x ∈ p, ∀ y ∈ p, mark x → mark y → x = y

theorem protected_after_rotation {V : Type} {mark : V → Prop} {a : V} {p p' : List V}
    (hp : markSafe mark p) (ha : ¬mark a) (h : ∀ x ∈ p', x ∈ a :: p) :
    markSafe mark p' := by
  intro x hx y hy hmx hmy
  have pull (z : V) (hz : z ∈ p') (hmz : mark z) : z ∈ p := by
    rcases List.mem_cons.mp (h z hz) with e | e
    · subst z
      exact (ha hmz).elim
    · exact e
  exact hp x (pull x hx hmx) y (pull y hy hmy) hmx hmy

theorem paired_arms_disjoint {V : Type} (p r : List V) (c : V) (h : (p ++ c :: r).Nodup) :
    ∀ x ∈ p, ∀ y ∈ r, x ≠ y := by
  obtain ⟨_, _, h⟩ := List.nodup_append.mp h
  exact fun x hx y hy => h x hx y (List.mem_cons_of_mem _ hy)

theorem glued_nodup {V : Type} (l o r : List V)
    (hl : l.Nodup) (ho : o.Nodup) (hr : r.Nodup)
    (hlo : ∀ x ∈ l, ∀ y ∈ o, x ≠ y)
    (hlr : ∀ x ∈ l, ∀ y ∈ r, x ≠ y)
    (hor : ∀ x ∈ o, ∀ y ∈ r, x ≠ y) : (l ++ o ++ r).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨hl, ho, hlo⟩, hr, ?_⟩
  intro x hx y hy
  rcases List.mem_append.mp hx with hx | hx
  · exact hlr x hx y hy
  · exact hor x hx y hy

def walkEdges {V : Type} (x : V) : List V → List (V × V)
  | [] => []
  | y :: ys => (x, y) :: walkEdges y ys

def walkLast {V : Type} (x : V) : List V → V
  | [] => x
  | y :: ys => walkLast y ys

theorem one_glue_edges {V : Type} (x : V) (p : List V) (y : V) (q : List V) :
    walkEdges x (p ++ y :: q) = walkEdges x p ++ (walkLast x p, y) :: walkEdges y q := by
  induction p generalizing x with
  | nil => rfl
  | cons z zs ih => simp [walkEdges, walkLast, ih]

theorem two_glue_edges {V : Type} (x y z : V) (l o r : List V) :
    walkEdges x ((l ++ y :: o) ++ z :: r) =
      walkEdges x l ++ (walkLast x l, y) :: (walkEdges y o ++ (walkLast y o, z) :: walkEdges z r) := by
  rw [List.append_assoc, List.cons_append, one_glue_edges, one_glue_edges]

theorem doubled_lift (m hidden q pairMarks coreRows outerRows : Nat)
    (baseBalance : 2 * coreRows + 2 * pairMarks + hidden = m + q)
    (portsAndHidden : q + hidden ≤ m) :
    2 * (outerRows + (coreRows + pairMarks - q)) + hidden + q = 2 * outerRows + m := by
  omega

theorem exterior_lower (whole outer q m hidden : Nat)
    (count : 2 * whole + q = 2 * outer + (m - hidden)) (hiddenBound : hidden ≤ m)
    (outerMin : Nat) (minimal : outerMin ≤ outer) :
    2 * outerMin + m ≤ 2 * whole + q + hidden := by omega

theorem even_order_budget (whole outer q m hidden n nOuter : Nat)
    (order : nOuter + m = n + q)
    (size : 2 * whole + hidden + q = 2 * outer + m)
    (hOut : 2 * outer ≤ nOuter + 1)
    (heven : n % 2 = 0) :
    whole + hidden / 2 ≤ n / 2 := by omega
end Shore
#print axioms Shore.safe_recipient
#print axioms Shore.other_roles_unchanged
#print axioms Shore.protected_after_rotation
#print axioms Shore.paired_arms_disjoint
#print axioms Shore.glued_nodup
#print axioms Shore.two_glue_edges
#print axioms Shore.doubled_lift
#print axioms Shore.exterior_lower
#print axioms Shore.even_order_budget