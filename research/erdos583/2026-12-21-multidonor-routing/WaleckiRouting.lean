import Std
namespace WaleckiRouting

def edge (x y : Nat) : Nat × Nat := if x ≤ y then (x,y) else (y,x)

def trace : List Nat → List (Nat × Nat)
  | x::y::rest => edge x y :: trace (y::rest)
  | _ => []

theorem trace_glue (L R : List Nat) (v : Nat) :
    trace ((L++[v])++R) = trace (L++[v]) ++ trace (v::R) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y T =>
      change edge x y :: trace (((y::T)++[v])++R) =
        (edge x y :: trace ((y::T)++[v])) ++ trace (v::R)
      rw [ih]
      rfl

theorem disjoint_shore_glue (shore : Nat → Nat) (L R : List Nat)
    (v a b : Nat) (hL : (L++[v]).Nodup) (hR : R.Nodup)
    (hA : ∀ x ∈ L, shore x = a) (hB : ∀ y ∈ R, shore y = b)
    (hAB : a ≠ b) (hVB : shore v ≠ b) :
    ((L++[v])++R).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hL,hR,?_⟩
  intro x hx y hy he
  rcases List.mem_append.mp hx with hx|hx
  · exact hAB ((hA x hx).symm.trans ((congrArg shore he).trans (hB y hy)))
  · have hxv : x=v := List.mem_singleton.mp hx
    exact hVB ((congrArg shore hxv.symm).trans ((congrArg shore he).trans (hB y hy)))

theorem parked_edges (D P S : List Nat) (v w : Nat) :
    (trace ((D++[v])++[w]) ++ trace ((P++[v])++S)).Perm
      (trace (D++[v]) ++ trace (P++[v]) ++ trace (v::S) ++ [edge v w]) := by
  rw [trace_glue,trace_glue]
  simp only [trace, List.append_assoc]
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := [edge v w]) (l₂ := trace (P++[v]) ++ trace (v::S)))

theorem zip_blocks {α : Type} (B S : List (List α)) (h : B.length = S.length) :
    (List.zipWith (· ++ ·) B S).flatten.Perm (B.flatten ++ S.flatten) := by
  induction B generalizing S with
  | nil => cases S <;> simp_all
  | cons b B ih =>
    cases S with
    | nil => simp at h
    | cons s S =>
      have hs : B.length = S.length := by simpa using h
      simp only [List.zipWith_cons_cons, List.flatten_cons]
      apply List.Perm.trans ((ih S hs).append_left (b++s))
      simp only [List.append_assoc]
      apply List.Perm.append_left
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := s) (l₂ := B.flatten)).append_right S.flatten

theorem rotated_edge_blocks {α : Type} (B S : List (List α)) (s : List α)
    (h : B.length = (s::S).length) :
    (List.zipWith (· ++ ·) B (S++[s])).flatten.Perm
      (B.flatten ++ (s::S).flatten) := by
  have hp : (S++[s]).Perm (s::S) := List.perm_append_comm
  have hl : B.length = (S++[s]).length := h.trans hp.length_eq.symm
  apply (zip_blocks B (S++[s]) hl).trans
  apply List.Perm.append_left
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact List.perm_append_comm

theorem retained_chain_overload (a : Nat) (ha : 2 ≤ a) :
    a < 2*a-1 ∧ a < 2*a := by omega

theorem even_path_count (a b : Nat) : (2*a+2*b)/2 = a+b := by omega

#print axioms trace_glue
#print axioms disjoint_shore_glue
#print axioms parked_edges
#print axioms zip_blocks
#print axioms rotated_edge_blocks
#print axioms retained_chain_overload
#print axioms even_path_count
end WaleckiRouting
