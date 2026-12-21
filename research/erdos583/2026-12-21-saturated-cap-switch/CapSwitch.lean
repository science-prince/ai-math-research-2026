import Std
set_option autoImplicit false
namespace CapSwitch
universe u
variable {V : Type u}

def tailEdges (a : V) : List V → List (V × V)
  | [] => []
  | b :: bs => (a, b) :: tailEdges b bs

def rowEdges : List V → List (V × V)
  | [] => []
  | a :: as => tailEdges a as

theorem tail_boundary (u : V) (A : List V) (x : V) (B : List V) :
    tailEdges u (A ++ x :: B) = tailEdges u (A ++ [x]) ++ tailEdges x B := by
  induction A generalizing u with
  | nil => simp [tailEdges]
  | cons a A ih => simp [tailEdges, ih]

theorem row_boundary (A : List V) (x : V) (B : List V) :
    rowEdges (A ++ x :: B) = rowEdges (A ++ [x]) ++ tailEdges x B := by
  cases A with
  | nil => simp [rowEdges, tailEdges]
  | cons a A => simpa [rowEdges] using tail_boundary a A x B

theorem drop_virtual_inventory (A B : List V) (x y : V) :
    rowEdges (A ++ x :: y :: B) =
      rowEdges (A ++ [x]) ++ [(x,y)] ++ rowEdges (y :: B) := by
  rw [row_boundary]
  simp [rowEdges, tailEdges, List.append_assoc]

theorem left_cap_inventory (A : List V) (x u : V) :
    rowEdges (A ++ [x,u]) = rowEdges (A ++ [x]) ++ [(x,u)] := by
  simpa [tailEdges] using row_boundary A x [u]

theorem right_cap_inventory (B : List V) (y v : V) :
    rowEdges (v :: y :: B) = [(v,y)] ++ rowEdges (y :: B) := by
  rfl

theorem split_rows_simple (A B : List V) (x y u v : V)
    (h : (A ++ x :: y :: B).Nodup)
    (hu : u ∉ A ++ [x]) (hv : v ∉ y :: B) :
    (A ++ [x,u]).Nodup ∧ (v :: y :: B).Nodup := by
  have hL : (A ++ [x]).Nodup := by
    have hs := List.sublist_append_left (A ++ [x]) (y :: B)
    simp only [List.append_assoc, List.singleton_append] at hs
    exact hs.nodup h
  have hR : (y :: B).Nodup := by
    have hs := List.sublist_append_right (A ++ [x]) (y :: B)
    simp only [List.append_assoc, List.singleton_append] at hs
    exact hs.nodup h
  constructor
  · rw [show A ++ [x,u] = (A ++ [x]) ++ [u] by simp [List.append_assoc]]
    refine List.nodup_append.mpr ⟨hL, by simp, ?_⟩
    intro a ha b hb e
    have hbu : b = u := by simpa using hb
    exact hu (hbu ▸ e ▸ ha)
  · exact List.nodup_cons.mpr ⟨hv,hR⟩

theorem subdivision_simple (A B : List V) (x y u v : V)
    (h : (A ++ x :: y :: B).Nodup)
    (hu : u ∉ A ++ x :: y :: B)
    (hv : v ∉ A ++ x :: y :: B)
    (huv : u ≠ v) :
    (A ++ x :: u :: v :: y :: B).Nodup := by
  have hs3 := List.nodup_append.mp (show ((A ++ [x]) ++ (y :: B)).Nodup by simpa using h)
  have huL : u ∉ A ++ [x] := fun hx => hu
    (by simpa [List.append_assoc] using List.mem_append_left (y :: B) hx)
  have hvL : v ∉ A ++ [x] := fun hx => hv
    (by simpa [List.append_assoc] using List.mem_append_left (y :: B) hx)
  have huR : u ∉ y :: B := fun hx => hu
    (by simpa [List.append_assoc] using List.mem_append_right (A ++ [x]) hx)
  have hvR : v ∉ y :: B := fun hx => hv
    (by simpa [List.append_assoc] using List.mem_append_right (A ++ [x]) hx)
  rw [show A ++ x :: u :: v :: y :: B = (A ++ [x]) ++ u :: v :: y :: B by simp [List.append_assoc]]
  refine List.nodup_append.mpr ⟨hs3.1, ?_, ?_⟩
  · simp [List.nodup_cons, huv, huR, hvR, hs3.2.1]
  · intro a ha b hb heq
    subst b
    simp only [List.mem_cons] at hb
    rcases hb with e | e | hr
    · exact huL (e ▸ ha)
    · exact hvL (e ▸ ha)
    · exact hs3.2.2 a ha a (List.mem_cons.mpr hr) rfl

theorem replace_one_by_two (a b : List (List V)) (r s t : List V) :
    (a ++ r :: s :: b).length = (a ++ t :: b).length + 1 := by simp; omega

theorem bridge_even_budget {a b pa pb : Nat}
    (ha : 2*pa ≤ a+2) (hb : 2*pb ≤ b+2)
    (hp : 1 ≤ pa + pb) : 2*(pa+pb-1) ≤ a+b+2 := by omega

theorem bridge_light_odd_budget {a b pa pb : Nat}
    (ha : 2*pa ≤ a+1) (hb : 2*pb ≤ b+3)
    (hp : 1 ≤ pa + pb) : 2*(pa+pb-1) ≤ a+b+2 := by omega

theorem strict_double {a b : Nat} (h : a < b) : 2*(a+1) < a+b+2 := by omega

theorem balanced_residual {a pa pb : Nat}
    (hpar : a % 2 = 1) (ha : 2*pa ≤ a+3) (hb : 2*pb ≤ a+3)
    (hf : 2*a+2 < 2*(pa+pb-1)) :
    2*pa = a+3 ∧ 2*pb = a+3 := by omega

#print axioms drop_virtual_inventory
#print axioms left_cap_inventory
#print axioms right_cap_inventory
#print axioms split_rows_simple
#print axioms subdivision_simple
#print axioms replace_one_by_two
#print axioms bridge_even_budget
#print axioms bridge_light_odd_budget
#print axioms strict_double
#print axioms balanced_residual
end CapSwitch
