import Init
set_option autoImplicit false

namespace A007030

/- The proofs below support the paper and finite programs. They do not encode
   planar embeddings, enumerate triangulations, or prove the registered problem. -/
def bit (b : Bool) : Nat := if b then 1 else 0
def nz : List Bool → Nat
  | [] => 0
  | b :: t => bit b + nz t
def last (p : Bool) : List Bool → Bool
  | [] => p
  | b :: t => last b t
def good (p : Bool) : List Bool → Prop
  | [] => True
  | b :: t => ¬(p = true ∧ b = true) ∧ good b t

theorem last_nonempty (p q b : Bool) (t : List Bool) :
    last p (b :: t) = last q (b :: t) := rfl

theorem path_credit (w : List Bool) (p : Bool) (h : good p w) :
    2 * nz w + bit p ≤ w.length + bit (last p w) := by
  induction w generalizing p with
  | nil => simp [nz, last]
  | cons b t ih =>
    have hh : ¬ (p = true ∧ b = true) ∧ good b t := h
    have h0 := ih b hh.2
    have ha : 2 * bit b + bit p ≤ 1 + bit b := by
      cases p <;> cases b <;> simp [bit] at hh ⊢
    simp only [nz, List.length_cons, last]
    omega

theorem cycle_bound (w : List Bool) (h : good (last false w) w) :
    2 * nz w ≤ w.length := by
  have hh := path_credit w (last false w) h
  cases w with
  | nil => decide
  | cons b t =>
    rw [last_nonempty (last false (b :: t)) false b t] at hh
    omega

theorem cycle_obstructed (w : List Bool) (h : w.length < 2 * nz w) :
    ¬ good (last false w) w := by
  intro hg
  have hh := cycle_bound w hg
  omega

theorem sphere_parameters (n m k e : Nat)
    (hz : n = m + k) (he : 2*n=4+3*k+e) :
    n+e+4=3*m ∧ k+e+4=2*m := by omega

theorem largest_independent_size (n k : Nat) (hn : 2 ≤ n)
    (h1 : 3*k ≤ 2*n-4)
    (h2 : 2*n-4 < 3*(k+1)) :
    k = (2*n-4)/3 ∧ 2*n-4-3*k ≤ 2 := by omega

theorem strict_nonham_threshold (n k : Nat) (hn : 13 ≤ n)
    (hk : k = (2*n-4)/3) : n < 2*k := by omega

theorem face_slack (f k e vacancies degreeExtra : Nat)
    (hf : f=3*k+e) (hg : f=3*k+vacancies+degreeExtra) :
    vacancies+degreeExtra=e := by omega

def wt : List Nat → Nat
  | [] => 0
  | d::t => d + wt t
def supp (w : List Nat) : List Nat := w.filter (· ≠ 0)

theorem supp_le_one (w : List Nat) (h : wt w ≤ 1) :
    supp w = [] ∨ supp w = [1] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change x + wt xs ≤ 1 at h
    by_cases hx : x = 0
    · subst x
      have hh : wt xs ≤ 1 := by omega
      simpa [supp] using ih hh
    · have h1 : x = 1 := by omega
      have h0 : wt xs = 0 := by omega
      have hh : supp xs = [] := by
        clear ih hx h1 h
        induction xs with
        | nil => rfl
        | cons y ys it =>
          change y + wt ys = 0 at h0
          have hY : y = 0 := by omega
          have ht : wt ys = 0 := by omega
          subst y
          simpa [supp] using it ht
      exact Or.inr (by simp [supp, h1, supp] at hh ⊢; exact hh)

theorem supp_le_two (w : List Nat) (h : wt w ≤ 2) :
    supp w = [] ∨ supp w = [1] ∨ supp w = [2] ∨ supp w = [1,1] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change x + wt xs ≤ 2 at h
    by_cases hx : x = 0
    · subst x
      have hh : wt xs ≤ 2 := by omega
      simpa [supp] using ih hh
    · have hh : wt xs ≤ 1 := by omega
      have hh2 : x = 1 ∨ x = 2 := by omega
      rcases hh2 with hx1 | hx2
      · subst x
        rcases supp_le_one xs hh with he | he
        · right;left
          simp [supp] at he ⊢
          exact he
        · right;right;right
          simp [supp] at he ⊢
          exact he
      · subst x
        have hz : wt xs = 0 := by omega
        have he : supp xs = [] := by
          clear ih h hx hh
          induction xs with
          | nil => rfl
          | cons y ys it =>
            change y + wt ys = 0 at hz
            have hY : y=0 := by omega
            have ht : wt ys=0 := by omega
            subst y
            simpa [supp] using it ht
        right;right;left
        simp [supp] at he ⊢
        exact he

theorem exchange_distance (n k e t : Nat)
    (he : 2*n=4+3*k+e) (ht : t≤k)
    (h : 3*(k-t)+4 ≤ 2*(n-2*t)) (hn : 2*t≤n) :
    t≤e := by omega

theorem disjoint_tips_impossible (e d x y : Nat)
    (he : e≤2) (hx : 3≤x) (hy : 3≤y) :
    ¬ x+y+d ≤ e+3 := by omega

theorem adjacent_tips (e d x y : Nat)
    (he : e≤2) (hx : 3≤x) (hy : 3≤y)
    (hnot : ¬ (x=3 ∧ y=3)) (h : x+y+d ≤ e+5) :
    e=2 ∧ d=0 ∧ ((x=3 ∧ y=4) ∨ (x=4 ∧ y=3)) := by
  omega

theorem cannot_swap_degree_marking (a b : Nat) (h : a=3 ∧ b=4) :
    a≠b := by omega

theorem three_distinct_types_impossible (a b c : Bool)
    (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem pointed_excess_two_faces (m k : Nat) (h : k+6=2*m) :
    2*(m-1)-4=k := by omega

/- Exact low-order flip templates. A square vertex records the two diagonal
   choices. Product masks describe choices independently excluded by old
   exterior edges; a single forbidden product vertex is their shared diagonal. -/
def bitAt (m d : Nat) : Bool := (m / 2^d) % 2 == 1
def sqOK (a b : Fin 4) (collision : Option (Fin 4)) (x : Fin 4) : Bool :=
  bitAt a.val (x.val / 2) && bitAt b.val (x.val % 2) && decide (collision ≠ some x)
def squareEdge (x y : Fin 4) : Bool :=
  ((x.val / 2 == y.val / 2) && (x.val % 2 != y.val % 2)) ||
  ((x.val / 2 != y.val / 2) && (x.val % 2 == y.val % 2))
def okSquarePath (a b : Fin 4) (collision : Option (Fin 4)) (x y : Fin 4) : Bool :=
  x == y || squareEdge x y ||
  (List.finRange 4).any (fun u => sqOK a b collision u && squareEdge x u && squareEdge u y)
def opt4 : List (Option (Fin 4)) := none :: (List.finRange 4).map some
set_option maxHeartbeats 5000000 in
theorem quadrangle_product_check :
  ((List.finRange 4).all fun a => (List.finRange 4).all fun b =>
    opt4.all fun c => (List.finRange 4).all fun x =>
      (List.finRange 4).all fun y =>
        !(sqOK a b c x && sqOK a b c y) || okSquarePath a b c x y) = true := by decide

/- A pentagon fan v uses chords v and v-2, with chord i = {i,i+2}.
   The forbidden exterior mask lies in some fan, because exterior chords
   are noncrossing and can be completed to a triangulation. -/
def diag (v d : Fin 5) := (d.val == v.val) || (d.val == (v.val+3)%5)
def maskFits (m : Fin 32) (v : Fin 5) : Bool :=
  (List.finRange 5).all (fun d => !bitAt m.val d.val || diag v d)
def pentOK (m : Fin 32) (v : Fin 5) : Bool :=
  (List.finRange 5).all (fun d => !bitAt m.val d.val || !diag v d)
def pentEdge (v w : Fin 5) : Bool :=
  v != w && (List.finRange 5).any (fun d => diag v d && diag w d)
def pentPath (m : Fin 32) (v w : Fin 5) : Bool :=
  v == w || pentEdge v w ||
  (List.finRange 5).any (fun u => pentOK m u && pentEdge v u && pentEdge u w)
def blocked (m : Fin 32) : Nat :=
  ((List.finRange 5).filter fun d => bitAt m.val d.val).length
def fans (m : Fin 32) : Nat :=
  ((List.finRange 5).filter (pentOK m)).length
set_option maxHeartbeats 5000000 in
theorem pentagon_path_check :
  ((List.finRange 32).all fun m =>
    !(List.finRange 5).any (maskFits m) ||
    (List.finRange 5).all fun v => (List.finRange 5).all fun w =>
      !(pentOK m v && pentOK m w) || pentPath m v w) = true := by decide
set_option maxHeartbeats 5000000 in
theorem pentagon_count_check :
  ((List.finRange 32).all fun m =>
    !(List.finRange 5).any (maskFits m) ||
    ((blocked m == 0 && fans m == 5) ||
     (blocked m == 1 && fans m == 3) ||
     (blocked m == 2 && fans m == 2))) = true := by decide

#print axioms last_nonempty
#print axioms path_credit
#print axioms cycle_bound
#print axioms cycle_obstructed
#print axioms sphere_parameters
#print axioms largest_independent_size
#print axioms strict_nonham_threshold
#print axioms face_slack
#print axioms supp_le_one
#print axioms supp_le_two
#print axioms exchange_distance
#print axioms disjoint_tips_impossible
#print axioms adjacent_tips
#print axioms cannot_swap_degree_marking
#print axioms three_distinct_types_impossible
#print axioms pointed_excess_two_faces
#print axioms quadrangle_product_check
#print axioms pentagon_path_check
#print axioms pentagon_count_check
end A007030
