import Init

/-! Finite, exact ingredients of the MO 116884 degree/edge argument.
The limiting probability theorem lives in PROOF.md, not in this file. -/

namespace BipExtreme

def Grid (A B : Type) := A → B → Bool

/-- Crossing, left strips, right strips, and the unexposed rectangle. -/
structure Rectangles (A₁ A₀ B₁ B₀ : Type) where
  cross : Grid A₁ B₁
  left : Grid A₁ B₀
  right : Grid A₀ B₁
  unseen : Grid A₀ B₀

def split {A₁ A₀ B₁ B₀ : Type} (g : Grid (A₁ ⊕ A₀) (B₁ ⊕ B₀)) :
    Rectangles A₁ A₀ B₁ B₀ where
  cross a b := g (.inl a) (.inl b)
  left a b := g (.inl a) (.inr b)
  right a b := g (.inr a) (.inl b)
  unseen a b := g (.inr a) (.inr b)

def join {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀) :
    Grid (A₁ ⊕ A₀) (B₁ ⊕ B₀)
  | .inl a, .inl b => r.cross a b
  | .inl a, .inr b => r.left a b
  | .inr a, .inl b => r.right a b
  | .inr a, .inr b => r.unseen a b

theorem split_join {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀) :
    split (join r) = r := by
  cases r
  rfl

theorem join_split {A₁ A₀ B₁ B₀ : Type} (g : Grid (A₁ ⊕ A₀) (B₁ ⊕ B₀)) :
    join (split g) = g := by
  funext a b
  cases a <;> cases b <;> rfl

theorem split_injective {A₁ A₀ B₁ B₀ : Type} :
    Function.Injective (@split A₁ A₀ B₁ B₀) := by
  intro g h hsame
  have hh := congrArg join hsame
  simpa only [join_split] using hh

def degree {B : Type} (xs : List B) (f : B → Bool) : Nat := xs.countP f

def edgeCount {A B : Type} (xs : List A) (ys : List B) (g : Grid A B) : Nat :=
  (xs.map (fun a => degree ys (g a))).sum

theorem count_map {A B : Type} (xs : List A) (f : A → B) (p : B → Bool) :
    degree (xs.map f) p = degree xs (fun x => p (f x)) := by
  simp [degree, Function.comp_def]

theorem degree_left {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀)
    (a : A₁) (bs : List B₁) (b0s : List B₀) :
    degree (bs.map Sum.inl ++ b0s.map Sum.inr) (join r (.inl a)) =
    degree bs (r.cross a) + degree b0s (r.left a) := by
  rw [show ∀ {B : Type} (xs ys : List B) (f : B → Bool),
      degree (xs ++ ys) f = degree xs f + degree ys f from
      fun _ _ _ => List.countP_append]
  rw [count_map, count_map]
  rfl

theorem degree_right {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀)
    (b : B₁) (as : List A₁) (a0s : List A₀) :
    degree (as.map Sum.inl ++ a0s.map Sum.inr) (fun a => join r a (.inl b)) =
    degree as (fun a => r.cross a b) + degree a0s (fun a => r.right a b) := by
  rw [show ∀ {A : Type} (xs ys : List A) (f : A → Bool),
      degree (xs ++ ys) f = degree xs f + degree ys f from
      fun _ _ _ => List.countP_append]
  rw [count_map, count_map]
  rfl

theorem degree_unselected_left {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀)
    (a : A₀) (bs : List B₁) (b0s : List B₀) :
    degree (bs.map Sum.inl ++ b0s.map Sum.inr) (join r (.inr a)) =
    degree bs (r.right a) + degree b0s (r.unseen a) := by
  rw [show ∀ {B : Type} (xs ys : List B) (f : B → Bool),
      degree (xs ++ ys) f = degree xs f + degree ys f from
      fun _ _ _ => List.countP_append]
  rw [count_map, count_map]
  rfl

theorem sum_map_add {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem edge_split {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀)
    (as : List A₁) (a0s : List A₀) (bs : List B₁) (b0s : List B₀) :
    edgeCount (as.map Sum.inl ++ a0s.map Sum.inr) (bs.map Sum.inl ++ b0s.map Sum.inr)
      (join r) =
    edgeCount as bs r.cross + edgeCount as b0s r.left + edgeCount a0s bs r.right +
      edgeCount a0s b0s r.unseen := by
  simp only [edgeCount, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    degree_left, degree_unselected_left, sum_map_add]
  omega

/-- The tested predicates of the selected vertices don't use any unseen edge. -/
theorem replace_unseen {A₁ A₀ B₁ B₀ : Type} (r : Rectangles A₁ A₀ B₁ B₀)
    (u : Grid A₀ B₀) (as : List A₁) (a0s : List A₀) (bs : List B₁) (b0s : List B₀) :
    (∀ a : A₁, degree (bs.map Sum.inl ++ b0s.map Sum.inr) (join {r with unseen := u} (.inl a)) =
      degree (bs.map Sum.inl ++ b0s.map Sum.inr) (join r (.inl a))) ∧
    (∀ b : B₁, degree (as.map Sum.inl ++ a0s.map Sum.inr)
        (fun a => join {r with unseen := u} a (.inl b)) =
      degree (as.map Sum.inl ++ a0s.map Sum.inr) (fun a => join r a (.inl b))) := by
  constructor
  · intro a
    simp only [degree_left]
  · intro b
    simp only [degree_right]

theorem exposure_sizes (a u b v : Nat) :
    (a + u) * (b + v) = a * b + a * v + u * b + u * v := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

theorem exposure_at_most (a u b v : Nat) :
    a * b + a * v + u * b ≤ a * (b + v) + b * (a + u) := by
  simp only [Nat.mul_add]
  rw [Nat.mul_comm b a, Nat.mul_comm b u]
  omega

/-- Fixed-budget crossing shifts are sandwiched by zero shift and the largest shift. -/
theorem threshold_sandwich (k c h l d : Nat) (hc : c ≤ d) :
    (h ≤ k → h ≤ c+k) ∧ (h ≤ c+k → h ≤ d+k) ∧
    (d+k ≤ l → c+k ≤ l) ∧ (c+k ≤ l → k ≤ l) := by omega

theorem signs_disjoint (h l k : Nat) (hlt : l < h) :
    ¬ (h ≤ k ∧ k ≤ l) := by omega

def pairs {A B : Type} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap (fun a => ys.map (fun b => (a,b)))

theorem length_pairs {A B : Type} (xs : List A) (ys : List B) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

theorem filter_pairs {A B : Type} (xs : List A) (ys : List B) (p : A → Bool) (q : B → Bool) :
    (pairs xs ys).filter (fun z => p z.1 && q z.2) =
    pairs (xs.filter p) (ys.filter q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold pairs at *
    cases h : p a <;>
      simp [h, List.filter_append, List.filter_map, ih, Function.comp_def]

theorem exact_product_count {A B : Type} (xs : List A) (ys : List B) (p : A → Bool) (q : B → Bool) :
    ((pairs xs ys).filter (fun z => p z.1 && q z.2)).length =
      (xs.filter p).length * (ys.filter q).length := by
  rw [filter_pairs, length_pairs]

theorem weight_exponents (w i j k l : Nat) :
    w^(i+j+k+l) = w^i * w^j * w^k * w^l := by simp only [Nat.pow_add]

theorem cut_edges (a u b v : Nat) :
    (a + u) * (b + v) = (a*b + u*v) + (a*v + u*b) := by
  rw [exposure_sizes]
  omega

/-- Counting independent edge assignments before and after a forced empty cut. -/
theorem cut_completions (a u b v : Nat) :
    2^((a+u)*(b+v)) = 2^(a*b+u*v) * 2^(a*v+u*b) := by
  rw [cut_edges, Nat.pow_add]

theorem coloring_weight_correct (t : Nat) :
    2 ^ (t + 1) = 2 * 2^t := by rw [Nat.pow_succ, Nat.mul_comm]

theorem sum_mul_left {A : Type} (xs : List A) (f : A → Nat) (n : Nat) :
    (xs.map (fun a => n * f a)).sum = n * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem weighted_pairs {A B : Type} (xs : List A) (ys : List B) (f : A → Nat) (g : B → Nat) :
    ((pairs xs ys).map (fun z => f z.1 * g z.2)).sum =
    (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    simp only [pairs, List.flatMap_cons, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, sum_mul_left, ih, List.map_cons, List.sum_cons, Nat.add_mul] at *

theorem weighted_filtered_pairs {A B : Type} (xs : List A) (ys : List B) (f : A → Nat)
    (g : B → Nat) (p : A → Bool) (q : B → Bool) :
    (((pairs xs ys).filter (fun z => p z.1 && q z.2)).map
      (fun z => f z.1 * g z.2)).sum =
    ((xs.filter p).map f).sum * ((ys.filter q).map g).sum := by
  rw [filter_pairs, weighted_pairs]

def frequency (xs : List Nat) (k : Nat) : Nat :=
  (xs.filter (fun x => x == k)).length

private theorem filter_shift (xs : List Nat) (x k : Nat) :
    (xs.filter (fun y => x+y == k)).length =
    if x ≤ k then frequency xs (k-x) else 0 := by
  unfold frequency
  split
  · rename_i h
    have hs : ∀ y : Nat, (x+y == k) = (y == k-x) := by
      intro y
      by_cases hxy : x+y=k
      · have hy : y = k-x := by omega
        have h1 : (x+y == k) = true := by simpa only [beq_iff_eq] using hxy
        have h2 : (y == k-x) = true := by simpa only [beq_iff_eq] using hy
        rw [h1,h2]
      · have hy : y ≠ k-x := by omega
        have h1 : (x+y == k) = false := by simpa only [beq_eq_false_iff_ne] using hxy
        have h2 : (y == k-x) = false := by simpa only [beq_eq_false_iff_ne] using hy
        rw [h1,h2]
    simp [hs]
  · rename_i h
    have hs : ∀ y : Nat, (x+y == k) = false := by
      intro y
      have hneq : x+y ≠ k := by omega
      simp [hneq]
    simp [hs]

theorem coefficient_count (xs ys : List Nat) (k : Nat) :
    ((pairs xs ys).filter (fun z => z.1 + z.2 == k)).length =
    (xs.map (fun x => if x ≤ k then frequency ys (k-x) else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
      List.length_map, List.map_cons, List.sum_cons, Function.comp_def, filter_shift, ih] at *

theorem selected_ignores_unseen {A B : Type} (xs : List A) (ys : List B) (f : A → Nat)
    (g : B → Nat) (p : A → Bool) :
    (((pairs xs ys).filter (fun z => p z.1)).map
      (fun z => f z.1 * g z.2)).sum =
    ((xs.filter p).map f).sum * (ys.map g).sum := by
  have h := weighted_filtered_pairs xs ys f g p (fun _ => true)
  have hy : ys.filter (fun _ => true) = ys := by
    simp
  rw [hy] at h
  simpa using h

/-- After clearing denominators, forgetting an ordered cut cannot raise the
    disconnected mass when the latter received at least as much multiplicity. -/
theorem forget_disconnect (c d d' : Nat) (h : 2*d ≤ d') :
    d * (2*c + d') ≤ d' * (c+d) := by
  have h' := Nat.mul_le_mul_left c h
  simp only [Nat.mul_add] at *
  have hd : d * (2*c) = c * (2*d) := by
    rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc, Nat.mul_comm d c,
      ← Nat.mul_assoc, Nat.mul_comm 2 c, Nat.mul_assoc]
  rw [Nat.mul_comm d d', hd, Nat.mul_comm d' c]
  omega

end BipExtreme

#print axioms BipExtreme.split_join
#print axioms BipExtreme.join_split
#print axioms BipExtreme.split_injective
#print axioms BipExtreme.count_map
#print axioms BipExtreme.degree_left
#print axioms BipExtreme.degree_right
#print axioms BipExtreme.degree_unselected_left
#print axioms BipExtreme.sum_map_add
#print axioms BipExtreme.edge_split
#print axioms BipExtreme.replace_unseen
#print axioms BipExtreme.exposure_sizes
#print axioms BipExtreme.exposure_at_most
#print axioms BipExtreme.threshold_sandwich
#print axioms BipExtreme.signs_disjoint
#print axioms BipExtreme.length_pairs
#print axioms BipExtreme.filter_pairs
#print axioms BipExtreme.exact_product_count
#print axioms BipExtreme.weight_exponents
#print axioms BipExtreme.cut_edges
#print axioms BipExtreme.cut_completions
#print axioms BipExtreme.coloring_weight_correct

#print axioms BipExtreme.sum_mul_left
#print axioms BipExtreme.weighted_pairs
#print axioms BipExtreme.weighted_filtered_pairs
#print axioms BipExtreme.coefficient_count
#print axioms BipExtreme.selected_ignores_unseen
#print axioms BipExtreme.forget_disconnect
