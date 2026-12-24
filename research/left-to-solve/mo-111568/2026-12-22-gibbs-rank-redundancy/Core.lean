import Lean

namespace GibbsRank

def alt : List Nat → Int
  | [] => 0
  | x :: xs => (x : Int) - alt xs

def desc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => y ≤ x ∧ desc (y :: xs)

theorem alt_bounds (x : Nat) (xs : List Nat) (h : desc (x :: xs)) :
    0 ≤ alt (x :: xs) ∧ alt (x :: xs) ≤ (x : Int) := by
  induction xs generalizing x with
  | nil => simp [alt]
  | cons y ys ih =>
    change y ≤ x ∧ desc (y :: ys) at h
    obtain ⟨hxy, hy⟩ := h
    obtain ⟨hl, hu⟩ := ih y hy
    change 0 ≤ (x : Int) - alt (y::ys) ∧ (x : Int) - alt (y::ys) ≤ (x : Int)
    omega

theorem alt_nil_range (xs : List Nat) (h : desc xs) : 0 ≤ alt xs := by
  cases xs with
  | nil => simp [alt]
  | cons x xs => exact (alt_bounds x xs h).1

theorem card_bound (xs : List Nat) (c : Nat) (h : ∀ x ∈ xs, x ≤ c) :
    xs.sum ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ z ∈ xs, z ≤ c := fun z hz => h z (by simp [hz])
    specialize ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem total_ge_card (xs : List Nat) (c : Nat) (h : ∀ x ∈ xs, c ≤ x) :
    c * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ z ∈ xs, c ≤ z := fun z hz => h z (by simp [hz])
    specialize ih hxs
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem adjacent_block_bound (a b : List Nat) (hlen : b.length ≤ a.length)
    (h : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) : b.sum ≤ a.sum := by
  induction b generalizing a with
  | nil => simp
  | cons y ys ih =>
    cases a with
    | nil => simp at hlen
    | cons x xs =>
      have hxy := h x (by simp) y (by simp)
      have hsub : ∀ u ∈ xs, ∀ v ∈ ys, v ≤ u :=
        fun u hu v hv => h u (by simp [hu]) v (by simp [hv])
      have hi := ih xs (by simp at hlen; exact hlen) hsub
      simp only [List.sum_cons]
      omega

def zeros : List Nat → Nat
  | [] => 0
  | x :: [] => x
  | x :: _ :: xs => x + zeros xs

def ones : List Nat → Nat
  | [] => 0
  | [_] => 0
  | _ :: y :: xs => y + ones xs

theorem split_sum (xs : List Nat) : zeros xs + ones xs = xs.sum := by
  match xs with
  | [] => rfl
  | [_] => simp [zeros, ones]
  | x :: y :: xs =>
    have hi := split_sum xs
    simp only [zeros, ones, List.sum_cons]
    omega

theorem alt_split (xs : List Nat) : alt xs = (zeros xs : Int) - (ones xs : Int) := by
  match xs with
  | [] => rfl
  | [_] => simp [alt, zeros, ones]
  | x :: y :: xs =>
    have hi := alt_split xs
    simp only [zeros, ones, alt, Int.natCast_add]
    omega

theorem bit_pair_bound (x : Nat) (xs : List Nat) (h : desc (x :: xs)) :
    2 * ones (x::xs) ≤ (x::xs).sum ∧
    (x::xs).sum ≤ 2 * ones (x::xs) + x := by
  have hb := alt_bounds x xs h
  have hs := split_sum (x::xs)
  rw [alt_split] at hb
  omega

theorem tail_entry_bound (pre : List Nat) (p total : Nat)
    (hi : ∀ x ∈ pre, p ≤ x) (h : pre.sum ≤ total) : p * pre.length ≤ total :=
  Nat.le_trans (total_ge_card pre p hi) h

theorem two_swap (p q x y : Nat) (hp : q ≤ p) (hx : y ≤ x) :
    p*y + q*x ≤ p*x + q*y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hx
  simp only [Nat.add_mul, Nat.mul_add]
  omega

def w (a b : Bool) (t s : Nat) : Nat := if a && b then t else s

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false::·)) ++ ((words n).map (true::·))

def walkWeight : List Bool → Bool → Bool → Nat → Nat → Nat
  | [], a, b, t, s => w a b t s
  | x::xs, a, b, t, s => w a x t s * walkWeight xs x b t s

def transition : Nat → Bool → Bool → Nat → Nat → Nat
  | 0, a, b, t, s => w a b t s
  | n+1, a, b, t, s =>
    w a false t s * transition n false b t s +
    w a true t s * transition n true b t s

theorem sum_mul_map (a : Nat) (xs : List Nat) :
    (xs.map (fun x => a*x)).sum = a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem walk_recurrence (n : Nat) (a b : Bool) (t s : Nat) :
    ((words n).map (fun x => walkWeight x a b t s)).sum =
    transition n a b t s := by
  induction n generalizing a b with
  | zero => simp [words, walkWeight, transition]
  | succ n ih =>
    simp only [words, List.map_append, List.map_map]
    rw [List.sum_append, transition, ← ih false b, ← ih true b,
      ← sum_mul_map, ← sum_mul_map]
    simp only [List.map_map]
    rfl

theorem words_card (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

def traceRing (n t s : Nat) : Nat :=
  transition n false false t s + transition n true true t s

theorem ring_exact (n t s : Nat) : traceRing n t s =
    ((words n).map (fun x => walkWeight x false false t s)).sum +
    ((words n).map (fun x => walkWeight x true true t s)).sum := by
  rw [walk_recurrence, walk_recurrence]
  rfl

theorem ring_1 (t s : Nat) : traceRing 0 t s = s + t := rfl
theorem ring_3_fixture : traceRing 2 1 2 = 45 := by decide
theorem ring_4_fixture : traceRing 3 1 2 = 161 := by decide

end GibbsRank

#print axioms GibbsRank.alt_bounds
#print axioms GibbsRank.alt_nil_range
#print axioms GibbsRank.card_bound
#print axioms GibbsRank.total_ge_card
#print axioms GibbsRank.adjacent_block_bound
#print axioms GibbsRank.split_sum
#print axioms GibbsRank.alt_split
#print axioms GibbsRank.bit_pair_bound
#print axioms GibbsRank.tail_entry_bound
#print axioms GibbsRank.two_swap
#print axioms GibbsRank.sum_mul_map
#print axioms GibbsRank.walk_recurrence
#print axioms GibbsRank.words_card
#print axioms GibbsRank.ring_exact
#print axioms GibbsRank.ring_1
#print axioms GibbsRank.ring_3_fixture
#print axioms GibbsRank.ring_4_fixture
