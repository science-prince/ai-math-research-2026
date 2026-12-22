import Std
namespace TwinBouquet

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)
theorem edge_symm (u v : Nat) : edge u v = edge v u := by
  simp [edge, Nat.min_comm, Nat.max_comm]

def fromEdges (v : Nat) : List Nat → List Edge
| [] => []
| u :: us => edge v u :: fromEdges u us

def pathEdges : List Nat → List Edge
| [] => []
| v :: vs => fromEdges v vs

def right (n : Nat) := 2*n+2

def tails : Nat → List Nat × List Nat
| 0 => ([0], [1,3,0])
| n+1 =>
  let t := tails n
  (right n :: t.2, (right n+1) :: (right (n+1)+1) :: right n :: t.1)

def cross (a b : Nat) : List Edge :=
  [edge a b, edge a (b+1), edge (a+1) b, edge (a+1) (b+1)]

def lineEdges : Nat → List Edge
| 0 => cross 0 2
| n+1 => lineEdges n ++ cross (right n) (right (n+1))

theorem tail_bounds (n : Nat) :
    (∀ x ∈ (tails n).1, x ≤ right n + 1) ∧
    (∀ x ∈ (tails n).2, x ≤ right n + 1) := by
  induction n with
  | zero => simp [tails, right]
  | succ n ih =>
    simp only [tails, List.mem_cons]
    unfold right at *
    constructor
    · intro x hx
      rcases hx with rfl | hin
      · omega
      · have hb := ih.2 x hin
        omega
    · intro x hx
      rcases hx with rfl | rfl | rfl | hin
      · omega
      · omega
      · omega
      · have hb := ih.1 x hin
        omega

theorem tail_shape (n : Nat) :
    (right n :: (tails n).1).Nodup ∧
    (right n :: (tails n).2).Nodup ∧
    right n + 1 ∉ (tails n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have bound := tail_bounds n
    have f₁ (x : Nat) (hx : right n + 1 < x) : x ∉ (tails n).1 := by
      intro h
      exact Nat.not_lt_of_ge (bound.1 x h) hx
    have f₂ (x : Nat) (hx : right n + 1 < x) : x ∉ (tails n).2 := by
      intro h
      exact Nat.not_lt_of_ge (bound.2 x h) hx
    have a : right n + 1 < right (n+1) := by simp [right] <;> omega
    have b : right n + 1 < right (n+1)+1 := by omega
    have c : right n + 1 ≠ right n := by omega
    simp only [tails, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨⟨by omega, f₂ _ a⟩, List.nodup_cons.mp ih.2.1⟩, ?_, ⟨by omega, f₂ _ b⟩⟩
    refine ⟨⟨by omega, by omega, by omega, f₁ _ a⟩, ?_⟩
    exact ⟨⟨by omega, by omega, ih.2.2⟩, ⟨⟨by omega, f₁ _ b⟩, List.nodup_cons.mp ih.1⟩⟩

theorem tail_parity (n : Nat) :
    (n % 2 = 0 → 1 ∉ (tails n).1) ∧
    (n % 2 = 1 → 1 ∉ (tails n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a : 1 ≠ right n := by simp [right] <;> omega
    have b : 1 ≠ right n + 1 := by simp [right] <;> omega
    have c : 1 ≠ right (n+1)+1 := by simp [right] <;> omega
    simp only [tails, List.mem_cons, not_or]
    constructor
    · intro h
      exact ⟨a, ih.2 (by omega)⟩
    · intro h
      exact ⟨b, c, a, ih.1 (by omega)⟩

theorem line_load (n : Nat) (e : Edge) :
    (fromEdges (right n) (tails n).1).count e +
    (fromEdges (right n) (tails n).2).count e = (lineEdges n).count e := by
  induction n with
  | zero =>
    change (fromEdges 2 [0]).count e + (fromEdges 2 [1,3,0]).count e =
      (cross 0 2).count e
    simp only [fromEdges, cross, edge_symm 2 0, edge_symm 2 1, edge_symm 3 0]
    simp only [List.count_cons, List.count_nil, Nat.zero_add, Nat.reduceAdd]
    omega
  | succ n ih =>
    simp only [tails, fromEdges, lineEdges, List.count_append, cross,
      List.count_cons, List.count_nil]
    rw [edge_symm (right (n+1)) (right n),
      edge_symm (right (n+1)) (right n + 1),
      edge_symm (right (n+1) + 1) (right n)]
    omega

def oddLight (n : Nat) := right n :: (tails n).1
def oddHeavy (n : Nat) := [right n, 0, right n+1, 1]
def oddThird (n : Nat) := 1 :: right n :: (tails n).2

theorem odd_petal (n : Nat) (h : n % 2 = 1) (e : Edge) :
    (oddLight n).Nodup ∧ (oddHeavy n).Nodup ∧ (oddThird n).Nodup ∧
    right n+1 ∉ oddLight n ∧
    (pathEdges (oddLight n)).count e + (pathEdges (oddHeavy n)).count e +
      (pathEdges (oddThird n)).count e = (lineEdges n ++ cross 0 (right n)).count e := by
  have r1 : 1 < right n := by simp [right] <;> omega
  have s := tail_shape n
  have h₁ : 1 ∉ (tails n).2 := (tail_parity n).2 h
  refine ⟨s.1, ?_, ?_, ?_, ?_⟩
  · simp only [oddHeavy, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    omega
  · simp only [oddThird, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, h₁⟩, List.nodup_cons.mp s.2.1⟩
  · simp only [oddLight, List.mem_cons, not_or]
    exact ⟨by omega, s.2.2⟩
  · simp only [oddLight, oddHeavy, oddThird, pathEdges, fromEdges, cross,
      List.count_append, List.count_cons, List.count_nil, Nat.zero_add]
    rw [edge_symm (right n) 0, edge_symm 0 (right n+1), edge_symm (right n+1) 1]
    rw [edge_symm (right n+1) 0]
    have hl := line_load n e
    omega

#print axioms tail_bounds
#print axioms tail_shape
#print axioms tail_parity
#print axioms line_load
#print axioms odd_petal


def splice (r : Nat) (l h : List Nat) := l.reverse ++ r :: h

theorem splice_edges (r : Nat) (l h : List Nat) :
    pathEdges (splice r l h) = (fromEdges r l).reverse ++ fromEdges r h := by
  induction l generalizing r h with
  | nil => simp [splice, pathEdges, fromEdges]
  | cons x xs ih =>
    have hs : splice r (x::xs) h = splice x xs (r::h) := by
      simp [splice, List.reverse_cons, List.append_assoc]
    rw [hs, ih]
    simp [fromEdges, List.append_assoc, edge_symm r x]

def Fit (r b : Nat) (l h : List Nat) : Prop :=
  (r :: l).Nodup ∧ (r :: h).Nodup ∧ b ∉ l ∧
  ∀ x ∈ l, ∀ y ∈ h, x = y → x = b

theorem splice_simple (r b : Nat) (l h : List Nat) (F : Fit r b l h) :
    (splice r l h).Nodup := by
  obtain ⟨hl, hh, hb, hf⟩ := F
  rw [splice, List.nodup_append]
  refine ⟨?_, hh, ?_⟩
  · have hx := (List.nodup_cons.mp hl).2
    change List.Pairwise (fun a b : Nat => a ≠ b) l.reverse
    rw [List.pairwise_reverse]
    exact hx.imp (fun h e => h e.symm)
  · intro x hx y hy he
    rw [List.mem_reverse] at hx
    rcases List.mem_cons.mp hy with hroot | htail
    · exact (List.nodup_cons.mp hl).1 ((he.trans hroot) ▸ hx)
    · exact hb ((hf x hx y htail he) ▸ hx)

def load (e : Edge) (p : List (List Nat)) := (p.flatMap pathEdges).count e

theorem load_cons (e : Edge) (p : List Nat) (ps : List (List Nat)) :
    load e (p :: ps) = (pathEdges p).count e + load e ps := by
  simp [load, List.flatMap_cons, List.count_append]

theorem load_append (e : Edge) (x y : List (List Nat)) :
    load e (x ++ y) = load e x + load e y := by
  simp [load, List.flatMap_append, List.count_append]

def fitLists (r b : Nat) : List (List Nat) → List (List Nat) → Prop
| [], [] => True
| x::xs, y::ys => Fit r b x y ∧ fitLists r b xs ys
| _, _ => False

def merge (r : Nat) : List (List Nat) → List (List Nat) → List (List Nat)
| x::xs, y::ys => splice r x y :: merge r xs ys
| _, _ => []

theorem merge_all (r b : Nat) (x y : List (List Nat)) (h : fitLists r b x y) :
    (merge r x y).length = x.length ∧ x.length = y.length ∧
    ∀ z ∈ merge r x y, z.Nodup := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [merge]
    | cons a as => exact False.elim h
  | cons a as ih =>
    cases y with
    | nil => exact False.elim h
    | cons c cs =>
      obtain ⟨h₁,h₂⟩ := h
      obtain ⟨k₁,k₂,k₃⟩ := ih cs h₂
      refine ⟨by simp [merge, k₁], by simp [k₂], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with hs | ht
      · exact hs.symm ▸ splice_simple r b a c h₁
      · exact k₃ z ht

theorem merge_load (r : Nat) (x y : List (List Nat)) (h : x.length = y.length) (e : Edge) :
    load e (merge r x y) = load e (x.map (fun l => r :: l)) + load e (y.map (fun l => r :: l)) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [merge, load]
  | cons a as ih =>
    cases y with
    | nil => simp at h
    | cons c cs =>
      have hh : as.length = cs.length := by simpa using h
      simp only [merge, load_cons, List.map_cons]
      rw [splice_edges, List.count_append, List.count_reverse, ih cs hh]
      change (fromEdges r a).count e + (fromEdges r c).count e +
        (load e (as.map (fun l => r::l)) + load e (cs.map (fun l => r::l))) =
        (fromEdges r a).count e + load e (as.map (fun l => r::l)) +
          ((fromEdges r c).count e + load e (cs.map (fun l => r::l)))
      omega

def twist {α : Type} : List α → List α
| [] => []
| a::as => as ++ [a]

theorem twist_load (r : Nat) (y : List (List Nat)) (e : Edge) :
    load e ((twist y).map (fun l => r :: l)) = load e (y.map (fun l => r :: l)) := by
  cases y with
  | nil => rfl
  | cons a as =>
    simp only [twist, List.map_append, List.map_cons, List.map_nil, load_append, load_cons]
    have h0 : load e [] = 0 := rfl
    omega

theorem bouquet_assembly (r b : Nat) (x y z : List (List Nat))
    (F : fitLists r b x (twist y)) (hz : z.length = x.length)
    (hs : ∀ p ∈ z, p.Nodup) :
    ∃ decomposition : List (List Nat),
      decomposition.length = 2*x.length ∧
      (∀ p ∈ decomposition, p.Nodup) ∧
      ∀ e : Edge, load e decomposition =
        load e (x.map (fun l => r :: l)) + load e (y.map (fun l => r :: l)) + load e z := by
  let D := merge r x (twist y)
  have ⟨hD,hxy,hN⟩ := merge_all r b x (twist y) F
  refine ⟨D ++ z, ?_, ?_, ?_⟩
  · simp only [List.length_append, D, hD, hz]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hN p h
    · exact hs p h
  · intro e
    rw [load_append, merge_load r x (twist y) hxy, twist_load]

#print axioms splice_edges
#print axioms splice_simple
#print axioms merge_all
#print axioms merge_load
#print axioms twist_load
#print axioms bouquet_assembly


def idx (n : Nat) (b : Bool) := 2*n + b.toNat

def rail (sw : Bool) : Nat → Bool → List Nat
| 0, b => [idx 0 b]
| n+1, b => idx (n+1) b :: rail sw n (xor b sw)

theorem rail_shape (s : Bool) (n : Nat) (b : Bool) :
    (rail s n b).length = n+1 ∧
    (rail s n b).Nodup ∧
    (∀ x ∈ rail s n b, x ≤ 2*n+1) := by
  induction n generalizing b with
  | zero => cases b <;> simp [rail, idx, Bool.toNat]
  | succ n ih =>
    obtain ⟨len, nd, hb⟩ := ih (xor b s)
    refine ⟨by simp [rail, len], ?_, ?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_, nd⟩
      intro hx
      have bb := hb _ hx
      simp only [idx] at bb
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        cases b <;> simp [idx, Bool.toNat] <;> omega
      · have bb := hb _ h
        omega

theorem rail_disjoint (s : Bool) (n : Nat) (b : Bool) :
    ∀ x ∈ rail s n b, ∀ y ∈ rail s n (!b), x ≠ y := by
  induction n generalizing b with
  | zero => cases b <;> simp [rail,idx,Bool.toNat]
  | succ n ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx <;>
      rcases List.mem_cons.mp hy with rfl | hy
    · cases b <;> simp [idx, Bool.toNat] <;> omega
    · have hy' := (rail_shape s n (xor (!b) s)).2.2 _ hy
      unfold idx
      omega
    · have hx' := (rail_shape s n (xor b s)).2.2 _ hx
      unfold idx
      omega
    · have he : xor (!b) s = !(xor b s) := by cases b <;> cases s <;> decide
      rw [he] at hy
      exact ih (xor b s) _ hx _ hy

theorem rail_last (s : Bool) (n : Nat) (b : Bool) :
    (rail s n b).getLast? =
      some (idx 0 (xor b (s && decide (n % 2 = 1)))) := by
  induction n generalizing b with
  | zero => cases b <;> simp [rail,idx]
  | succ n ih =>
    simp only [rail, List.getLast?_cons, ih, Option.getD_some, Option.some.injEq]
    have ha : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases ha with ha | ha
    · have hb : (n + 1) % 2 = 1 := by omega
      cases b <;> cases s <;> simp [ha, hb]
    · have hb : (n + 1) % 2 = 0 := by omega
      cases b <;> cases s <;> simp [ha, hb]

theorem rail_head (s : Bool) (n : Nat) (b : Bool) : (rail s n b).head? = some (idx n b) := by
  cases n <;> rfl

def link (sw : Bool) (n : Nat) : List Edge :=
  [edge (idx (n+1) false) (idx n sw), edge (idx (n+1) true) (idx n (!sw))]

def railEdges (sw : Bool) : Nat → List Edge
| 0 => []
| n+1 => railEdges sw n ++ link sw n

theorem rails_load (s : Bool) (n : Nat) (e : Edge) :
    (pathEdges (rail s n false)).count e + (pathEdges (rail s n true)).count e =
      (railEdges s n).count e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one (b : Bool) : pathEdges (rail s (n+1) b) =
        edge (idx (n+1) b) (idx n (xor b s)) :: pathEdges (rail s n (xor b s)) := by
      rw [rail]
      cases n <;> rfl
    rw [one false, one true]
    cases s <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      railEdges, link, List.count_append, List.count_cons, List.count_nil] at * <;> omega

def everyLink : Nat → List Edge
| 0 => []
| n+1 => everyLink n ++ cross (2*n) (2*(n+1))

theorem all_rail_links (n : Nat) (e : Edge) :
    (railEdges false n).count e + (railEdges true n).count e = (everyLink n).count e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [railEdges, everyLink, link, cross, List.count_append, List.count_cons,
      List.count_nil, Bool.not_false, Bool.not_true, idx, Bool.toNat, Bool.cond_true, Bool.cond_false, Nat.add_zero]
    rw [edge_symm (2*(n+1)) (2*n), edge_symm (2*(n+1)+1) (2*n+1),
      edge_symm (2*(n+1)) (2*n+1), edge_symm (2*(n+1)+1) (2*n)]
    omega

theorem path_join_edges (p q : List Nat) (u v : Nat)
    (hp : p.getLast? = some u) (hq : q.head? = some v) :
    pathEdges (p ++ q) = pathEdges p ++ edge u v :: pathEdges q := by
  induction p with
  | nil => simp at hp
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases q with
      | nil => simp at hq
      | cons a as =>
        simp at hp hq
        subst u
        subst v
        rfl
    | cons a as =>
      have hp' : (a :: as).getLast? = some u := by simpa using hp
      have he := ih hp'
      change edge x a :: pathEdges ((a :: as) ++ q) =
        (edge x a :: pathEdges (a :: as)) ++ edge u v :: pathEdges q
      rw [he]
      rfl

theorem path_reverse_load (p : List Nat) (e : Edge) :
    (pathEdges p.reverse).count e = (pathEdges p).count e := by
  cases p with
  | nil => rfl
  | cons a as =>
    have h := splice_edges a as []
    simp only [splice, fromEdges, List.append_nil] at h
    rw [List.reverse_cons]
    change (pathEdges (as.reverse ++ [a])).count e = (fromEdges a as).count e
    change pathEdges (as.reverse ++ [a]) = (fromEdges a as).reverse at h
    rw [h, List.count_reverse]

#print axioms rail_shape
#print axioms rail_disjoint
#print axioms rail_last
#print axioms rails_load
#print axioms all_rail_links
#print axioms path_join_edges
#print axioms path_reverse_load


theorem rail_pair (s : Bool) (n : Nat) :
    (rail s n false ++ rail s n true).Nodup := by
  rw [List.nodup_append]
  exact ⟨(rail_shape s n false).2.1, (rail_shape s n true).2.1, rail_disjoint s n false⟩

theorem rail_cons (s : Bool) (n : Nat) (b : Bool) :
    rail s n b = idx n b :: (rail s n b).tail := by
  cases n <;> rfl

def evenLight (n : Nat) := [1, idx n false, idx (n-1) true]
def evenHeavy (n : Nat) := (rail false n false ++ rail false n true).reverse
def evenThird (n : Nat) := (rail true n false).tail ++ rail true n true ++ [idx n false]

theorem even_petal (n : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) (e : Edge) :
    (evenLight n).Nodup ∧ (evenHeavy n).Nodup ∧ (evenThird n).Nodup ∧
    0 ∉ evenLight n ∧
    (pathEdges (evenLight n)).count e + (pathEdges (evenHeavy n)).count e +
      (pathEdges (evenThird n)).count e = (everyLink n ++ cross 0 (2*n)).count e := by
  let A := rail false n false
  let B := rail false n true
  let C := rail true n false
  let D := rail true n true
  let t := C.tail
  have cc : C = idx n false :: t := rail_cons true n false
  have tt : t = rail true (n-1) true := by
    cases n with
    | zero => omega
    | succ m => rfl
  have al : A.getLast? = some 0 := by simp [A, rail_last, idx, Bool.toNat]
  have bh : B.head? = some (idx n true) := rail_head false n true
  have dh : D.head? = some (idx n true) := rail_head true n true
  have dl : D.getLast? = some 0 := by simp [D, rail_last, ho, idx, Bool.toNat]
  have th : t.head? = some (idx (n-1) true) := by rw [tt]; exact rail_head true (n-1) true
  have hl : (n-1) % 2 = 0 := by omega
  have tl : t.getLast? = some 1 := by simp [tt, rail_last, hl, idx, Bool.toNat]
  have r₀ : idx n false = 2*n := rfl
  have r₁ : idx (n-1) true = 2*(n-1)+1 := rfl
  have es₁ := path_join_edges A B 0 (idx n true) al bh
  have es₂ := path_join_edges t D 1 (idx n true) tl dh
  have appendLast : (t ++ D).getLast? = some 0 := by simp [List.getLast?_append, dl]
  have es₃ := path_join_edges (t++D) [idx n false] 0 (idx n false) appendLast rfl
  have es₄ : pathEdges C = edge (idx n false) (idx (n-1) true) :: pathEdges t := by
    have es := path_join_edges [idx n false] t (idx n false) (idx (n-1) true) rfl th
    rw [cc]
    exact es
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evenLight, r₀, r₁, List.nodup_cons, List.mem_cons, not_or,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    omega
  · exact (List.reverse_perm (A ++ B)).nodup_iff.mpr (rail_pair false n)
  · have n₀ : (C++D).Nodup := rail_pair true n
    rw [cc, List.cons_append] at n₀
    have hp : ((t++D)++[idx n false]).Perm (idx n false :: (t++D)) :=
      List.perm_append_comm
    exact hp.nodup_iff.mpr n₀
  · simp only [evenLight, r₀, r₁, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  · change (pathEdges [1,idx n false,idx (n-1) true]).count e +
        (pathEdges (A ++ B).reverse).count e +
        (pathEdges (t ++ D ++ [idx n false])).count e = _
    rw [path_reverse_load, es₁, es₃, es₂]
    have ea := rails_load false n e
    change (pathEdges A).count e + (pathEdges B).count e = _ at ea
    have eb := rails_load true n e
    change (pathEdges C).count e + (pathEdges D).count e = _ at eb
    rw [es₄] at eb
    have hc := all_rail_links n e
    simp only [pathEdges, fromEdges, List.count_append, List.count_cons, List.count_nil, cross,
      Nat.zero_add, idx, Bool.toNat, Bool.cond_true, Bool.cond_false, Nat.add_zero] at *
    rw [edge_symm 1 (2*n), edge_symm 1 (2*n+1)]
    omega

theorem even_head (n : Nat) :
    (evenLight n).head? = some 1 ∧ (evenHeavy n).head? = some 1 := by
  constructor
  · rfl
  · simp [evenHeavy, List.head?_reverse, rail_last, idx, Bool.toNat]

#print axioms rail_pair
#print axioms even_petal
#print axioms even_head



def touch (x : Nat) (e : Edge) : Bool := (e.1 == x) || (e.2 == x)
def delta (x v : Nat) : Nat := if v == x then 1 else 0

theorem touch_edge (x a b : Nat) :
    (if touch x (edge a b) then 1 else 0) ≤ delta x a + delta x b := by
  rcases Nat.le_total a b with h | h
  · simp [touch, edge, Nat.min_eq_left h, Nat.max_eq_right h, delta]
    split <;> split <;> simp_all <;> omega
  · simp [touch, edge, Nat.min_eq_right h, Nat.max_eq_left h, delta]
    split <;> split <;> simp_all <;> omega

theorem from_touch (x u : Nat) (p : List Nat) :
    (fromEdges u p).countP (touch x) ≤ delta x u + 2 * p.count x := by
  induction p generalizing u with
  | nil => simp [fromEdges]
  | cons v vs ih =>
    have h₁ := touch_edge x u v
    have h₂ := ih v
    simp only [fromEdges, List.countP_cons, List.count_cons, delta]
    unfold delta at h₁ h₂
    omega

theorem path_touch (x : Nat) (p : List Nat) (h : p.Nodup) :
    (pathEdges p).countP (touch x) ≤ 2 := by
  cases p with
  | nil => simp [pathEdges]
  | cons u us =>
    have hu := from_touch x u us
    have hh : (u::us).count x ≤ 1 := by rw [List.Nodup.count h]; split <;> omega
    simp only [List.count_cons] at hh
    change (fromEdges u us).countP (touch x) ≤ 2
    unfold delta at hu
    omega

theorem paths_touch (x : Nat) (P : List (List Nat)) (h : ∀ p ∈ P, p.Nodup) :
    (P.flatMap pathEdges).countP (touch x) ≤ 2 * P.length := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    have a := path_touch x p (h p (by simp))
    have b := ih (by intro q hq; exact h q (by simp [hq]))
    simp only [List.flatMap_cons, List.countP_append, List.length_cons]
    omega

theorem lower_by_degree (x : Nat) (E : List Edge) (P : List (List Nat))
    (h : ∀ p ∈ P, p.Nodup) (hcov : ∀ e, load e P = E.count e) :
    E.countP (touch x) ≤ 2 * P.length := by
  have hp : (P.flatMap pathEdges).Perm E := List.perm_iff_count.mpr hcov
  rw [← hp.countP_eq (touch x)]
  exact paths_touch x P h

#print axioms touch_edge
#print axioms from_touch
#print axioms path_touch
#print axioms lower_by_degree


structure Petal where
  lightTail : List Nat
  heavyTail : List Nat
  third : List Nat
  edges : List Edge

def pairFits (r b : Nat) (p q : Petal) := Fit r b p.lightTail q.heavyTail

theorem chain_fit (r b : Nat) (first : Petal) (last : List Petal)
    (hpair : last.Pairwise (fun p q => pairFits r b p q))
    (hfirst : ∀ q ∈ last, pairFits r b first q)
    (htail : ∀ p, (first :: last).getLast? = some p → pairFits r b p first) :
    fitLists r b ((first :: last).map Petal.lightTail)
      ((last ++ [first]).map Petal.heavyTail) := by
  have step (a : Petal) (as : List Petal)
      (hpair : (a::as).Pairwise (fun p q => pairFits r b p q))
      (htail : ∀ p, (a::as).getLast? = some p → pairFits r b p first) :
      fitLists r b ((a::as).map Petal.lightTail) ((as ++ [first]).map Petal.heavyTail) := by
    induction as generalizing a with
    | nil =>
      exact ⟨htail a rfl, trivial⟩
    | cons b₀ bs ih =>
      have hpair' := List.pairwise_cons.mp hpair
      exact ⟨hpair'.1 b₀ (by simp), ih b₀ hpair'.2 (by simpa using htail)⟩
  cases last with
  | nil => exact ⟨htail first rfl, trivial⟩
  | cons a as =>
    exact ⟨hfirst a (by simp), step a as hpair (by simpa using htail)⟩

theorem cycle_fit (r b : Nat) (p : Petal) (ps : List Petal) (hne : ps ≠ [])
    (h : (p::ps).Pairwise (fun a c => pairFits r b a c ∧ pairFits r b c a)) :
    fitLists r b ((p::ps).map Petal.lightTail)
      (twist ((p::ps).map Petal.heavyTail)) := by
  have hx := List.pairwise_cons.mp h
  have hy := hx.2.imp (fun h => h.1)
  have ht : twist ((p::ps).map Petal.heavyTail) = (ps++[p]).map Petal.heavyTail := by
    rw [List.map_append]
    rfl
  rw [ht]
  apply chain_fit r b p ps hy (fun q hq => (hx.1 q hq).1)
  intro q hq
  have z : (p::ps).getLast? = ps.getLast? := by
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons a as => simp
  rw [z] at hq
  have hm : q ∈ ps := by
    have hp : q ∈ ps.getLast? := by simp [hq]
    exact List.mem_of_mem_getLast? hp
  exact (hx.1 q hm).2

def PetalValid (r : Nat) (p : Petal) : Prop :=
  p.third.Nodup ∧ ∀ e,
    (pathEdges (r :: p.lightTail)).count e +
    (pathEdges (r :: p.heavyTail)).count e + (pathEdges p.third).count e = p.edges.count e

theorem petal_sum (r : Nat) (ps : List Petal) (h : ∀ p ∈ ps, PetalValid r p)
    (e : Edge) :
    load e (ps.map (fun p => r :: p.lightTail)) + load e (ps.map (fun p => r :: p.heavyTail)) +
      load e (ps.map Petal.third) = (ps.flatMap Petal.edges).count e := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := (h p (by simp)).2 e
    have hs := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, load_cons, List.flatMap_cons, List.count_append]
    omega

def EdgePartition (E : List Edge) (P : List (List Nat)) : Prop :=
  (∀ p ∈ P, p.Nodup) ∧ ∀ e, load e P = E.count e

theorem exact_bouquet_petals (r b : Nat) (p : Petal) (ps : List Petal) (hne : ps ≠ [])
    (hpair : (p::ps).Pairwise (fun a c => pairFits r b a c ∧ pairFits r b c a))
    (hvalid : ∀ a ∈ p::ps, PetalValid r a)
    (hdegree : ((p::ps).flatMap Petal.edges).countP (touch r) = 4*(p::ps).length) :
    (∃ P, EdgePartition ((p::ps).flatMap Petal.edges) P ∧ P.length = 2*(p::ps).length) ∧
    ∀ P, EdgePartition ((p::ps).flatMap Petal.edges) P → 2*(p::ps).length ≤ P.length := by
  let T := p::ps
  have fn := cycle_fit r b p ps hne hpair
  obtain ⟨P,hP,hs,hcov⟩ := bouquet_assembly r b (T.map Petal.lightTail) (T.map Petal.heavyTail)
    (T.map Petal.third) fn (by simp) (by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact (hvalid a ha).1)
  refine ⟨⟨P, ⟨hs, ?_⟩, by simpa [T] using hP⟩, ?_⟩
  · intro e
    rw [hcov]
    simp only [List.map_map, Function.comp_def]
    exact petal_sum r T hvalid e
  · intro P hP
    have hd := lower_by_degree r _ P hP.1 hP.2
    rw [hdegree] at hd
    omega

#print axioms chain_fit
#print axioms cycle_fit
#print axioms petal_sum
#print axioms exact_bouquet_petals


theorem open_arm (n : Nat) (e : Edge) :
    (right n :: (tails n).1).Nodup ∧ (right n :: (tails n).2).Nodup ∧
    right n + 1 ∉ (tails n).1 ∧
    (pathEdges (right n :: (tails n).1)).count e +
      (pathEdges (right n :: (tails n).2)).count e = (lineEdges n).count e :=
  ⟨(tail_shape n).1, (tail_shape n).2.1, (tail_shape n).2.2, line_load n e⟩

def Petal.extras (p : Petal) : List (List Nat) :=
  if p.third.isEmpty then [] else [p.third]

theorem extras_load (e : Edge) (T : List Petal) :
    load e (T.flatMap Petal.extras) = load e (T.map Petal.third) := by
  induction T with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_cons, load_append, load_cons, ih]
    have h : load e p.extras = (pathEdges p.third).count e := by
      cases he : p.third with
      | nil => simp [Petal.extras, he, load, pathEdges]
      | cons a as => simp [Petal.extras, he, load]
    rw [h]

theorem exact_mixed_bouquet (r b : Nat) (p : Petal) (ps : List Petal)
    (hne : ps ≠ [])
    (hpair : (p::ps).Pairwise (fun a c => pairFits r b a c ∧ pairFits r b c a))
    (hvalid : ∀ a ∈ p::ps, PetalValid r a)
    (hdegree : ((p::ps).flatMap Petal.edges).countP (touch r) =
      2*((p::ps).length + ((p::ps).flatMap Petal.extras).length)) :
    (∃ P, EdgePartition ((p::ps).flatMap Petal.edges) P ∧
      P.length = (p::ps).length + ((p::ps).flatMap Petal.extras).length) ∧
    ∀ P, EdgePartition ((p::ps).flatMap Petal.edges) P →
      (p::ps).length + ((p::ps).flatMap Petal.extras).length ≤ P.length := by
  let T := p::ps
  let x := T.map Petal.lightTail
  let y := T.map Petal.heavyTail
  let z := T.flatMap Petal.extras
  have F : fitLists r b x (twist y) := cycle_fit r b p ps hne hpair
  have hs : ∀ q ∈ z, q.Nodup := by
    intro q hq
    obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
    unfold Petal.extras at hq
    split at hq
    · simp at hq
    · simp only [List.mem_singleton] at hq
      subst q
      exact (hvalid a ha).1
  let D := merge r x (twist y)
  obtain ⟨hD,hxy,hN⟩ := merge_all r b x (twist y) F
  refine ⟨⟨D ++ z, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact hN q h
    · exact hs q h
  · intro e
    rw [load_append, merge_load r x (twist y) hxy, twist_load, extras_load]
    simp only [x, y, List.map_map, Function.comp_def]
    exact petal_sum r T hvalid e
  · rw [List.length_append]
    change (merge r x (twist y)).length + z.length = T.length + z.length
    rw [hD]
    simp [x]
  · intro P hP
    have hd := lower_by_degree r _ P hP.1 hP.2
    rw [hdegree] at hd
    omega

#print axioms open_arm
#print axioms extras_load
#print axioms exact_mixed_bouquet

end TwinBouquet
