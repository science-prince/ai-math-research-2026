import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# The four-vertex remainder of a triangle-free graph on 22 vertices

Credit: @science-prince

The argument has no graph enumeration. Suppose every cut loses 17 edges.
If no exterior vertex sees all four exceptional vertices, count the rows
of sizes zero, one, two and three. The degree condition and the bound on
vertices of degree seven force all non-singleton nonempty rows to be triples.
On one side their traces must coincide. Cutting along that common triple
loses at most 16 edges.

If a row sees all four, the exceptional set is independent. The pointwise
cheapest placement of its vertices gives a pivot with at least five neighbours
on each side. On one side every nonempty row meets that pivot. A second cut
places empty rows with the exceptional set. Charge any extra cost to missing
incidences of the pivot neighbours.

All counting lemmas below use ordinary sums over lists. The final adapter
uses Finset.toList on the three parts and the original directed double sum.
Neither the extra local-loss bound nor the supplied bipartition is needed.
-/

namespace FourOut

noncomputable section

open Classical

abbrev V := Fin 22
abbrev Bag := List V
abbrev Rel := V → V → Prop

def total (L : Bag) (f : V → Nat) : Nat := (L.map f).sum
def one (p : Prop) : Nat := if p then 1 else 0
def cnt (L : Bag) (f : V → Prop) : Nat := total L (fun i => one (f i))
def deg (R : Rel) (L : Bag) (i : V) : Nat := cnt L (R i)
def burden (R : Rel) (X P : Bag) := total P (deg R X)

variable {L M P Q X : Bag} {R : Rel} {D : V → Nat} {i j k : V}

theorem total_cons (u : V) (L : Bag) (f : V → Nat) :
    total (u::L) f = f u + total L f := by simp [total]

theorem cnt_cons (u : V) (L : Bag) (p : V → Prop) :
    cnt (u::L) p = one (p u) + cnt L p := total_cons ..

theorem total_add (L : Bag) (f g : V → Nat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [total_cons, total_cons, total_cons, ih]; omega

theorem total_const (L : Bag) (n : Nat) : total L (fun _ => n) = L.length * n := by
  induction L with
  | nil => simp [total]
  | cons x L ih => rw [total_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem total_mul (L : Bag) (k : Nat) (f : V → Nat) :
    total L (fun x => k * f x) = k * total L f := by
  induction L with
  | nil => simp [total]
  | cons x L ih => rw [total_cons, ih, total_cons, Nat.mul_add]

theorem total_le {f g : V → Nat} (h : ∀ x ∈ L, f x ≤ g x) : total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem total_eq {f g : V → Nat} (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  Nat.le_antisymm (total_le fun x hx => Nat.le_of_eq (h x hx)) (total_le fun x hx => Nat.le_of_eq (h x hx).symm)

theorem total_swap (L M : Bag) (f : V → V → Nat) :
    total L (fun i => total M (f i)) = total M (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil =>
    change 0 = total M (fun _ => 0)
    rw [total_const, Nat.mul_zero]
  | cons x L ih =>
    rw [total_cons, ih]
    simp only [total_cons, total_add]

theorem coeff {p q : Prop} (h : p → q) : one p ≤ one q := by
  by_cases hp : p
  · rewrite [one, if_pos hp, one, if_pos (h hp)]; omega
  · rw [one, if_neg hp]; exact Nat.zero_le _

theorem one_pos {p : Prop} (h : p) : one p = 1 := if_pos h
theorem one_neg {p : Prop} (h : ¬p) : one p = 0 := if_neg h

theorem cmono {p q : V → Prop} (h : ∀ x ∈ L, p x → q x) : cnt L p ≤ cnt L q :=
  total_le (fun x hx => coeff (h x hx))

theorem cbound (L : Bag) (p : V → Prop) : cnt L p ≤ L.length := by
  have h : cnt L p ≤ total L (fun _ => 1) := total_le fun x _ => by
    unfold one; split <;> omega
  rwa [total_const, Nat.mul_one] at h

theorem none_count {p : V → Prop} (h : ∀ x ∈ L, ¬p x) : cnt L p = 0 := by
  have z : cnt L p = total L (fun _ => 0) := total_eq fun x hx => one_neg (h x hx)
  rwa [total_const, Nat.mul_zero] at z

theorem counting {p : V → Prop} (h : 0 < cnt L p) : ∃ x ∈ L, p x := by
  apply Classical.byContradiction
  intro he
  have := none_count (L:=L) (p:=p) fun x hx hp => he ⟨x,hx,hp⟩
  omega

theorem hit {p : V → Prop} (h : i ∈ L) (hp : p i) : 0 < cnt L p := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [cnt_cons]
    rcases List.mem_cons.mp h with he|ht
    · subst x; rw [one_pos hp]; omega
    · have := ih ht; omega

theorem split_cnt (L : Bag) (p q : V → Prop) :
    cnt L (fun x => p x ∧ q x) + cnt L (fun x => p x ∧ ¬q x) = cnt L p := by
  unfold cnt
  rw [← total_add]
  apply total_eq
  intro i _
  by_cases a : p i <;> by_cases b : q i <;> simp [one,a,b]

theorem cnt_neg (L : Bag) (p : V → Prop) :
    cnt L p + cnt L (fun x => ¬p x) = L.length := by
  have u : cnt L p + cnt L (fun x => ¬p x) = total L (fun _ => 1) := by
    unfold cnt
    rw [← total_add]
    exact total_eq fun x _ => by by_cases h : p x <;> simp [one,h]
  rwa [total_const, Nat.mul_one] at u

theorem disjoint_count {p q : V → Prop} (h : ∀ x ∈ L, p x → ¬q x) :
    cnt L p + cnt L q ≤ L.length := by
  have hd : cnt L p ≤ cnt L (fun x => ¬q x) := cmono h
  have := cnt_neg L q
  omega

theorem cover_count {p q : V → Prop} (h : ∀ x ∈ L, p x → ¬q x)
    (sat : L.length ≤ cnt L p + cnt L q) (hi : i ∈ L) (hn : ¬q i) : p i := by
  apply Classical.byContradiction
  intro hp
  have h0 : 0 < cnt L (fun x => ¬ q x ∧ ¬ p x) := hit hi ⟨hn,hp⟩
  have h1 : cnt L p ≤ cnt L (fun x => ¬ q x ∧ p x) := cmono fun x hx h' => ⟨h x hx h',h'⟩
  have := split_cnt L (fun x => ¬q x) p
  have := cnt_neg L q
  omega

theorem common_bound {a b p : V → Prop} (ha : ∀ x ∈ L, a x → p x) (hb : ∀ x ∈ L, b x → p x) :
    cnt L a + cnt L b ≤ cnt L p + cnt L (fun x => a x ∧ b x) := by
  unfold cnt
  rw [← total_add, ← total_add]
  apply total_le
  intro x hx
  by_cases h : a x
  · simp [one,h,ha x hx h]
  · simp [one,h]
    exact coeff (hb x hx)

def cost (R : Rel) (P Q : Bag) (f g : V → Prop) : Nat :=
  total P fun x => cnt Q fun y => R x y ∧ (f x ↔ g y)

def Lost (R : Rel) (P Q X : Bag) : Prop :=
  ∀ f g h : V → Prop, 34 ≤ 2 * cost R P Q f g +
    2 * cost R P X f h + 2 * cost R Q X g h + cost R X X h h

theorem cost_swap (hs : ∀ i j, R i j → R j i) (L M : Bag) (f g : V → Prop) :
    cost R L M f g = cost R M L g f := by
  unfold cost cnt
  rw [total_swap L M]
  apply total_eq
  intro j _
  apply total_eq
  intro i _
  have he : R i j ↔ R j i := ⟨hs i j,hs j i⟩
  change one (R i j ∧ (f i ↔ g j)) = one (R j i ∧ (g j ↔ f i))
  rw [he, show (f i ↔ g j) = (g j ↔ f i) from propext ⟨Iff.symm,Iff.symm⟩]

theorem cost_zero {f g : V → Prop} (h : ∀ x ∈ L, ∀ y ∈ M, R x y → ¬(f x ↔ g y)) :
    cost R L M f g = 0 := by
  have h0 : cost R L M f g = total L (fun _ => 0) :=
    total_eq fun x hx => none_count fun y hy u => h x hx y hy u.1 u.2
  rwa [total_const,Nat.mul_zero] at h0

structure Model (R : Rel) (D : V → Nat) (P Q X : Bag) : Prop where
  sym : ∀ i j, R i j → R j i
  tri : ∀ i j, R i j → ∀ z, R i z → ¬R j z
  sat : ∀ i j, i ≠ j → ¬R i j → ∃ z, R i z ∧ R j z
  allV : ∀ i, i ∈ P ∨ i ∈ Q ∨ i ∈ X
  sepP : ∀ i ∈ P, i ∉ X
  sepQ : ∀ i ∈ Q, i ∉ X
  offP : ∀ i ∈ P, ∀ j ∈ P, ¬R i j
  offQ : ∀ i ∈ Q, ∀ j ∈ Q, ¬R i j
  tot : P.length + Q.length = 18
  xt : X.length = 4
  bigP : 8 ≤ P.length
  bigQ : 8 ≤ Q.length
  emptyP : ∃ i ∈ P, deg R X i = 0
  emptyQ : ∃ i ∈ Q, deg R X i = 0
  dd : ∀ i, D i = deg R P i + deg R Q i + deg R X i
  lo : ∀ i, 7 ≤ D i
  few : cnt P (fun i => D i ≤ 7) + cnt Q (fun i => D i ≤ 7) ≤ 9
  lost : Lost R P Q X

variable (G : Model R D P Q X)

theorem Model.symm (G : Model R D P Q X) : Model R D Q P X := by
  refine ⟨G.sym,G.tri,G.sat,?_,G.sepQ,G.sepP,G.offQ,G.offP,?_,G.xt,
    G.bigQ,G.bigP,G.emptyQ,G.emptyP,?_,G.lo,?_,?_⟩
  · intro x
    rcases G.allV x with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rw [Nat.add_comm]; exact G.tot
  · intro i; rw [Nat.add_comm (deg R Q i)]; exact G.dd i
  · rw [Nat.add_comm]; exact G.few
  · intro f g h
    have := G.lost g f h
    rw [cost_swap G.sym Q P]
    omega

include G

theorem no_loops (i : V) : ¬R i i :=
  fun h => G.tri i i h i h h

theorem deg_cross (hi : i ∈ P) : D i = deg R Q i + deg R X i := by
  have hz : deg R P i = 0 := none_count (G.offP i hi)
  rw [G.dd i, hz, Nat.zero_add]

theorem edge (h : R i j) (L : Bag) : deg R L i + deg R L j ≤ L.length :=
  disjoint_count (fun _ _ => G.tri i j h _)

theorem edge4 (h : R i j) : deg R X i + deg R X j ≤ 4 := by
  have := edge G h X
  rw [G.xt] at this
  exact this

theorem xbound (i : V) : deg R X i ≤ 4 := by
  have h := cbound X (R i)
  rw [G.xt] at h
  exact h

theorem full (h : deg R X i = 4) (hj : j ∈ X) : R i j := by
  apply Classical.byContradiction
  intro no
  have hh : 0 < cnt X (fun j => ¬R i j) := hit hj no
  have he := cnt_neg X (R i)
  change cnt X (R i) = 4 at h
  have := G.xt
  omega

theorem common_cross (hi : i ∈ P) (hx : j ∈ X) (hn : ¬R i j)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y) : ∃ z ∈ Q, R i z ∧ R j z := by
  obtain ⟨z,hz,hz'⟩ := G.sat i j (fun h => G.sepP i hi (h.symm ▸ hx)) hn
  rcases G.allV z with hp|hq|ht
  · exact False.elim (G.offP i hi z hp hz)
  · exact ⟨z,hq,hz,hz'⟩
  · exact False.elim (ind j hx z ht hz')

theorem to_x (hx : j ∈ X) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y) : 0 < deg R P j := by
  obtain ⟨u,hu,h⟩ := G.emptyQ
  have hn : ¬R u j := by
    intro r
    have : 0 < deg R X u := hit hx r
    omega
  obtain ⟨z,hz,_,r⟩ := common_cross G.symm hu hx hn ind
  exact hit hz r

theorem buried (hx : j ∈ X) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y) :
    deg R P j + 3 ≤ P.length := by
  obtain ⟨i,hi,h⟩ := counting (to_x G.symm hx ind)
  have h' := edge G h P
  have hx' := deg_cross G.symm hi
  have := G.lo i
  have := xbound G i
  omega

omit G

def mark (R : Rel) (X P : Bag) (h : V → Prop) :=
  total P fun i => cnt X fun j => R i j ∧ h j

def opp (h : V → Prop) (j : V) := ¬ h j

theorem mark_split (R : Rel) (P X : Bag) (h : V → Prop) :
    mark R X P h + mark R X P (opp h) = burden R X P := by
  unfold mark burden
  rw [← total_add]
  exact total_eq fun i _ => split_cnt X (R i) h

theorem pure_mark (R : Rel) (X P : Bag) (h : V → Prop) :
    cost R P X (fun _ => True) h = mark R X P h := by
  simp only [cost, mark, true_iff]

theorem other_mark (R : Rel) (X P : Bag) (h : V → Prop) :
    cost R P X (fun _ => False) h = mark R X P (opp h) := by
  simp only [cost, mark, opp, false_iff]

theorem mark_bound {f : V → Nat} {h : V → Prop}
    (bs : ∀ i ∈ P, cnt X (fun j => R i j ∧ h j) ≤ f i) :
    mark R X P h ≤ total P f := total_le bs

theorem mark_all (R : Rel) (X P : Bag) :
    mark R X P (fun _ => True) = burden R X P := by
  simp only [mark, burden, and_true]
  rfl

theorem mark_none (R : Rel) (X P : Bag) : mark R X P (opp (fun _ => True)) = 0 := by
  have h := mark_split R P X (fun _ => True)
  rw [mark_all] at h
  omega

theorem mark_swap (hs : ∀ i j, R i j → R j i) (X P : Bag) (h : V → Prop) :
    mark R X P h = total X (fun j => if h j then deg R P j else 0) := by
  unfold mark cnt
  rw [total_swap P X]
  apply total_eq
  intro j _
  by_cases h' : h j
  · simp only [h', if_true, and_true]
    apply total_eq
    intro i _
    have u : R i j ↔ R j i := ⟨hs i j, hs j i⟩
    simp only [u]
  · change cnt P (fun i => R i j ∧ h j) = if h j then deg R P j else 0
    rw [if_neg h']
    exact none_count fun _ _ u => h' u.2

include G

theorem sums (h : V → Prop) :
    34 ≤ 2 * mark R X P h + 2 * mark R X Q (opp h) + cost R X X h h := by
  have hn : cost R P Q (fun _ => True) (fun _ => False) = 0 :=
    cost_zero fun _ _ _ _ _ u => u.mp trivial
  have h0 := G.lost (fun _ => True) (fun _ => False) h
  rw [hn, pure_mark, other_mark] at h0
  omega

theorem split_bound {h : V → Prop} (proper : ∀ x ∈ X, ∀ y ∈ X, R x y → ¬(h x ↔ h y)) :
    17 ≤ mark R X P h + mark R X Q (opp h) := by
  have hs := sums G h
  rw [cost_zero proper] at hs
  omega

theorem incident_bound {h : V → Prop} (proper : ∀ x ∈ X, ∀ y ∈ X, R x y → ¬(h x ↔ h y)) :
    34 ≤ burden R X P + burden R X Q := by
  have hp := split_bound G proper
  have hq := split_bound G.symm proper
  have := mark_split R P X h
  have := mark_split R Q X h
  omega

theorem triple_proper (hi : 3 ≤ deg R X i) :
    ∀ x ∈ X, ∀ y ∈ X, R x y → ¬(R i x ↔ R i y) := by
  intro x hx y hy hxy he
  by_cases h : R i x
  · exact G.tri x y hxy i (G.sym _ _ h) (G.sym _ _ (he.mp h))
  · have hy' : ¬ R i y := fun u => h (he.mpr u)
    have hxyl : x ≠ y := by intro e; subst y; exact no_loops G x hxy
    have ha : 0 < cnt X (fun z => ¬R i z ∧ z=x) := hit hx ⟨h,rfl⟩
    have hb : 0 < cnt X (fun z => ¬R i z ∧ ¬z=x) := hit hy ⟨hy',Ne.symm hxyl⟩
    have := split_cnt X (fun z => ¬R i z) (fun z => z=x)
    have := cnt_neg X (R i)
    have := G.xt
    unfold deg at hi
    omega

theorem bad_shape (hi : 3 ≤ deg R X i) : 14 ≤ burden R X P := by
  have h := sums G (fun _ => True)
  rw [mark_all, mark_none] at h
  let f := fun x => if R i x then 1 else 3
  have hc : cost R X X (fun _ => True) (fun _ => True) ≤ total X f := by
    apply total_le
    intro x hx
    have hb : cnt X (fun y => R x y ∧ (True ↔ True)) ≤ deg R X x :=
      cmono fun _ _ u => u.1
    apply Nat.le_trans hb
    by_cases hix : R i x
    · have := edge4 G hix
      unfold f; rw [if_pos hix]; omega
    · have ht : 0 < cnt X (fun y => ¬R x y) := hit hx (no_loops G x)
      have := cnt_neg X (R x)
      have := G.xt
      unfold deg
      unfold f; rw [if_neg hix]; omega
  have he : total X f + 2 * deg R X i = 12 := by
    unfold deg cnt
    rw [← total_mul, ← total_add]
    have hz : total X (fun _ => 3) = 12 := by rw [total_const,G.xt]
    rw [← hz]
    exact total_eq fun x _ => by by_cases hv : R i x <;> simp [f,one,hv]
  omega

theorem floor_split (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y) :
    17 ≤ total X (fun i => min (deg R P i) (deg R Q i)) := by
  let h := fun i => deg R P i ≤ deg R Q i
  have hs := split_bound (h:=h) G (fun x hx y hy hxy => False.elim (ind x hx y hy hxy))
  rw [mark_swap G.sym, mark_swap G.sym, ← total_add] at hs
  apply Nat.le_trans hs
  apply total_le
  intro x _
  by_cases h' : h x
  · simp only [h',opp,if_true,not_true_eq_false,if_false,Nat.add_zero]
    exact Nat.le_of_eq (Nat.min_eq_left h').symm
  · simp only [h',opp,if_true,not_false_eq_true,if_false,Nat.zero_add]
    unfold h at h'; omega

omit G

def tiny (R : Rel) (X P : Bag) := cnt P (fun i => deg R X i ≤ 1)
def vacancy (R : Rel) (X P : Bag) := cnt P (fun i => deg R X i = 0)
def pairs (R : Rel) (X P : Bag) := cnt P (fun i => deg R X i = 2)

theorem hist_three (h : ∀ i ∈ L, deg R X i ≤ 3) :
    burden R X L + 2 * tiny R X L + vacancy R X L + pairs R X L = 3 * L.length := by
  unfold burden tiny vacancy pairs cnt
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    simp only [total_cons, List.length_cons] at h' ⊢
    have row : deg R X x + 2 * one (deg R X x ≤ 1) + one (deg R X x = 0) +
        one (deg R X x = 2) = 3 := by
      unfold one; split <;> split <;> split <;> omega
    omega

theorem hist_two (h : ∀ i ∈ L, deg R X i ≤ 2) :
    burden R X L + tiny R X L + vacancy R X L = 2 * L.length := by
  unfold burden tiny vacancy cnt
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    simp only [total_cons, List.length_cons] at h' ⊢
    have row : deg R X x + one (deg R X x ≤ 1) + one (deg R X x = 0) = 2 := by
      unfold one; split <;> split <;> omega
    omega

theorem mono_two {p : V → Prop} (hs : ∀ x ∈ L, p x → deg R X x ≤ 2) :
    cnt L p ≤ tiny R X L + pairs R X L := by
  unfold tiny pairs cnt
  rw [← total_add]
  apply total_le
  intro x hx
  by_cases h : p x
  · have := hs x hx h
    rw [one_pos h]
    unfold one; split <;> split <;> omega
  · rw [one_neg h]; omega

include G

theorem has_empty : 1 ≤ vacancy R X P := by
  obtain ⟨i,hi,h⟩ := G.emptyP
  exact hit hi h

theorem few_two (_hi : i ∈ P) (h : deg R X i = 2) : deg R Q i ≤ tiny R X Q + pairs R X Q :=
  mono_two fun _ _ ha => by have := edge4 G ha; omega

theorem few_three (hi : deg R X i = 3) : deg R Q i ≤ tiny R X Q :=
  cmono fun _ _ ha => by have := edge4 G ha; omega

theorem many_tiny (h : ∃ i ∈ P, deg R X i = 3) : 4 ≤ tiny R X Q := by
  obtain ⟨i,hi,ha⟩ := h
  have := few_three G ha
  have := G.lo i
  have := deg_cross G hi
  omega

theorem many_two (h : 0 < pairs R X P) : 5 ≤ tiny R X Q + pairs R X Q := by
  obtain ⟨i,hi,ha⟩ := counting h
  have := few_two G hi ha
  have := G.lo i
  have := deg_cross G hi
  omega

theorem triples_both (hp : ∀ x ∈ P, deg R X x ≤ 3)
    (hq : ∀ x ∈ Q, deg R X x ≤ 3)
    (h : ∃ i ∈ P, deg R X i = 3) : ∃ j ∈ Q, deg R X j = 3 := by
  apply Classical.byContradiction
  intro hh
  have hq' : ∀ x ∈ Q, deg R X x ≤ 2 := by
    intro x hx
    have h1 := hq x hx
    have h2 : deg R X x ≠ 3 := fun hx' => hh ⟨x,hx,hx'⟩
    omega
  have := hist_two hq'
  have := hist_three hp
  have := hist_three hq
  have := many_tiny G h
  have := has_empty G
  have := has_empty G.symm
  have hem : vacancy R X P ≤ tiny R X P := cmono (fun _ _ e => by omega)
  obtain ⟨x,_,hx⟩ := h
  have hv : 3 ≤ deg R X x := by omega
  have := bad_shape G.symm hv
  have := incident_bound G (triple_proper G hv)
  have := G.tot
  have := G.bigP
  have hpos : 0 < pairs R X Q := by omega
  have := many_two G.symm hpos
  omega

theorem all_low (hp : ∀ x ∈ P, deg R X x ≤ 3)
    (tq : tiny R X Q = 4) (pp : pairs R X P + pairs R X Q ≤ 2) :
    P.length ≤ tiny R X P + cnt P (fun i => D i ≤ 7) := by
  have hpos : ∀ x ∈ P, ¬deg R X x ≤ 1 → D x ≤ 7 := by
    intro x hx hw
    have h := hp x hx
    have := deg_cross G hx
    by_cases ht : deg R X x = 3
    · have := few_three G ht
      omega
    · have ht2 : deg R X x = 2 := by omega
      have hp2 : 0 < pairs R X P := hit hx ht2
      have := few_two G hx ht2
      omega
  have hle : cnt P (fun i => ¬deg R X i ≤ 1) ≤ cnt P (fun i => D i ≤ 7) := cmono hpos
  have := cnt_neg P (fun i => deg R X i ≤ 1)
  unfold tiny
  omega

theorem collapse (hp : ∀ x ∈ P, deg R X x ≤ 3) (hq : ∀ x ∈ Q, deg R X x ≤ 3)
    (ep : ∃ i ∈ P, deg R X i = 3) (eq : ∃ i ∈ Q, deg R X i = 3) :
    tiny R X P + tiny R X Q = 9 ∧ vacancy R X P = 1 ∧ vacancy R X Q = 1 ∧
    pairs R X P = 0 ∧ pairs R X Q = 0 ∧
    ((P.length = tiny R X P + 4 ∧ Q.length = tiny R X Q + 5) ∨
      (P.length = tiny R X P + 5 ∧ Q.length = tiny R X Q + 4)) := by
  have := many_tiny G ep
  have := many_tiny G.symm eq
  have := hist_three hp
  have := hist_three hq
  have := has_empty G
  have := has_empty G.symm
  have := G.tot
  obtain ⟨i,_,hi⟩ := ep
  have ht : 3 ≤ deg R X i := by omega
  have := bad_shape G ht
  have := bad_shape G.symm ht
  have := incident_bound G (triple_proper G ht)
  have hl : 9 ≤ tiny R X P + tiny R X Q := by
    apply Classical.byContradiction
    intro hw
    have := all_low G hp (by omega) (by omega)
    have := all_low G.symm hq (by omega) (by omega)
    have := G.few
    omega
  omega

omit G

include G

theorem close_triples (hs : tiny R X P ≤ 5) (hz : vacancy R X P = 1)
    (hi : i ∈ Q) (hj : j ∈ Q) (fi : deg R X i = 3) (fj : deg R X j = 3) :
    ∀ x ∈ X, R j x → R i x := by
  have ht : 0 < cnt P (fun y => R i y ∧ R j y ∧ deg R X y ≠ 0) := by
    have h₁ : ∀ y ∈ P, R i y → deg R X y ≤ 1 := by
      intro y _ h; have := edge4 G h; omega
    have h₂ : ∀ y ∈ P, R j y → deg R X y ≤ 1 := by
      intro y _ h; have := edge4 G h; omega
    have hu : deg R P i + deg R P j ≤ tiny R X P + cnt P (fun y => R i y ∧ R j y) :=
      common_bound h₁ h₂
    apply Classical.byContradiction
    intro he
    have hw : cnt P (fun y => R i y ∧ R j y) ≤ vacancy R X P := by
      apply cmono
      intro y hy hh
      apply Classical.byContradiction
      intro hn
      exact he (hit hy ⟨hh.1,hh.2,hn⟩)
    have := deg_cross G.symm hi
    have := deg_cross G.symm hj
    have := G.lo i
    have := G.lo j
    omega
  obtain ⟨y,_,hiy,hjy,hn⟩ := counting ht
  intro x hx h
  have hd : X.length ≤ cnt X (R i) + cnt X (R y) := by
    change X.length ≤ deg R X i + deg R X y
    have := G.xt
    omega
  exact cover_count (fun z _ => G.tri i y hiy z) hd hx (G.tri j y hjy x h)

theorem tiny_mark (hi : i ∈ Q) (fi : deg R X i = 3) (hp : ∀ x ∈ P, deg R X x ≤ 3) :
    mark R X P (R i) + 2 * tiny R X P + 4 ≤ 3 * P.length := by
  have h : mark R X P (R i) + 2 * tiny R X P + deg R P i ≤ 3 * P.length := by
    unfold mark tiny deg cnt
    rw [← total_mul, ← total_add, ← total_add, Nat.mul_comm 3, ← total_const P 3]
    apply total_le
    intro y hy
    have hb : cnt X (fun j => R y j ∧ R i j) ≤ deg R X y := cmono fun _ _ u => u.1
    by_cases e : R i y
    · have hn : cnt X (fun j => R y j ∧ R i j) = 0 :=
        none_count fun z _ h => G.tri i y e z h.2 h.1
      have h' := edge4 G e
      have hs : deg R X y ≤ 1 := by omega
      change cnt X (fun j => R y j ∧ R i j) + 2 * one (deg R X y ≤ 1) + one (R i y) ≤ 3
      rewrite [hn, one_pos hs, one_pos e]
      decide
    · change cnt X (fun j => R y j ∧ R i j) + 2 * one (deg R X y ≤ 1) + one (R i y) ≤ 3
      have := hp y hy
      rw [one_neg e]
      unfold one
      split <;> omega
  have := deg_cross G.symm hi
  have := G.lo i
  omega

theorem opp_mark (hs : tiny R X P ≤ 5) (hz : vacancy R X P = 1) (hq : ∀ x ∈ Q, deg R X x ≤ 3)
    (h2 : pairs R X Q = 0) (hi : i ∈ Q) (fi : deg R X i = 3) :
    mark R X Q (opp (R i)) + vacancy R X Q ≤ tiny R X Q := by
  unfold mark vacancy tiny
  rw [show cnt Q (fun y => deg R X y = 0) =
    total Q (fun y => one (deg R X y = 0)) from rfl, ← total_add]
  apply total_le
  intro y hy
  change cnt X (fun j => R y j ∧ ¬ R i j) + one (deg R X y = 0) ≤ one (deg R X y ≤ 1)
  by_cases ft : deg R X y = 3
  · have h0 : cnt X (fun j => R y j ∧ ¬ R i j) = 0 :=
      none_count fun x hx h => h.2 (close_triples G hs hz hi hy fi ft x hx h.1)
    rw [h0, one_neg (by omega : ¬deg R X y = 0)]
    omega
  · have he : deg R X y ≠ 2 := by
      intro he
      have h : 0 < pairs R X Q := hit hy he
      omega
    have := hq y hy
    have hb : cnt X (fun j => R y j ∧ ¬R i j) ≤ deg R X y := cmono fun _ _ u => u.1
    rw [one_pos (by omega : deg R X y ≤ 1)]
    unfold one
    split <;> omega

theorem no_triples_side (hp : ∀ x ∈ P, deg R X x ≤ 3) (hq : ∀ x ∈ Q, deg R X x ≤ 3)
    (eq : ∃ i ∈ Q, deg R X i = 3) (hc : tiny R X P + tiny R X Q = 9)
    (hz : vacancy R X P = 1) (hw : vacancy R X Q = 1) (h2 : pairs R X Q = 0)
    (hP : P.length = tiny R X P + 4) (hs : tiny R X P ≤ 5) : False := by
  obtain ⟨i,hi,fi⟩ := eq
  have := split_bound G (triple_proper G (show 3 ≤ deg R X i from by omega))
  have := tiny_mark G hi fi hp
  have := opp_mark G hs hz hq h2 hi fi
  omega

theorem no_triples (hp : ∀ x ∈ P, deg R X x ≤ 3) (hq : ∀ x ∈ Q, deg R X x ≤ 3)
    (ep : ∃ i ∈ P, deg R X i = 3) : False := by
  have eq := triples_both G hp hq ep
  have := many_tiny G ep
  have := many_tiny G.symm eq
  obtain ⟨hc,hz,hw,h2,k2,hp'|hq'⟩ := collapse G hp hq ep eq
  · exact no_triples_side G hp hq eq hc hz hw k2 hp'.1 (by omega)
  · exact no_triples_side G.symm hq hp ep (by omega) hw hz h2 hq'.2 (by omega)

omit G

def Clean (R : Rel) (X P : Bag) (x : V) : Prop :=
  ∀ i ∈ P, ¬R x i → deg R X i = 0

def Ind (R : Rel) (X : Bag) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ¬R i j

theorem nonclean (h : ¬Clean R X P i) : ∃ p ∈ P, ¬R i p ∧ 0 < deg R X p := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro p hp hn'
  have he : ¬0 < deg R X p := fun u => hn ⟨p,hp,hn',u⟩
  omega

include G

theorem pivot (ind : Ind R X) : ∃ x ∈ X, 5 ≤ deg R P x ∧ 5 ≤ deg R Q x := by
  apply Classical.byContradiction
  intro hn
  have h : total X (fun i => min (deg R P i) (deg R Q i)) ≤ total X (fun _ => 4) := by
    apply total_le
    intro i hi
    have hw : ¬(5 ≤ deg R P i ∧ 5 ≤ deg R Q i) := fun u => hn ⟨i,hi,u⟩
    omega
  rw [total_const,G.xt] at h
  have := floor_split G ind
  omega

theorem high_neighbor (hj : j ∈ Q) (h : R i j) :
    deg R P i + 7 ≤ P.length + deg R X j := by
  have := edge G h P
  have := deg_cross G.symm hj
  have := G.lo j
  omega

theorem nonclean_large (ind : Ind R X) (hi : i ∈ X) (h : ¬Clean R X P i) :
    deg R P i + 4 ≤ P.length := by
  obtain ⟨p,hp,hn,hw⟩ := nonclean h
  obtain ⟨q,hq,u,v⟩ := common_cross G hp hi (fun x => hn (G.sym p i x)) ind
  have := high_neighbor G hq v
  have := edge4 G u
  omega

theorem sole_missing (hp : 3 ≤ deg R X i) (hj : j ∈ X) (hij : ¬R i j)
    (hk : k ∈ X) (hk' : k ≠ j) : R i k := by
  apply Classical.byContradiction
  intro hn
  have ha : 0 < cnt X (fun z => ¬R i z ∧ z=j) := hit hj ⟨hij,rfl⟩
  have hb : 0 < cnt X (fun z => ¬R i z ∧ ¬z=j) := hit hk ⟨hn,hk'⟩
  have := split_cnt X (fun z => ¬R i z) (fun z => z=j)
  have := cnt_neg X (R i)
  have := G.xt
  unfold deg at hp
  omega

theorem special (ind : Ind R X) (hi : i ∈ X) (h : ¬Clean R X P i)
    (n : P.length = 9) (d : deg R P i = 5) :
    ∃ y ∈ X, deg R Q y ≤ 3 ∧ ∀ z ∈ X, z ≠ y → deg R P z ≤ 5 := by
  obtain ⟨p,hp,hn,hw⟩ := nonclean h
  obtain ⟨q,hq,u,v⟩ := common_cross G hp hi (fun x => hn (G.sym p i x)) ind
  have := high_neighbor G hq v
  have := edge4 G u
  have hxq : deg R X q = 3 := by omega
  have hxp : deg R X p = 1 := by omega
  obtain ⟨y,hy,py⟩ := counting hw
  refine ⟨y,hy,?_,?_⟩
  · have := edge G py Q
    have := G.tot
    have := deg_cross G hp
    have := G.lo p
    omega
  intro z hz hzy
  have qz : R q z := sole_missing G (Nat.le_of_eq hxq.symm) hy (G.tri p q u y py) hz hzy
  have hc : P.length ≤ cnt P (R i) + cnt P (R q) := by
    change P.length ≤ deg R P i + deg R P q
    have := deg_cross G.symm hq
    have := G.lo q
    omega
  have hz' : deg R P z ≤ deg R P i := by
    apply cmono
    intro p' hp' hzp
    exact cover_count (fun t _ => G.tri i q v t) hc hp' (G.tri z q (G.sym _ _ qz) p' hzp)
  omega

theorem cannot_both (ind : Ind R X) (hi : i ∈ X) (hu : 5 ≤ deg R P i) (hv : 5 ≤ deg R Q i)
    (hp : ¬Clean R X P i) (hq : ¬Clean R X Q i) : False := by
  have := nonclean_large G ind hi hp
  have := nonclean_large G.symm ind hi hq
  have := G.tot
  obtain ⟨y,hy,hqy,hpy⟩ := special G ind hi hp (by omega) (by omega)
  obtain ⟨z,hz,hpz,hqz⟩ := special G.symm ind hi hq (by omega) (by omega)
  have hne : y ≠ z := by
    intro e
    subst z
    have hy0 : deg R X y = 0 := none_count (ind y hy)
    have := G.lo y
    have := G.dd y
    omega
  have ha : 0 < cnt X (fun x => x = y) := hit hy rfl
  have hb : 0 < cnt X (fun x => x = z) := hit hz rfl
  have h : total X (fun i => min (deg R P i) (deg R Q i)) +
      2 * cnt X (fun x => x = y) + 2 * cnt X (fun x => x = z) ≤ total X (fun _ => 5) := by
    unfold cnt
    rw [←total_mul, ←total_mul, ←total_add, ←total_add]
    apply total_le
    intro x hx
    by_cases ex : x = y
    · subst x
      simp only [one,if_true,hne,if_false]
      omega
    · have := hpy x hx ex
      by_cases ex' : x = z
      · subst x
        simp only [one,if_true,ex,if_false]
        omega
      · simp only [one,ex,ex',if_false]
        omega
  rw [total_const, G.xt] at h
  have := floor_split G ind
  omega

omit G

def late (R : Rel) (X : Bag) (i q : V) := ¬ R i q ∧ 0 < deg R X q

def share (R : Rel) (P : Bag) (i q : V) :=
  cnt P (fun p => R i p ∧ R q p)

def remCost (R : Rel) (X : Bag) (i : V) (P Q : Bag) :=
  total Q fun q => share R P i q * one (late R X i q)

theorem split_rem {p q r : V → Prop} (h : ∀ x ∈ L, r x ∨ p x → q x)
    (hd : ∀ x ∈ L, r x → ¬p x) : cnt L r + cnt L p ≤ cnt L q := by
  unfold cnt
  rw [←total_add]
  apply total_le
  intro x hx
  by_cases hs : r x
  · simp [one, hs, hd x hx hs, h x hx (.inl hs)]
  · rw [one_neg hs, Nat.zero_add]
    exact coeff (fun u => h x hx (.inr u))

theorem pos_total {p : V → Nat} (h : i ∈ L) : p i ≤ total L p := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with he|he
    · subst x; omega
    · have := ih he; omega

include G

theorem clear_at (hx : i ∈ X) (h : deg R X j = 0) : ¬R i j := by
  intro e
  have : 0 < deg R X j := hit hx (G.sym _ _ e)
  omega

theorem rem_count (hx : i ∈ X) :
    vacancy R X Q + cnt Q (late R X i) + deg R Q i = Q.length := by
  have he : vacancy R X Q + cnt Q (late R X i) = cnt Q (fun q => ¬ R i q) := by
    unfold vacancy cnt
    rw [←total_add]
    apply total_eq
    intro q _
    by_cases h : deg R X q = 0
    · simp [one,late,h,clear_at G hx h]
    · have hp : 0 < deg R X q := by omega
      simp [one,late,h,hp]
  rw [he,Nat.add_comm]
  exact cnt_neg Q (R i)

theorem separate (ind : Ind R X) (hc : Clean R X P i) :
    17 ≤ (P.length - deg R P i) * vacancy R X Q + remCost R X i P Q := by
  let f := fun p => ¬R i p
  let g := fun q => deg R X q = 0
  let h := fun _ : V => True
  have h1 : cost R P X f h = 0 := by
    apply cost_zero
    intro p hp x hx e he
    exact clear_at G hx (hc p hp (he.mpr trivial)) (G.sym _ _ e)
  have h2 : cost R Q X g h = 0 := by
    apply cost_zero
    intro q _ x hx e he
    exact clear_at G hx (he.mpr trivial) (G.sym _ _ e)
  have h3 : cost R X X h h = 0 :=
    cost_zero fun x hx y hy e => False.elim (ind x hx y hy e)
  have cut := G.lost f g h
  rw [h1,h2,h3,cost_swap G.sym P Q] at cut
  have hh : 17 ≤ cost R Q P g f := by omega
  apply Nat.le_trans hh
  unfold vacancy remCost
  rw [show cnt Q (fun q => deg R X q = 0) = total Q
    (fun q => one (deg R X q = 0)) from rfl, ←total_mul, ←total_add]
  apply total_le
  intro q _
  change cnt P (fun p => R q p ∧ (g q ↔ f p)) ≤
    (P.length - deg R P i) * one (deg R X q = 0) + share R P i q * one (late R X i q)
  by_cases z : deg R X q = 0
  · have hh' : cnt P (fun p => R q p ∧ (g q ↔ f p)) ≤ cnt P (fun p => ¬ R i p) :=
      cmono (fun _ _ u => u.2.mp z)
    have ha : deg R P i + cnt P (fun p => ¬ R i p) = P.length := cnt_neg P (R i)
    rw [one_pos z,Nat.mul_one]
    omega
  · have hh' : ∀ p ∈ P, R q p ∧ (g q ↔ f p) → R i p ∧ R q p := by
      intro p _ u
      exact ⟨Classical.byContradiction (fun v => z (u.2.mpr v)),u.1⟩
    by_cases e : R i q
    · have hh0 : cnt P (fun p => R q p ∧ (g q ↔ f p)) = 0 :=
        none_count fun p hp u => G.tri i q e p (hh' p hp u).1 u.1
      rw [hh0]; omega
    · have hv : late R X i q := ⟨e,by omega⟩
      rw [one_pos hv,Nat.mul_one]
      exact Nat.le_trans (cmono hh') (Nat.le_add_left _ _)

theorem tied (hc : Clean R X P i) (hj : j ∈ X) : deg R P j ≤ deg R P i := by
  apply cmono
  intro p hp e
  exact Classical.byContradiction (fun h => clear_at G hj (hc p hp h) e)

theorem share_bound (hc : Clean R X P i) (hj : j ∈ X) (hq : R k j) :
    share R P i k + deg R P j ≤ deg R P i := by
  have sub : ∀ p ∈ P, R j p → R i p :=
    fun _ hp e => Classical.byContradiction (fun h => clear_at G hj (hc _ hp h) e)
  apply split_rem
  · intro p hp h
    exact h.elim (fun u => u.1) (sub p hp)
  · intro p _ h
    exact G.tri k j hq p h.2

theorem shortage (ind : Ind R X) (hc : Clean R X P i) :
    total X (fun j => deg R P i - deg R P j) + 17 ≤ 4 * deg R P i := by
  have he : total X (fun j => deg R P i - deg R P j) + total X (deg R P) = 4 * deg R P i := by
    rw [←total_add, ← G.xt, ←total_const X (deg R P i)]
    apply total_eq
    intro j hj
    exact Nat.sub_add_cancel (tied G hc hj)
  have hb : total X (fun j => min (deg R P j) (deg R Q j)) ≤ total X (deg R P) :=
    total_le (fun _ _ => Nat.min_le_left _ _)
  have := floor_split G ind
  omega

theorem small_charge (ind : Ind R X) (hc : Clean R X P i) (d : deg R P i ≤ 5) :
    remCost R X i P Q ≤ 3 * cnt Q (late R X i) := by
  have h := shortage G ind hc
  unfold cnt
  rw [← total_mul]
  apply total_le
  intro q _
  change share R P i q * one (late R X i q) ≤ 3 * one (late R X i q)
  by_cases hq : late R X i q
  · rw [one_pos hq, Nat.mul_one,Nat.mul_one]
    obtain ⟨y,hy,e⟩ := counting hq.2
    have := share_bound G hc hy e
    have h' := pos_total (p:=fun j => deg R P i - deg R P j) hy
    omega
  · rewrite [one_neg hq,Nat.mul_zero,Nat.mul_zero]; omega

omit G

include G

theorem unique_charge (ind : Ind R X) (_hi : i ∈ X) (hu : deg R P i = 6)
    (hv : deg R Q i = 5) (hp : P.length = 9) (hj : j ∈ X) :
    cnt Q (fun q => late R X i q ∧ R q j) ≤ 1 := by
  have hfull : ∀ q ∈ Q, R i q → R j q := by
    intro q hq e
    have := high_neighbor G hq e
    have := xbound G q
    exact G.sym _ _ (full G (by omega : deg R X q = 4) hj)
  have h : cnt Q (R i) + cnt Q (fun q => late R X i q ∧ R q j) ≤ cnt Q (R j) := by
    apply split_rem
    · intro q hq u
      exact u.elim (hfull q hq) (fun v => G.sym _ _ v.2)
    · intro q _ u v
      exact v.1.1 u
  have := buried G.symm hj ind
  have := G.tot
  unfold deg at *
  omega

theorem multi_charge (ind : Ind R X) (hc : Clean R X P i) (hi : i ∈ X)
    (hp : P.length = 9) (hu : deg R P i = 6) (hv : deg R Q i = 5) :
    remCost R X i P Q ≤ 7 := by
  let δ := fun y => deg R P i - deg R P y
  let F := fun q y => δ y * one (late R X i q ∧ R q y)
  have h : remCost R X i P Q ≤ total Q (fun q => total X (F q)) := by
    apply total_le
    intro q _
    change share R P i q * one (late R X i q) ≤ total X (F q)
    by_cases he : late R X i q
    · obtain ⟨y,hy,e⟩ := counting he.2
      apply Nat.le_trans _ (pos_total (p:=F q) hy)
      unfold F δ
      rw [one_pos he,one_pos (show late R X i q ∧ R q y from ⟨he,e⟩),Nat.mul_one,Nat.mul_one]
      have := share_bound G hc hy e
      omega
    · rw [one_neg he,Nat.mul_zero]; omega
  rw [total_swap Q X] at h
  have h' : total X (fun y => total Q (fun q => F q y)) ≤ total X δ := by
    apply total_le
    intro y hy
    have h1 : total Q (fun q => F q y) = δ y * cnt Q (fun q => late R X i q ∧ R q y) :=
      total_mul Q (δ y) (fun q => one (late R X i q ∧ R q y))
    rw [h1]
    have hq := Nat.mul_le_mul_left (δ y) (unique_charge G ind hi hu hv hp hy)
    rwa [Nat.mul_one] at hq
  have h₀ : total X δ + 17 ≤ 4 * deg R P i := shortage G ind hc
  omega

theorem no_clean (ind : Ind R X) (hi : i ∈ X) (hu : 5 ≤ deg R P i) (hv : 5 ≤ deg R Q i)
    (hc : Clean R X P i) : False := by
  have h1 := separate G ind hc
  have h2 := rem_count G hi
  have h3 := buried G hi ind
  have h4 := buried G.symm hi ind
  have h5 := G.tot
  have h6 : P.length - deg R P i = 3 ∨ P.length - deg R P i = 4 ∨
      P.length - deg R P i = 5 := by omega
  by_cases h7 : deg R P i ≤ 5
  · have := small_charge G ind hc h7
    rcases h6 with h|h|h <;> rw [h] at h1 <;> omega
  by_cases hq : Clean R X Q i
  · have hz : remCost R X i P Q = 0 := by
      have ha : remCost R X i P Q = total Q (fun _ => 0) := by
        apply total_eq
        intro q hmem
        have hn : ¬ late R X i q := fun h => by
          have := hq q hmem h.1
          have := h.2
          omega
        rw [one_neg hn,Nat.mul_zero]
      rwa [total_const,Nat.mul_zero] at ha
    rcases h6 with h|h|h <;> rw [h] at h1 <;> omega
  · have hh := nonclean_large G.symm ind hi hq
    obtain ⟨q,hq',hn,hw⟩ := nonclean hq
    have hb : 0 < cnt Q (late R X i) := hit hq' ⟨hn,hw⟩
    have := multi_charge G ind hc hi (by omega) (by omega) (by omega)
    rw [show P.length - deg R P i = 3 by omega] at h1
    omega

theorem no_ind (ind : Ind R X) : False := by
  obtain ⟨i,hi,hu,hv⟩ := pivot G ind
  by_cases hp : Clean R X P i
  · exact no_clean G ind hi hu hv hp
  by_cases hq : Clean R X Q i
  · exact no_clean G.symm ind hi hv hu hq
  exact cannot_both G ind hi hu hv hp hq

omit G

theorem ruled (G : Model R D P Q X)
    (hi : ∃ i, (i ∈ P ∨ i ∈ Q) ∧ 3 ≤ deg R X i) : False := by
  have no_four : ∀ y, deg R X y ≤ 3 := by
    intro y
    apply Classical.byContradiction
    intro hn
    have := xbound G y
    have hy : deg R X y = 4 := by omega
    exact no_ind G (fun i hi j hj => G.tri y i (full G hy hi) j (full G hy hj))
  obtain ⟨i,hp|hq,h⟩ := hi
  · have := no_four i
    exact no_triples G (fun y _ => no_four y) (fun y _ => no_four y) ⟨i,hp,by omega⟩
  · have := no_four i
    exact no_triples G.symm (fun y _ => no_four y) (fun y _ => no_four y) ⟨i,hq,by omega⟩

theorem total_append (P Q : Bag) (f : V → Nat) :
    total (P ++ Q) f = total P f + total Q f := by simp [total]

theorem cnt_append (P Q : Bag) (f : V → Prop) :
    cnt (P ++ Q) f = cnt P f + cnt Q f := total_append ..

theorem cost_append_left (P Q X : Bag) (f h : V → Prop) :
    cost R (P ++ Q) X f h = cost R P X f h + cost R Q X f h := total_append ..

theorem cost_append_right (P Q X : Bag) (f h : V → Prop) :
    cost R P (Q ++ X) f h = cost R P Q f h + cost R P X f h := by
  simp only [cost,cnt_append,total_add]

theorem cost_ext {f f' g g' : V → Prop} (h : ∀ x ∈ P, f x = f' x) (k : ∀ y ∈ Q, g y = g' y) :
    cost R P Q f g = cost R P Q f' g' := by
  apply total_eq
  intro x hx
  apply total_eq
  intro y hy
  simp only [h x hx,k y hy]

theorem lift_cut (hs : ∀ i j, R i j → R j i)
    (op : ∀ i ∈ P, ∀ j ∈ P, ¬ R i j) (oq : ∀ i ∈ Q, ∀ j ∈ Q, ¬R i j)
    (spq : ∀ i ∈ P, i ∉ Q) (sp : ∀ i ∈ P, i ∉ X) (sq : ∀ i ∈ Q, i ∉ X)
    (hnot : ∀ c : V → Prop, 34 ≤ cost R (P ++ Q ++ X) (P ++ Q ++ X) c c) :
    Lost R P Q X := by
  intro f g h
  let c := fun x => if x ∈ P then f x else if x ∈ Q then g x else h x
  have hc := hnot c
  have cf : ∀ x ∈ P, c x = f x := fun x hx => by simp [c,hx]
  have cg : ∀ x ∈ Q, c x = g x := fun x hx => by
    have : x ∉ P := fun a => spq x a hx
    simp [c,hx,this]
  have ch : ∀ x ∈ X, c x = h x := fun x hx => by
    have a : x ∉ P := fun u => sp x u hx
    have b : x ∉ Q := fun u => sq x u hx
    simp [c,a,b]
  have pp : cost R P P c c = 0 := cost_zero (fun i hi j hj u => False.elim (op i hi j hj u))
  have qq : cost R Q Q c c = 0 := cost_zero (fun i hi j hj u => False.elim (oq i hi j hj u))
  simp only [cost_append_left,cost_append_right] at hc
  rw [pp,qq,cost_swap hs Q P,cost_swap hs X P,cost_swap hs X Q,
    cost_ext cf cg,cost_ext cf ch,cost_ext cg ch,cost_ext ch ch] at hc
  omega

theorem graph_result (P Q X : Bag) (R : Rel) (D : V → Nat)
    (spq : ∀ i ∈ P, i ∉ Q) (sp : ∀ i ∈ P, i ∉ X) (sq : ∀ i ∈ Q, i ∉ X)
    (ha : ∀ i, i ∈ P ∨ i ∈ Q ∨ i ∈ X)
    (op : ∀ i ∈ P, ∀ j ∈ P, ¬ R i j) (oq : ∀ i ∈ Q, ∀ j ∈ Q, ¬ R i j)
    (hs : ∀ i j, R i j → R j i)
    (tr : ∀ i j, R i j → ∀ z, R i z → ¬R j z)
    (sat : ∀ i j, i ≠ j → ¬R i j → ∃ z, R i z ∧ R j z)
    (h18 : P.length + Q.length = 18) (hx : X.length = 4) (bp : 8 ≤ P.length) (bq : 8 ≤ Q.length)
    (ep : ∃ i ∈ P, deg R X i = 0) (eq : ∃ i ∈ Q, deg R X i = 0)
    (dd : ∀ i, D i = deg R (P ++ Q ++ X) i) (lo : ∀ i, 7 ≤ D i)
    (few : cnt (P ++ Q ++ X) (fun i => D i ≤ 7) ≤ 9)
    (hi : ∃ i, (i ∈ P ∨ i ∈ Q) ∧ 3 ≤ deg R X i) :
    ∃ c : V → Prop, cost R (P ++ Q ++ X) (P ++ Q ++ X) c c < 34 := by
  apply Classical.byContradiction
  intro he
  have lost : ∀ c : V → Prop, 34 ≤ cost R (P ++ Q ++ X) (P ++ Q ++ X) c c := by
    intro c
    exact Nat.le_of_not_gt fun h => he ⟨c,h⟩
  have hdd : ∀ i, D i = deg R P i + deg R Q i + deg R X i := by
    intro i
    rw [dd i]
    unfold deg
    rw [cnt_append,cnt_append]
  rw [cnt_append,cnt_append] at few
  exact ruled (R:=R) (D:=D) (P:=P) (Q:=Q) (X:=X)
    ⟨hs,tr,sat,ha,sp,sq,op,oq,h18,hx,bp,bq,ep,eq,hdd,lo,by omega,
      lift_cut hs op oq spq sp sq lost⟩ hi

/- Matching the finite sets and double sum in the registered statement. -/

theorem counted {L : Bag} {S : Finset V} (h : ∀ f : V → Nat, total L f = ∑ i ∈ S, f i)
    (p : V → Prop) [DecidablePred p] : cnt L p = (S.filter p).card := by
  unfold cnt
  rw [h]
  calc
    _ = ∑ i ∈ S, if p i then (1 : Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases u : p i <;> simp [one,u]
    _ = _ := by simp

theorem as_color {R : Rel} [DecidableRel R] {L : Bag}
    (h : ∀ f : V → Nat, total L f = ∑ i, f i)
    (c : V → Prop) (hc : cost R L L c c < 34) :
    ∃ b : V → Bool, (∑ i, ∑ j, if R i j ∧ b i = b j then (1 : Nat) else 0) < 34 := by
  refine ⟨fun i => decide (c i), ?_⟩
  apply Nat.lt_of_le_of_lt _ hc
  apply Nat.le_of_eq
  unfold cost cnt
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hit : R i j ∧ (c i ↔ c j) <;> simp [one,decide_eq_decide,hit]

end

end FourOut

open FourOut

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro P Q t X A N hpq hp hq hx sub _hn ep eq _xt tr sat lo few _local _bip high
  let U := P.toList ++ Q.toList ++ X.toList
  let D : V → Nat := fun i => (N i).card
  have hu : P ∪ Q ∪ X = Finset.univ := Finset.union_compl (P ∪ Q)
  have hd : Disjoint (P ∪ Q) X :=
    Finset.disjoint_left.mpr (fun _ h h' => Finset.mem_compl.mp h' h)
  have hsum (f : V → Nat) : total U f = ∑ i, f i := by
    unfold U
    rw [total_append,total_append]
    unfold total
    rw [Finset.sum_map_toList,Finset.sum_map_toList,Finset.sum_map_toList,
      ← Finset.sum_union hpq, ← Finset.sum_union hd, hu]
  have space : P.toList.length + Q.toList.length = 18 := by
    have h22 : (P ∪ Q ∪ X).card = 22 := by rw [hu]; exact Finset.card_fin 22
    rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hpq] at h22
    rw [Finset.length_toList,Finset.length_toList]
    omega
  have outside (i : V) (hi : i ∈ P ∪ Q) (j : V) : i ∉ t j :=
    fun w => Finset.mem_compl.mp (sub j w) hi
  have deg_eq (i : V) (hi : i ∈ P ∪ Q) : deg A X.toList i = (t i).card := by
    have hh : X.filter (A i) = t i := by
      apply Finset.ext
      intro j
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hj,h|h|⟨h,_⟩⟩
        · exact False.elim (outside i hi j h)
        · exact h
        · have hn : j ∉ P ∪ Q := Finset.mem_compl.mp hj
          exact False.elim (h.elim
            (fun w => hn (Finset.mem_union.mpr (.inr w.2)))
            (fun w => hn (Finset.mem_union.mpr (.inl w.2))))
      · exact fun h => ⟨sub i h,.inr (.inl h)⟩
    exact (counted (L:=X.toList) (S:=X) (fun f => Finset.sum_map_toList X f) (A i)).trans
      (congrArg Finset.card hh)
  have spq : ∀ i ∈ P.toList, i ∉ Q.toList :=
    fun _ a b => Finset.disjoint_left.mp hpq (Finset.mem_toList.mp a) (Finset.mem_toList.mp b)
  have sp : ∀ i ∈ P.toList, i ∉ X.toList :=
    fun _ a b => Finset.mem_compl.mp (Finset.mem_toList.mp b)
      (Finset.mem_union.mpr (.inl (Finset.mem_toList.mp a)))
  have sq : ∀ i ∈ Q.toList, i ∉ X.toList :=
    fun _ a b => Finset.mem_compl.mp (Finset.mem_toList.mp b)
      (Finset.mem_union.mpr (.inr (Finset.mem_toList.mp a)))
  have allv : ∀ i : V, i ∈ P.toList ∨ i ∈ Q.toList ∨ i ∈ X.toList := by
    intro i
    have h : i ∈ P ∪ Q ∪ X := by rw [hu]; exact Finset.mem_univ i
    simpa only [Finset.mem_toList, Finset.mem_union, or_assoc] using h
  have sym : ∀ i j, A i j → A j i := by
    rintro i j (h|h|⟨h,d⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨h.elim (fun v => .inr v.symm) (fun v => .inl v.symm),d.symm⟩)
  have tri : ∀ i j, A i j → ∀ z, A i z → ¬A j z := by
    intro i j h z a b
    exact Finset.disjoint_left.mp (tr i j h)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z,a⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z,b⟩)
  have maxed : ∀ i j, i ≠ j → ¬A i j → ∃ z, A i z ∧ A j z := by
    intro i j hi hn
    apply Classical.byContradiction
    intro he
    apply sat i j hi hn
    apply Finset.disjoint_left.mpr
    intro z a b
    exact he ⟨z,(Finset.mem_filter.mp a).2,(Finset.mem_filter.mp b).2⟩
  have op : ∀ i ∈ P.toList, ∀ j ∈ P.toList, ¬A i j := by
    simp only [Finset.mem_toList]
    rintro i a j b (h|h|⟨h,_⟩)
    · exact outside i (Finset.mem_union.mpr (.inl a)) j h
    · exact outside j (Finset.mem_union.mpr (.inl b)) i h
    · exact h.elim (fun u => Finset.disjoint_left.mp hpq b u.2)
        (fun u => Finset.disjoint_left.mp hpq a u.1)
  have oq : ∀ i ∈ Q.toList, ∀ j ∈ Q.toList, ¬A i j := by
    simp only [Finset.mem_toList]
    rintro i a j b (h|h|⟨h,_⟩)
    · exact outside i (Finset.mem_union.mpr (.inr a)) j h
    · exact outside j (Finset.mem_union.mpr (.inr b)) i h
    · exact h.elim (fun u => Finset.disjoint_left.mp hpq u.1 a)
        (fun u => Finset.disjoint_left.mp hpq u.2 b)
  have eP : ∃ i ∈ P.toList, deg A X.toList i = 0 := by
    obtain ⟨i,a,b⟩ := ep
    exact ⟨i,Finset.mem_toList.mpr a,by rw [deg_eq i (Finset.mem_union.mpr (.inl a)),b,Finset.card_empty]⟩
  have eQ : ∃ i ∈ Q.toList, deg A X.toList i = 0 := by
    obtain ⟨i,a,b⟩ := eq
    exact ⟨i,Finset.mem_toList.mpr a,by rw [deg_eq i (Finset.mem_union.mpr (.inr a)),b,Finset.card_empty]⟩
  have hi : ∃ i, (i ∈ P.toList ∨ i ∈ Q.toList) ∧ 3 ≤ deg A X.toList i := by
    obtain ⟨i,a,b⟩ := high
    refine ⟨i,?_,by rw [deg_eq i a]; exact b⟩
    simpa only [Finset.mem_union, Finset.mem_toList] using a
  have dd : ∀ i, D i = deg A U i := fun i => (counted hsum (A i)).symm
  have ff : cnt U (fun i => D i ≤ 7) ≤ 9 :=
    Nat.le_trans (Nat.le_of_eq (counted hsum (fun i => D i ≤ 7))) few
  obtain ⟨c,hc⟩ := graph_result P.toList Q.toList X.toList A D spq sp sq allv op oq sym tri maxed
    space (by rw [Finset.length_toList]; exact hx) (by rw [Finset.length_toList]; exact hp)
    (by rw [Finset.length_toList]; exact hq) eP eQ dd lo ff hi
  exact as_color (R:=A) hsum c hc
