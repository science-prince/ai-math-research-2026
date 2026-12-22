import Lean

namespace CrossTuple

abbrev Cut (ι : Type) := ι → Prop
abbrev Matrix (ι : Type) := ι → ι → Prop

def truth {ι : Type} (x y : ι → Nat) : Matrix ι := fun i j => x i < y j
def Between {ι : Type} (A B : Matrix ι) : Prop := ∀ i j, A i j → B i j
def Upward {ι : Type} (S : Matrix ι → Prop) : Prop := ∀ A B, Between A B → S A → S B

def IsOrder {ι : Type} (S : Matrix ι → Prop) : Prop :=
  (∀ x, ¬ S (truth x x)) ∧
  (∀ x y z, S (truth x y) → S (truth y z) → S (truth x z))

def All {ι : Type} : Cut ι := fun _ => True
def None {ι : Type} : Cut ι := fun _ => False
def Included {ι : Type} (U V : Cut ι) : Prop := ∀ i, U i → V i
def IsFamily {ι : Type} (W : Cut ι → Prop) : Prop :=
  W All ∧ ¬ W None ∧ (∀ U V, Included U V → W U → W V)

def image {ι : Type} (A : Matrix ι) (U : Cut ι) : Cut ι := fun j => ∃ i, U i ∧ A i j
def kernel {ι : Type} (W : Cut ι → Prop) (A : Matrix ι) : Prop :=
  ∀ U, W U → W (image A U)

def envelope {ι : Type} (U V : Cut ι) : Matrix ι := fun i j => ¬ U i ∨ V j

theorem cut_ext {ι : Type} {U V : Cut ι} (h : ∀ i, U i ↔ V i) : U = V :=
  funext fun i => propext (h i)

theorem matrix_ext {ι : Type} {A B : Matrix ι} (h : ∀ i j, A i j ↔ B i j) : A = B :=
  funext fun i => funext fun j => propext (h i j)

theorem coRect_type {ι : Type} (U V : Cut ι) {a b c d : Nat}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    truth (fun i => if (Classical.propDecidable (U i)).decide then c else a)
          (fun i => if (Classical.propDecidable (V i)).decide then d else b)
      = envelope U V := by
  unfold truth envelope
  apply matrix_ext
  intro i j
  classical
  by_cases hi : U i <;> by_cases hj : V j
  · simp [hi,hj,hcd]
  · simp [hi,hj,Nat.not_lt_of_ge hbc]
  · have h : a < d := by omega
    simp [hi,hj,h]
  · simp [hi,hj,hab]

noncomputable def level {ι : Type} (a b : Nat) (U : Cut ι) : ι → Nat :=
  fun i => if @decide (U i) (Classical.propDecidable (U i)) then b else a

theorem envelope_trans {ι : Type} {S : Matrix ι → Prop} (hs : IsOrder S) (U V Z : Cut ι)
    (h1 : S (envelope U V)) (h2 : S (envelope V Z)) : S (envelope U Z) := by
  have e1 : truth (level 0 4 U) (level 1 5 V) = envelope U V :=
    coRect_type U V (by decide) (by decide) (by decide)
  have e2 : truth (level 1 5 V) (level 2 6 Z) = envelope V Z :=
    coRect_type V Z (by decide) (by decide) (by decide)
  have e3 : truth (level 0 4 U) (level 2 6 Z) = envelope U Z :=
    coRect_type U Z (by decide) (by decide) (by decide)
  rw [← e1] at h1
  rw [← e2] at h2
  rw [← e3]
  exact hs.2 _ _ _ h1 h2

theorem no_full_empty {ι : Type} {S : Matrix ι → Prop} (hs : IsOrder S) :
    ¬ S (envelope All None) := by
  have e : envelope (All : Cut ι) None = truth (fun _ => 0) (fun _ => 0) := by
    apply matrix_ext
    intro i j
    simp [envelope, All, None, truth]
  rw [e]
  exact hs.1 _

theorem kernel_up {ι : Type} {W : Cut ι → Prop} (hW : IsFamily W) : Upward (kernel W) := by
  intro A B ab h U hU
  apply hW.2.2 _ _ _ (h U hU)
  intro j hj
  rcases hj with ⟨i,hi,hij⟩
  exact ⟨i,hi,ab i j hij⟩

theorem kernel_trans {ι : Type} {W : Cut ι → Prop} (hW : IsFamily W)
    (x y z : ι → Nat) (hx : kernel W (truth x y)) (hy : kernel W (truth y z)) :
    kernel W (truth x z) := by
  intro U hU
  apply hW.2.2 _ _ _ (hy _ (hx _ hU))
  intro k hk
  rcases hk with ⟨j,⟨i,hi,hij⟩,hjk⟩
  exact ⟨i,hi,Nat.lt_trans hij hjk⟩

theorem bounded_coordinate_set {n : Nat} (x : Fin n → Nat) : ∃ m, ∀ i, x i ≤ m := by
  have b : ∀ k : Nat, ∃ m : Nat, ∀ i : Fin n, i.val < k → x i ≤ m := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih
      by_cases hn : k < n
      · refine ⟨max m (x ⟨k,hn⟩), ?_⟩
        intro i hi
        by_cases hki : i.val < k
        · exact Nat.le_trans (hm i hki) (Nat.le_max_left ..)
        · have e : i = ⟨k,hn⟩ := Fin.ext (by simp; omega)
          rw [e]
          exact Nat.le_max_right ..
      · exact ⟨m, fun i _ => hm i (by have h := i.isLt; omega)⟩
  obtain ⟨m,hm⟩ := b n
  exact ⟨m, fun i => hm i i.isLt⟩

theorem kernel_irrefl {n : Nat} {W : Cut (Fin n) → Prop} (hW : IsFamily W)
    (x : Fin n → Nat) : ¬ kernel W (truth x x) := by
  intro K
  obtain ⟨m,hm⟩ := bounded_coordinate_set x
  have high : ∀ k, W (fun i => k ≤ x i) := by
    intro k
    induction k with
    | zero =>
      have h : (fun i => (0 : Nat) ≤ x i) = All := by
        apply cut_ext
        intro i
        simp [All]
      rw [h]
      exact hW.1
    | succ k ih =>
      apply hW.2.2 _ _ _ (K _ ih)
      intro j hj
      rcases hj with ⟨i,hki,hij⟩
      simp [truth] at hij
      omega
  have h : (fun i => m + 1 ≤ x i) = None := by
    apply cut_ext
    intro i
    have hii := hm i
    simp [None]
    omega
  exact hW.2.1 (h ▸ high (m+1))

theorem kernel_order {n : Nat} {W : Cut (Fin n) → Prop} (hW : IsFamily W) :
    IsOrder (kernel W) := ⟨kernel_irrefl hW, kernel_trans hW⟩

def candidate {ι : Type} (S : Matrix ι → Prop) (U : Cut ι) : Prop :=
  (∀ i, U i) ∨ S (envelope All U)

theorem candidate_family {ι : Type} [Nonempty ι] {S : Matrix ι → Prop}
    (ho : IsOrder S) (hup : Upward S) : IsFamily (candidate S) := by
  refine ⟨Or.inl (fun _ => trivial), ?_, ?_⟩
  · intro h
    rcases h with h | h
    · rcases ‹Nonempty ι› with ⟨i⟩
      exact h i
    · exact no_full_empty ho h
  · intro U V UV h
    rcases h with h | h
    · exact Or.inl fun i => UV i (h i)
    · exact Or.inr (hup _ _ (fun i j h => h.elim Or.inl (fun h => Or.inr (UV j h))) h)

theorem le_envelope_of_image {ι : Type} (A : Matrix ι) (U : Cut ι) :
    Between A (envelope U (image A U)) := by
  intro i j a
  classical
  by_cases u : U i
  · exact Or.inr ⟨i,u,a⟩
  · exact Or.inl u

theorem candidate_invariant {ι : Type} {S : Matrix ι → Prop}
    (ho : IsOrder S) (hup : Upward S) {A : Matrix ι} (a : S A) :
    kernel (candidate S) A := by
  intro U hU
  have H := hup _ _ (le_envelope_of_image A U) a
  refine Or.inr ?_
  rcases hU with hU | hU
  · have e : U = All := cut_ext fun i => ⟨fun _ => trivial, fun _ => hU i⟩
    simpa only [e] using H
  · exact envelope_trans ho _ _ _ hU H

theorem positive_dominated {n : Nat} (hn : n > 0) {S : Matrix (Fin n) → Prop}
    (ho : IsOrder S) (hup : Upward S) :
    ∃ W, IsFamily W ∧ IsOrder (kernel W) ∧ Upward (kernel W) ∧
      (∀ A, S A → kernel W A) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨candidate S,candidate_family ho hup,kernel_order (candidate_family ho hup),
    kernel_up (candidate_family ho hup),fun _ a => candidate_invariant ho hup a⟩

def reverseComplement {ι : Type} (A : Matrix ι) : Matrix ι := fun j i => ¬ A i j

theorem complement_opposite_of_outside {ι : Type} {W : Cut ι → Prop} (hW : IsFamily W)
    {A : Matrix ι} (notK : ¬ kernel W A) : kernel W (reverseComplement A) := by
  classical
  have H : ∃ U, W U ∧ ¬ W (image A U) := by
    apply Classical.byContradiction
    intro hn
    exact notK (fun U wu => by
      apply Classical.byContradiction
      intro k
      exact hn ⟨U,wu,k⟩)
  obtain ⟨U,hU,bad⟩ := H
  intro V hV
  have j : ∃ j, V j ∧ ¬ image A U j := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply hW.2.2 V _ _ hV
    intro i hi
    apply Classical.byContradiction
    intro hn
    exact no ⟨i,hi,hn⟩
  obtain ⟨j,vj,no⟩ := j
  apply hW.2.2 U _ _ hU
  intro i ui
  exact ⟨j,vj,fun ha => no ⟨i,ui,ha⟩⟩

theorem stagger {ι : Type} (x y : ι → Nat) :
    truth (fun i => 2 * x i + 1) (fun j => 2 * y j) = truth x y ∧
    truth (fun j => 2 * y j) (fun i => 2 * x i + 1) = reverseComplement (truth x y) := by
  constructor <;> apply matrix_ext <;> intro i j <;>
    simp only [truth, reverseComplement] <;> omega

theorem kernel_maximal {ι : Type} {W : Cut ι → Prop} (hW : IsFamily W)
    {S : Matrix ι → Prop} (hS : IsOrder S)
    (hExt : ∀ x y, kernel W (truth x y) → S (truth x y))
    (x y : ι → Nat) (s : S (truth x y)) : kernel W (truth x y) := by
  classical
  apply Classical.byContradiction
  intro no
  let x' : ι → Nat := fun i => 2 * x i + 1
  let y' : ι → Nat := fun i => 2 * y i
  have e1 : truth x' y' = truth x y := (stagger x y).1
  have e2 : truth y' x' = reverseComplement (truth x y) := (stagger x y).2
  have h1 : S (truth x' y') := e1.symm ▸ s
  have h2 : S (truth y' x') := hExt y' x'
    (e2.symm ▸ complement_opposite_of_outside hW no)
  exact hS.1 x' (hS.2 x' y' x' h1 h2)

theorem family_recognized {ι : Type} [Nonempty ι] {W : Cut ι → Prop} (hW : IsFamily W)
    (U : Cut ι) : kernel W (envelope All U) ↔ W U := by
  constructor
  · intro K
    have e : image (envelope All U) All = U := by
      apply cut_ext
      intro j
      constructor
      · rintro ⟨i,_,hi⟩
        exact hi.elim (fun h => (h trivial).elim) id
      · intro hj
        rcases ‹Nonempty ι› with ⟨i⟩
        exact ⟨i,trivial,Or.inr hj⟩
    exact e ▸ K _ hW.1
  · intro h V hV
    classical
    have p : ∃ i, V i := by
      apply Classical.byContradiction
      intro no
      have e : V = None := cut_ext (fun i => ⟨fun v => no ⟨i,v⟩, False.elim⟩)
      exact hW.2.1 (e ▸ hV)
    obtain ⟨i,hi⟩ := p
    exact hW.2.2 U _ (fun j uj => ⟨i,hi,Or.inr uj⟩) h

theorem family_injective {ι : Type} [Nonempty ι] {W V : Cut ι → Prop}
    (w : IsFamily W) (v : IsFamily V)
    (e : ∀ x y, kernel W (truth x y) ↔ kernel V (truth x y)) : W = V := by
  apply funext
  intro U
  apply propext
  have H : truth (level 0 2 All) (level 1 3 U) = envelope All U :=
    coRect_type All U (by decide) (by decide) (by decide)
  have E := e (level 0 2 All) (level 1 3 U)
  rw [H, family_recognized w U, family_recognized v U] at E
  exact E


def Selected {ι : Type} (W : Cut ι → Prop) (x : ι → Nat) (p : Nat) : Prop :=
  W (fun i => p ≤ x i) ∧ ∀ U, W U → ∃ i, U i ∧ x i ≤ p

theorem selector_comparison {ι : Type} {W : Cut ι → Prop} (w : IsFamily W)
    {x y : ι → Nat} {p q : Nat} (xp : Selected W x p) (yq : Selected W y q) :
    kernel W (truth x y) ↔ p < q := by
  constructor
  · intro H
    apply Classical.byContradiction
    intro no
    have O := H _ xp.1
    obtain ⟨j,jm,jq⟩ := yq.2 _ O
    obtain ⟨i,ip,hxy⟩ := jm
    simp only [truth] at hxy
    omega
  · intro pq U hU
    obtain ⟨i,hi,ih⟩ := xp.2 _ hU
    apply w.2.2 _ _ _ yq.1
    intro j hj
    refine ⟨i,hi,?_⟩
    simp only [truth]
    omega

theorem transition {P : Nat → Prop} (z : P 0) {m : Nat} (notm : ¬ P m) :
    ∃ k, k < m ∧ P k ∧ ¬ P (k+1) := by
  induction m with
  | zero => exact (notm z).elim
  | succ m ih =>
    by_cases p : P m
    · exact ⟨m, Nat.lt_succ_self m, p, notm⟩
    · obtain ⟨k,hk,p1,p2⟩ := ih p
      exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m),p1,p2⟩

theorem selector_exists {n : Nat} {W : Cut (Fin n) → Prop} (w : IsFamily W) (x : Fin n → Nat) :
    ∃ p, Selected W x p := by
  obtain ⟨m,hm⟩ := bounded_coordinate_set x
  let P := fun k => W (fun i => k ≤ x i)
  have h0 : P 0 := by
    have e : (fun i => (0 : Nat) ≤ x i) = All := cut_ext (fun _ => ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩)
    change W (fun i => (0 : Nat) ≤ x i)
    rw [e]
    exact w.1
  have hm1 : ¬ P (m+1) := by
    intro H
    have e : (fun i => m + 1 ≤ x i) = None := by
      apply cut_ext
      intro i
      have h := hm i
      simp [None]; omega
    exact w.2.1 (e ▸ H)
  obtain ⟨p,_,hp,p1⟩ := transition h0 hm1
  refine ⟨p,hp,?_⟩
  intro U hu
  apply Classical.byContradiction
  intro no
  apply p1
  apply w.2.2 U _ _ hu
  intro i ui
  apply Classical.byContradiction
  intro nh
  exact no ⟨i,ui,by omega⟩

namespace Exotic

def a : Matrix (Fin 3) := fun i j => i.val = 1 ∧ j.val = 1
def b : Matrix (Fin 3) := fun i j =>
  (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ j.val = 0)
def rule (A : Matrix (Fin 3)) : Prop := A = a ∨ A = b

theorem a_rank {x y : Fin 3 → Nat} (h : truth x y = a) :
    x 1 < x 0 ∧ x 1 < x 2 ∧ y 0 < y 1 ∧ y 2 < y 1 := by
  have p : x 1 < y 1 := by change truth x y 1 1; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have q : ¬ x 0 < y 1 := by change ¬ truth x y 0 1; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have r : ¬ x 2 < y 1 := by change ¬ truth x y 2 1; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have s : ¬ x 1 < y 0 := by change ¬ truth x y 1 0; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have t : ¬ x 1 < y 2 := by change ¬ truth x y 1 2; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem b_rank {x y : Fin 3 → Nat} (h : truth x y = b) :
    x 0 < x 1 ∧ x 1 < x 2 ∧ y 1 < y 0 ∧ y 2 < y 1 := by
  have p : x 0 < y 1 := by change truth x y 0 1; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have q : ¬ x 1 < y 1 := by change ¬ truth x y 1 1; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have r : x 1 < y 0 := by change truth x y 1 0; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have s : ¬ x 2 < y 0 := by change ¬ truth x y 2 0; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  have t : ¬ x 0 < y 2 := by change ¬ truth x y 0 2; rw [h]; first | (unfold a; decide) | (unfold b; decide)
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem no_two_steps (x y z : Fin 3 → Nat) (h1 : rule (truth x y)) (h2 : rule (truth y z)) :
    False := by
  rcases h1 with A | B <;> rcases h2 with A' | B'
  · have e := (a_rank A).2.2.1
    have e' := (a_rank A').1
    omega
  · have e := (a_rank A).2.2.2
    have e' := (b_rank B').2.1
    omega
  · have e := (b_rank B).2.2.2
    have e' := (a_rank A').2.1
    omega
  · have e := (b_rank B).2.2.1
    have e' := (b_rank B').1
    omega

theorem order : IsOrder rule :=
  ⟨fun x h => no_two_steps x x x h h, fun x y z h1 h2 => (no_two_steps x y z h1 h2).elim⟩

def aX (i : Fin 3) : Nat := if i.val = 1 then 0 else 2
def aY (j : Fin 3) : Nat := if j.val = 1 then 1 else 0
def bX (i : Fin 3) : Nat := if i.val = 0 then 0 else if i.val = 1 then 1 else 3
def bY (j : Fin 3) : Nat := if j.val = 0 then 2 else if j.val = 1 then 1 else 0

theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := i.isLt
  have e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases e with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem a_realized : truth aX aY = a := by
  apply matrix_ext
  intro i j
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;> unfold truth aX aY a <;> decide

theorem b_realized : truth bX bY = b := by
  apply matrix_ext
  intro i j
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;> unfold truth bX bY b <;> decide

theorem path (j : Fin 3) : image a (image b (image a All)) j ↔ False := by
  constructor
  · rintro ⟨k,⟨i,⟨l,_,e₁⟩,e₂⟩,e₃⟩
    have h1 := e₁.2
    have h2 : k.val = 0 := by
      rcases e₂ with h | h
      · have p := h.1
        omega
      · exact h.2
    have h3 := e₃.1
    omega
  · exact False.elim

theorem no_lattice_cover (W : Cut (Fin 3) → Prop) (hW : IsFamily W) :
    ¬ (∀ x y, rule (truth x y) → kernel W (truth x y)) := by
  intro h
  have A : kernel W a := a_realized ▸ h aX aY (Or.inl a_realized)
  have B : kernel W b := b_realized ▸ h bX bY (Or.inr b_realized)
  have H := A _ (B _ (A _ hW.1))
  have e : image a (image b (image a All)) = None := cut_ext path
  exact hW.2.1 (e ▸ H)

end Exotic


namespace Composition

def Ferrers {ι : Type} (A : Matrix ι) : Prop :=
  ∀ i k, Included (A i) (A k) ∨ Included (A k) (A i)

def product {ι : Type} (A B : Matrix ι) : Matrix ι := fun i k => ∃ j, A i j ∧ B j k
def cmpl {ι : Type} (A : Matrix ι) : Matrix ι := fun i j => ¬ A i j
def low {ι : Type} (A B : Matrix ι) : Matrix ι := product A B
def high {ι : Type} (A B : Matrix ι) : Matrix ι := cmpl (product (cmpl A) (cmpl B))

theorem actual_ferrers {ι : Type} (x y : ι → Nat) : Ferrers (truth x y) := by
  intro i k
  rcases Nat.le_total (x i) (x k) with h | h
  · exact Or.inr (fun j e => Nat.lt_of_le_of_lt h e)
  · exact Or.inl (fun j e => Nat.lt_of_le_of_lt h e)

theorem product_ferrers {ι : Type} {A : Matrix ι} (B : Matrix ι) (hA : Ferrers A) :
    Ferrers (product A B) := by
  intro i k
  rcases hA i k with h | h
  · exact Or.inl (fun j ⟨l,il,lj⟩ => ⟨l,h l il,lj⟩)
  · exact Or.inr (fun j ⟨l,kl,lj⟩ => ⟨l,h l kl,lj⟩)

theorem compl_ferrers {ι : Type} {A : Matrix ι} (hA : Ferrers A) : Ferrers (cmpl A) := by
  intro i k
  rcases hA i k with h | h
  · exact Or.inr (fun j n a => n (h j a))
  · exact Or.inl (fun j n a => n (h j a))

theorem no_checker {ι : Type} {A : Matrix ι} (hA : Ferrers A) {i j k l : ι}
    (a : A i j) (b : ¬ A k j) (c : A k l) (d : ¬ A i l) : False := by
  rcases hA i k with H | H
  · exact b (H j a)
  · exact d (H l c)

theorem actual_low {ι : Type} (x y z : ι → Nat) :
    Between (low (truth x y) (truth y z)) (truth x z) := by
  intro i k h
  rcases h with ⟨j,hij,hjk⟩
  exact Nat.lt_trans hij hjk

theorem actual_high {ι : Type} (x y z : ι → Nat) :
    Between (truth x z) (high (truth x y) (truth y z)) := by
  intro i k h e
  rcases e with ⟨j,hij,hjk⟩
  change x i < z k at h
  change ¬ x i < y j at hij
  change ¬ y j < z k at hjk
  omega

theorem compatible_iff_no_inversion {ι : Type} (A B : Matrix ι) :
    Between (low A B) (high A B) ↔
      ¬ (∃ i k j l, A i j ∧ ¬ A i l ∧ B j k ∧ ¬ B l k) := by
  constructor
  · rintro h ⟨i,k,j,l,a,n,b,m⟩
    exact h i k ⟨j,a,b⟩ ⟨l,n,m⟩
  · rintro h i k ⟨j,a,b⟩ ⟨l,n,m⟩
    exact h ⟨i,k,j,l,a,n,b,m⟩

structure Good {α β : Type} (color : α → β) (E : α → α → Prop) : Prop where
  different : ∀ {a b}, E a b → color a ≠ color b
  complete : ∀ {a b}, color a ≠ color b → E a b ∨ E b a
  asymm : ∀ {a b}, E a b → E b a → False
  noTriangle : ∀ {a b c}, E a b → E b c → E c a → False
  noAlternating : ∀ {a b c d}, color a = color c → color b = color d →
    E a b → E b c → E c d → E d a → False

def paths {α : Type} (E : α → α → Prop) (a b : α) : Prop := E a b ∨ ∃ c, E a c ∧ E c b

theorem no_four {α β : Type} {color : α → β} {E : α → α → Prop}
    (h : Good color E) {a b c d : α}
    (ab : E a b) (bc : E b c) (cd : E c d) (da : E d a) : False := by
  classical
  by_cases ac : color a = color c
  · by_cases bd : color b = color d
    · exact h.noAlternating ac bd ab bc cd da
    · rcases h.complete bd with e | e
      · exact h.noTriangle e da ab
      · exact h.noTriangle e bc cd
  · rcases h.complete ac with e | e
    · exact h.noTriangle e cd da
    · exact h.noTriangle e ab bc

theorem shorten {α β : Type} {color : α → β} {E : α → α → Prop}
    (h : Good color E) {a b c d : α} (ab : E a b) (bc : E b c) (cd : E c d) :
    paths E a d := by
  classical
  by_cases ad : color a = color d
  · have bd : color b ≠ color d := fun e => h.different ab (ad.trans e.symm)
    rcases h.complete bd with e | e
    · exact Or.inr ⟨b,ab,e⟩
    · exact (h.noTriangle e bc cd).elim
  · rcases h.complete ad with e | e
    · exact Or.inl e
    · exact (no_four h ab bc cd e).elim

theorem paths_trans {α β : Type} {color : α → β} {E : α → α → Prop}
    (h : Good color E) {a b c : α} (ab : paths E a b) (bc : paths E b c) :
    paths E a c := by
  rcases ab with e | ⟨d,e,f⟩ <;> rcases bc with g | ⟨j,g,k⟩
  · exact Or.inr ⟨b,e,g⟩
  · exact shorten h e g k
  · exact shorten h e f g
  · rcases shorten h e f g with s | ⟨l,s,t⟩
    · exact Or.inr ⟨j,s,k⟩
    · exact shorten h s t k

theorem paths_irrefl {α β : Type} {color : α → β} {E : α → α → Prop}
    (h : Good color E) (a : α) : ¬ paths E a a := by
  rintro (e | ⟨c,e,f⟩)
  · exact h.different e rfl
  · exact h.asymm e f

inductive Color where
  | x | y | z
  deriving DecidableEq

abbrev Vertex (n : Nat) := Color × Fin n

def edge {n : Nat} (A B C : Matrix (Fin n)) (u v : Vertex n) : Prop :=
  match u.1, v.1 with
  | .x, .y => A u.2 v.2
  | .y, .z => B u.2 v.2
  | .x, .z => C u.2 v.2
  | .y, .x => ¬ A v.2 u.2
  | .z, .y => ¬ B v.2 u.2
  | .z, .x => ¬ C v.2 u.2
  | _, _ => False

theorem edge_good {n : Nat} {A B C : Matrix (Fin n)}
    (hA : Ferrers A) (hB : Ferrers B) (hC : Ferrers C)
    (hL : Between (low A B) C) (hH : Between C (high A B)) :
    Good Prod.fst (edge A B C) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ e h
    change u = v at h
    subst v
    cases u <;> exact e
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    cases u <;> cases v <;> simp only [edge] <;>
      first | exact (h rfl).elim | exact Classical.em _ | exact (Classical.em _).symm
  · rintro ⟨u,i⟩ ⟨v,j⟩ e f
    cases u <;> cases v <;> simp only [edge] at e f <;> first | exact e | exact f e | exact e f
  · rintro ⟨u,i⟩ ⟨v,j⟩ ⟨w,k⟩ e f g
    cases u <;> cases v <;> cases w <;> simp only [edge] at e f g <;> try contradiction
    · exact g (hL i k ⟨j,e,f⟩)
    · exact hH i j e ⟨k,g,f⟩
    · exact hH j k f ⟨i,e,g⟩
    · exact f (hL k j ⟨i,g,e⟩)
    · exact e (hL j i ⟨k,f,g⟩)
    · exact hH k i g ⟨j,f,e⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ ⟨w,k⟩ ⟨t,l⟩ uw vt e f g s
    change u = w at uw
    change v = t at vt
    subst w
    subst t
    cases u <;> cases v <;> simp only [edge] at e f g s <;> try contradiction
    · exact no_checker hA e f g s
    · exact no_checker hC e f g s
    · exact no_checker hA f g s e
    · exact no_checker hB e f g s
    · exact no_checker hC f g s e
    · exact no_checker hB f g s e

def vertices (n : Nat) : List (Vertex n) :=
  ([Color.x, Color.y, Color.z] : List Color).flatMap
    (fun c => (List.finRange n).map fun i => (c,i))

theorem mem_vertices {n : Nat} (u : Vertex n) : u ∈ vertices n := by
  rcases u with ⟨c,i⟩
  exact List.mem_flatMap.mpr ⟨c, by cases c <;> simp, List.mem_map_of_mem (List.mem_finRange i)⟩

theorem strict_count {α : Type} (l : List α) (p q : α → Bool)
    (H : ∀ v, v ∈ l → p v = true → q v = true) :
    l.countP p ≤ l.countP q ∧
    ((∃ v, v ∈ l ∧ p v = false ∧ q v = true) → l.countP p < l.countP q) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hI := ih (fun v hv => H v (by simp [hv]))
    have ha := H a (by simp)
    have hle := hI.1
    rw [List.countP_cons, List.countP_cons]
    constructor
    · cases hp : p a <;> cases hq : q a <;> simp_all <;> omega
    · rintro ⟨v,hv,hp,hq⟩
      rcases List.mem_cons.mp hv with equ | mem
      · subst v
        simp [hp,hq]
        omega
      · have hl := hI.2 ⟨v,mem,hp,hq⟩
        cases hp' : p a <;> cases hq' : q a <;> simp_all <;> omega

noncomputable def rank {n : Nat} (A B C : Matrix (Fin n)) (v : Vertex n) : Nat :=
  (vertices n).countP fun u => @decide (paths (edge A B C) u v) (Classical.propDecidable _)

theorem rank_forward {n : Nat} {A B C : Matrix (Fin n)}
    (h : Good Prod.fst (edge A B C)) {u v : Vertex n} (e : edge A B C u v) :
    rank A B C u < rank A B C v := by
  unfold rank
  classical
  apply (strict_count _ _ _ ?_).2
  · exact ⟨u,mem_vertices u,decide_eq_false (paths_irrefl h u),decide_eq_true (Or.inl e)⟩
  · intro w hw p
    exact decide_eq_true (paths_trans h (of_decide_eq_true p) (Or.inl e))

theorem rank_exact {n : Nat} {A B C : Matrix (Fin n)}
    (h : Good Prod.fst (edge A B C)) {u v : Vertex n} (dif : u.1 ≠ v.1) :
    rank A B C u < rank A B C v ↔ edge A B C u v := by
  refine ⟨?_, rank_forward h⟩
  intro e
  rcases h.complete dif with k | k
  · exact k
  · have r := rank_forward h k
    omega

theorem realize {n : Nat} {A B C : Matrix (Fin n)}
    (hA : Ferrers A) (hB : Ferrers B) (hC : Ferrers C)
    (hL : Between (low A B) C) (hH : Between C (high A B)) :
    ∃ x y z, truth x y = A ∧ truth y z = B ∧ truth x z = C := by
  have H := edge_good hA hB hC hL hH
  refine ⟨(fun i => rank A B C (.x,i)),(fun i => rank A B C (.y,i)),(fun i => rank A B C (.z,i)),?_,?_,?_⟩
  · apply matrix_ext
    intro i j
    exact rank_exact H (u := (.x,i)) (v := (.y,j)) (by change Color.x ≠ Color.y; decide)
  · apply matrix_ext
    intro i j
    exact rank_exact H (u := (.y,i)) (v := (.z,j)) (by change Color.y ≠ Color.z; decide)
  · apply matrix_ext
    intro i j
    exact rank_exact H (u := (.x,i)) (v := (.z,j)) (by change Color.x ≠ Color.z; decide)

theorem exact_triples {n : Nat} (A B C : Matrix (Fin n)) :
    (∃ x y z, truth x y = A ∧ truth y z = B ∧ truth x z = C) ↔
      Ferrers A ∧ Ferrers B ∧ Ferrers C ∧
      Between (low A B) C ∧ Between C (high A B) := by
  constructor
  · rintro ⟨x,y,z,rfl,rfl,rfl⟩
    exact ⟨actual_ferrers x y,actual_ferrers y z,actual_ferrers x z,
      actual_low x y z,actual_high x y z⟩
  · rintro ⟨hA,hB,hC,hL,hH⟩
    exact realize hA hB hC hL hH

theorem exact_pair_compatibility {n : Nat} {A B : Matrix (Fin n)}
    (hA : Ferrers A) (hB : Ferrers B) :
    (∃ x y z, truth x y = A ∧ truth y z = B) ↔ Between (low A B) (high A B) := by
  constructor
  · rintro ⟨x,y,z,rfl,rfl⟩ i k h
    exact actual_high x y z i k (actual_low x y z i k h)
  · intro h
    obtain ⟨x,y,z,p,q,_⟩ := realize hA hB (product_ferrers B hA) (fun _ _ a => a) h
    exact ⟨x,y,z,p,q⟩

theorem transitivity_test {n : Nat} (S : Matrix (Fin n) → Prop) :
    (∀ x y z, S (truth x y) → S (truth y z) → S (truth x z)) ↔
      (∀ A B C, Ferrers A → Ferrers B → Ferrers C → Between (low A B) C →
         Between C (high A B) → S A → S B → S C) := by
  constructor
  · intro H A B C hA hB hC hL hH a b
    obtain ⟨x,y,z,p,q,r⟩ := realize hA hB hC hL hH
    exact r ▸ H x y z (p.symm ▸ a) (q.symm ▸ b)
  · intro H x y z a b
    exact H _ _ _ (actual_ferrers x y) (actual_ferrers y z) (actual_ferrers x z)
      (actual_low x y z) (actual_high x y z) a b

end Composition


namespace Composition

def powers {ι : Type} (x : ι → Nat) : Nat → Matrix ι
  | 0 => truth x x
  | k+1 => product (powers x k) (truth x x)

theorem powers_ferrers {ι : Type} (x : ι → Nat) (k : Nat) : Ferrers (powers x k) := by
  induction k with
  | zero => exact actual_ferrers x x
  | succ k ih => exact product_ferrers (truth x x) ih

theorem powers_target_mono {ι : Type} (x : ι → Nat) (k : Nat) {i j l : ι}
    (hjl : x j ≤ x l) (p : powers x k i j) : powers x k i l := by
  cases k with
  | zero => exact Nat.lt_of_lt_of_le p hjl
  | succ k =>
    rcases p with ⟨t,hit,htj⟩
    exact ⟨t,hit,Nat.lt_of_lt_of_le htj hjl⟩

theorem powers_increase {ι : Type} (x : ι → Nat) (k : Nat) {i j : ι}
    (p : powers x k i j) : x i + k + 1 ≤ x j := by
  induction k generalizing j with
  | zero =>
    change x i < x j at p
    omega
  | succ k ih =>
    rcases p with ⟨t,hit,htj⟩
    have a := ih hit
    change x t < x j at htj
    omega

theorem powers_compatible {ι : Type} (x : ι → Nat) (k : Nat) :
    Between (low (powers x k) (truth x x)) (high (powers x k) (truth x x)) := by
  rintro i j ⟨p,hp,hpj⟩ ⟨q,hq,nqj⟩
  change x p < x j at hpj
  change ¬ x q < x j at nqj
  exact hq (powers_target_mono x k (show x p ≤ x q by omega) hp)

theorem powers_accepted {n : Nat} {S : Matrix (Fin n) → Prop}
    (H : ∀ x y z, S (truth x y) → S (truth y z) → S (truth x z))
    {x : Fin n → Nat} (a : S (truth x x)) (k : Nat) : S (powers x k) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    exact (transitivity_test S).1 H _ _ _ (powers_ferrers x k) (actual_ferrers x x)
      (powers_ferrers x (k+1)) (fun _ _ g => g) (powers_compatible x k) ih a

def zeroMatrix {ι : Type} : Matrix ι := fun _ _ => False

theorem excludes_self_iff_zero {n : Nat} {S : Matrix (Fin n) → Prop}
    (H : ∀ x y z, S (truth x y) → S (truth y z) → S (truth x z)) :
    (∀ x, ¬ S (truth x x)) ↔ ¬ S zeroMatrix := by
  constructor
  · intro no z
    apply no (fun _ => 0)
    have h : (zeroMatrix : Matrix (Fin n)) = truth (fun _ => 0) (fun _ => 0) :=
      matrix_ext (fun _ _ => ⟨False.elim, fun k => (Nat.lt_irrefl 0) k⟩)
    exact h ▸ z
  · intro no x hx
    obtain ⟨m,hm⟩ := bounded_coordinate_set x
    have h : powers x m = zeroMatrix := by
      apply matrix_ext
      intro i j
      constructor
      · intro p
        have t := powers_increase x m p
        have s := hm j
        omega
      · exact False.elim
    exact no (h ▸ powers_accepted H hx m)

theorem all_boolean_test {n : Nat} (S : Matrix (Fin n) → Prop) :
    IsOrder S ↔ (¬S zeroMatrix) ∧
      (∀ A B C, Ferrers A → Ferrers B → Ferrers C → Between (low A B) C →
         Between C (high A B) → S A → S B → S C) := by
  constructor
  · intro hs
    exact ⟨(excludes_self_iff_zero hs.2).1 hs.1,(transitivity_test S).1 hs.2⟩
  · rintro ⟨hn,ht⟩
    have h := (transitivity_test S).2 ht
    exact ⟨(excludes_self_iff_zero h).2 hn,h⟩

end Composition


theorem one_coordinate_complete (S : Matrix (Fin 1) → Prop) :
    IsOrder S ↔ ¬ S Composition.zeroMatrix := by
  constructor
  · exact fun h => (Composition.excludes_self_iff_zero h.2).1 h.1
  · intro no
    have admitted : ∀ x y, S (truth x y) → x 0 < y 0 := by
      intro x y a
      apply Classical.byContradiction
      intro h
      apply no
      have e : truth x y = Composition.zeroMatrix := by
        apply matrix_ext
        intro i j
        have hi : i = 0 := Fin.ext (by have t := i.isLt; change i.val = 0; omega)
        have hj : j = 0 := Fin.ext (by have t := j.isLt; change j.val = 0; omega)
        subst i
        subst j
        exact ⟨h,False.elim⟩
      exact e ▸ a
    refine ⟨?_,?_⟩
    · intro x h
      exact (Nat.lt_irrefl _) (admitted x x h)
    · intro x y z a b
      have xy := admitted x y a
      have yz := admitted y z b
      have e : truth x y = truth x z := by
        apply matrix_ext
        intro i j
        have hi : i = 0 := Fin.ext (by have t := i.isLt; change i.val = 0; omega)
        have hj : j = 0 := Fin.ext (by have t := j.isLt; change j.val = 0; omega)
        subst i
        subst j
        exact ⟨fun _ => Nat.lt_trans xy yz,fun _ => xy⟩
      exact e ▸ a

theorem sharp_rank_span (x y z : Nat → Nat) {n : Nat} (hn : 0 < n)
    (xy : ∀ k, k < n → x k < y k)
    (yz : ∀ k, k < n → y k < z k)
    (bridge : ∀ k, k+1 < n → z k ≤ x (k+1)) : x 0 + 2*n ≤ z (n-1) := by
  have accum : ∀ k, k < n → x 0 + 2 * (k+1) ≤ z k := by
    intro k
    induction k with
    | zero =>
      intro kn
      have p := xy 0 kn
      have q := yz 0 kn
      omega
    | succ k ih =>
      intro kn
      have t := ih (show k<n by omega)
      have b := bridge k kn
      have p := xy (k+1) kn
      have q := yz (k+1) kn
      omega
  have h := accum (n-1) (by omega)
  omega

end CrossTuple

#print axioms CrossTuple.cut_ext
#print axioms CrossTuple.matrix_ext
#print axioms CrossTuple.coRect_type
#print axioms CrossTuple.envelope_trans
#print axioms CrossTuple.no_full_empty
#print axioms CrossTuple.kernel_up
#print axioms CrossTuple.kernel_trans
#print axioms CrossTuple.bounded_coordinate_set
#print axioms CrossTuple.kernel_irrefl
#print axioms CrossTuple.kernel_order
#print axioms CrossTuple.candidate_family
#print axioms CrossTuple.le_envelope_of_image
#print axioms CrossTuple.candidate_invariant
#print axioms CrossTuple.positive_dominated
#print axioms CrossTuple.complement_opposite_of_outside
#print axioms CrossTuple.stagger
#print axioms CrossTuple.kernel_maximal
#print axioms CrossTuple.family_recognized
#print axioms CrossTuple.family_injective
#print axioms CrossTuple.selector_comparison
#print axioms CrossTuple.transition
#print axioms CrossTuple.selector_exists
#print axioms CrossTuple.Exotic.a_rank
#print axioms CrossTuple.Exotic.b_rank
#print axioms CrossTuple.Exotic.no_two_steps
#print axioms CrossTuple.Exotic.order
#print axioms CrossTuple.Exotic.three
#print axioms CrossTuple.Exotic.a_realized
#print axioms CrossTuple.Exotic.b_realized
#print axioms CrossTuple.Exotic.path
#print axioms CrossTuple.Exotic.no_lattice_cover
#print axioms CrossTuple.Composition.actual_ferrers
#print axioms CrossTuple.Composition.product_ferrers
#print axioms CrossTuple.Composition.compl_ferrers
#print axioms CrossTuple.Composition.no_checker
#print axioms CrossTuple.Composition.actual_low
#print axioms CrossTuple.Composition.actual_high
#print axioms CrossTuple.Composition.compatible_iff_no_inversion
#print axioms CrossTuple.Composition.no_four
#print axioms CrossTuple.Composition.shorten
#print axioms CrossTuple.Composition.paths_trans
#print axioms CrossTuple.Composition.paths_irrefl
#print axioms CrossTuple.Composition.edge_good
#print axioms CrossTuple.Composition.mem_vertices
#print axioms CrossTuple.Composition.strict_count
#print axioms CrossTuple.Composition.rank_forward
#print axioms CrossTuple.Composition.rank_exact
#print axioms CrossTuple.Composition.realize
#print axioms CrossTuple.Composition.exact_triples
#print axioms CrossTuple.Composition.exact_pair_compatibility
#print axioms CrossTuple.Composition.transitivity_test
#print axioms CrossTuple.Composition.powers_ferrers
#print axioms CrossTuple.Composition.powers_target_mono
#print axioms CrossTuple.Composition.powers_increase
#print axioms CrossTuple.Composition.powers_compatible
#print axioms CrossTuple.Composition.powers_accepted
#print axioms CrossTuple.Composition.excludes_self_iff_zero
#print axioms CrossTuple.Composition.all_boolean_test
#print axioms CrossTuple.one_coordinate_complete
#print axioms CrossTuple.sharp_rank_span
