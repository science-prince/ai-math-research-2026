import Init

/-! The computational census is external. This module checks the list- and
    bit-level implications used by that census in Lean's ordinary kernel. -/

namespace A399821ShapeCensus

def Chain (d : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ b ≤ a + d ∧ Chain d (b :: t)

def Miss (p r : Nat) (a : List Nat) : Prop := ∀ x ∈ a, x % p ≠ r

def keep (p r : Nat) (a : List Nat) : List Nat :=
  a.filter fun x => decide (x % p ≠ r)

theorem keep_sublist (p r : Nat) (a : List Nat) : (keep p r a).Sublist a :=
  List.filter_sublist

theorem miss_hereditary {p r : Nat} {a b : List Nat}
    (h : a.Sublist b) (hb : Miss p r b) : Miss p r a := by
  intro x hx
  exact hb x (h.subset hx)

theorem miss_keep_self {p r : Nat} {a : List Nat}
    (h : Miss p r a) : keep p r a = a := by
  unfold keep
  exact List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))

theorem sublist_kept {p r : Nat} {t a : List Nat}
    (ha : t.Sublist a) (ht : Miss p r t) : t.Sublist (keep p r a) := by
  have h := ha.filter (fun x => decide (x % p ≠ r))
  change (keep p r t).Sublist (keep p r a) at h
  rwa [miss_keep_self ht] at h

theorem below_floor {t a : List Nat} {f : Nat}
    (hs : t.Sublist a) (hf : a.length < f) : t.length < f :=
  Nat.lt_of_le_of_lt hs.length_le hf

theorem proper_growth {t a : List Nat} (hs : t.Sublist a)
    (hne : t ≠ a) : t.length < a.length := by
  rcases Nat.lt_or_ge t.length a.length with h | h
  · exact h
  · exact False.elim (hne (hs.eq_of_length_le h))

theorem head_is_lower {d a : Nat} {t : List Nat}
    (h : Chain d (a :: t)) : ∀ x ∈ a :: t, a ≤ x := by
  induction t generalizing a with
  | nil =>
      intro x hx
      have hxa : x = a := by simpa using hx
      omega
  | cons b bs ih =>
      change a < b ∧ b ≤ a + d ∧ Chain d (b :: bs) at h
      intro x hx
      rcases List.mem_cons.mp hx with h_eq | h_mem
      · omega
      · exact Nat.le_trans (Nat.le_of_lt h.1) (ih h.2.2 x h_mem)

theorem no_cross_from_left {d l r a : Nat} {t : List Nat} (hgap : l + d < r)
    (h : Chain d (a :: t)) (ha : a ≤ l)
    (hside : ∀ x ∈ a :: t, x ≤ l ∨ r ≤ x) : ∀ x ∈ a :: t, x ≤ l := by
  induction t generalizing a with
  | nil =>
      intro x hx
      have hxa : x = a := by simpa using hx
      omega
  | cons b bs ih =>
      change a < b ∧ b ≤ a + d ∧ Chain d (b :: bs) at h
      have hbl : b ≤ l := by
        rcases hside b (by simp) with h0 | h0
        · exact h0
        · omega
      intro x hx
      rcases List.mem_cons.mp hx with h_eq | h_mem
      · omega
      · exact ih h.2.2 hbl (fun y hy => hside y (List.mem_cons_of_mem _ hy)) x h_mem

theorem separated_component {d l r : Nat} {t : List Nat} (hgap : l + d < r)
    (h : Chain d t) (hside : ∀ x ∈ t, x ≤ l ∨ r ≤ x) :
    (∀ x ∈ t, x ≤ l) ∨ (∀ x ∈ t, r ≤ x) := by
  cases t with
  | nil => exact Or.inl (by simp)
  | cons a t =>
      rcases hside a (by simp) with hleft | hright
      · exact Or.inl (no_cross_from_left hgap h hleft hside)
      · exact Or.inr (fun x hx => Nat.le_trans hright (head_is_lower h x hx))

theorem span_le {t a : List Nat} {u v l r : Nat}
    (ht : t.Sublist a) (hu : u ∈ t) (hv : v ∈ t)
    (hl : ∀ x ∈ a, l ≤ x) (hr : ∀ x ∈ a, x ≤ r) : v - u ≤ r - l := by
  have hu' := hl u (ht.subset hu)
  have hv' := hr v (ht.subset hv)
  omega

theorem nearby_different_residue {p d a b : Nat} (hp : d < p) (hab : a < b)
    (hd : b ≤ a + d) : a % p ≠ b % p := by
  intro h
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  have hq : a / p < b / p := by
    rcases Nat.lt_or_ge (a / p) (b / p) with hq | hn
    · exact hq
    · have hm := Nat.mul_le_mul_left p hn
      omega
  have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at hm
  omega

theorem shift_omitted {p r z a : Nat} (h : (r + z) % p = 0)
    (ha : a % p ≠ r % p) : (a + z) % p ≠ 0 := by
  intro hzero
  have hz : (a % p + z % p) % p = (r % p + z % p) % p := by
    rw [← Nat.add_mod, ← Nat.add_mod, hzero, h]
  have hp : p ≠ 0 := by
    intro hp0
    simp [hp0] at hzero h ha
    omega
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  have ha' := Nat.mod_lt a hpos
  have hr' := Nat.mod_lt r hpos
  have ha'' := Nat.mod_add_div (a % p + z % p) p
  have hr'' := Nat.mod_add_div (r % p + z % p) p
  rcases Nat.lt_trichotomy ((a % p + z % p) / p) ((r % p + z % p) / p) with hq | hq | hq
  · have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hm
    omega
  · rw [hq] at ha''
    omega
  · have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at hm
    omega

def Lit (m d x : Nat) : Prop := ∃ y, y ≤ x ∧ x < y + d ∧ m.testBit y = true

theorem lit_zero (m x : Nat) : ¬ Lit m 0 x := by
  rintro ⟨y, hy, hx, _⟩
  omega

theorem lit_one (m x : Nat) : Lit m 1 x ↔ m.testBit x = true := by
  constructor
  · rintro ⟨y, hy, hx, h⟩
    have he : y = x := by omega
    exact he ▸ h
  · intro h
    exact ⟨x, Nat.le_refl _, Nat.lt_succ_self _, h⟩

theorem lit_add (m a b x : Nat) :
    Lit m (a + b) x ↔ Lit m a x ∨ (a ≤ x ∧ Lit m b (x - a)) := by
  constructor
  · rintro ⟨y, hy, hx, hyb⟩
    by_cases h : x < y + a
    · exact Or.inl ⟨y, hy, h, hyb⟩
    · exact Or.inr ⟨by omega, y, by omega, by omega, hyb⟩
  · rintro (⟨y, hy, hx, hyb⟩ | ⟨hax, y, hy, hx, hyb⟩)
    · exact ⟨y, hy, by omega, hyb⟩
    · exact ⟨y, by omega, by omega, hyb⟩

theorem lit_mask_join {m maskA maskB a b : Nat}
    (hA : ∀ x, (maskA.testBit x = true) ↔ Lit m a x)
    (hB : ∀ x, (maskB.testBit x = true) ↔ Lit m b x)
    (x : Nat) :
    ((maskA ||| (maskB <<< a)).testBit x = true) ↔ Lit m (a + b) x := by
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, hA, hB, lit_add]

theorem halo_merge {a b d : Nat} (hd : b ≤ a + d) :
    ¬ ∃ x, a ≤ x ∧ x < b ∧ a + d ≤ x := by
  rintro ⟨x, ha, hb, hd'⟩
  omega

theorem halo_first_hole {a b d : Nat} (h : a + d < b) :
    ∃ x, a ≤ x ∧ x < b ∧ ¬ x < a + d := by
  exact ⟨a+d,by omega,h,by omega⟩

#print axioms keep_sublist
#print axioms miss_hereditary
#print axioms miss_keep_self
#print axioms sublist_kept
#print axioms below_floor
#print axioms proper_growth
#print axioms head_is_lower
#print axioms no_cross_from_left
#print axioms separated_component
#print axioms span_le
#print axioms nearby_different_residue
#print axioms shift_omitted
#print axioms lit_zero
#print axioms lit_one
#print axioms lit_add
#print axioms lit_mask_join
#print axioms halo_merge
#print axioms halo_first_hole
end A399821ShapeCensus
