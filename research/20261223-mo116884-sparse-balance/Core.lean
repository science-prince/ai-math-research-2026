import Init

namespace BipSparse

variable {V K : Type}

inductive Walk (E : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Walk E v v
  | cons {u v w : V} : E u v → Walk E v w → Walk E u w

def Proper (E : V → V → Prop) (c : V → Bool) : Prop :=
  ∀ u v, E u v → c u ≠ c v

def flip (c : V → Bool) (tag : V → K) (flags : K → Bool) : V → Bool :=
  fun x => c x ^^ flags (tag x)

def flagsOf (c d : V → Bool) (rep : K → V) : K → Bool :=
  fun k => c (rep k) ^^ d (rep k)

theorem xor_double (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem xor_neq_same (a b f : Bool) (h : a ≠ b) : (a ^^ f) ≠ (b ^^ f) := by
  cases a <;> cases b <;> cases f <;> simp_all

theorem xor_pair_stable (a b c d : Bool)
    (h : a ≠ b) (g : c ≠ d) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem xor_stable_walk {E : V → V → Prop} {c d : V → Bool}
    (hc : Proper E c) (hd : Proper E d) {x y : V} (w : Walk E x y) :
    (c x ^^ d x) = (c y ^^ d y) := by
  induction w with
  | refl _ => rfl
  | cons h _ ih => exact (xor_pair_stable _ _ _ _ (hc _ _ h) (hd _ _ h)).trans ih

theorem flip_proper {E : V → V → Prop} {c : V → Bool} (hc : Proper E c)
    (tag : V → K) (same : ∀ x y, E x y → tag x = tag y) (f : K → Bool) :
    Proper E (flip c tag f) := by
  intro x y h
  unfold flip
  rw [same x y h]
  exact xor_neq_same _ _ _ (hc x y h)

theorem flip_flagsOf {E : V → V → Prop} {c d : V → Bool}
    (hc : Proper E c) (hd : Proper E d) (tag : V → K) (rep : K → V)
    (path : ∀ x, Walk E x (rep (tag x))) : flip c tag (flagsOf c d rep) = d := by
  funext x
  have eq := xor_stable_walk hc hd (path x)
  unfold flip flagsOf
  rw [← eq]
  exact xor_double _ _

theorem flagsOf_flip (c : V → Bool) (tag : V → K) (rep : K → V)
    (h : ∀ k, tag (rep k) = k) (f : K → Bool) : flagsOf c (flip c tag f) rep = f := by
  funext k
  unfold flagsOf flip
  rw [h k]
  exact xor_double _ _

theorem flip_injective (c : V → Bool) (tag : V → K) (rep : K → V)
    (h : ∀ k, tag (rep k) = k) : Function.Injective (flip c tag) := by
  intro a b hab
  rw [← flagsOf_flip c tag rep h a, hab, flagsOf_flip c tag rep h b]

def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).map (false :: ·) ++ (bitWords n).map (true :: ·)

theorem bitWords_count (n : Nat) : (bitWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n h =>
    simp [bitWords, h, Nat.pow_succ, Nat.mul_two]

theorem bitWords_sound {n : Nat} {xs : List Bool} (h : xs ∈ bitWords n) :
    xs.length = n := by
  induction n generalizing xs with
  | zero => simp [bitWords] at h; simp [h]
  | succ n ih =>
    simp only [bitWords, List.mem_append, List.mem_map] at h
    rcases h with ⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩
    · simp [ih hy]
    · simp [ih hy]

theorem bitWords_complete (xs : List Bool) : xs ∈ bitWords xs.length := by
  induction xs with
  | nil => simp [bitWords]
  | cons a xs ih =>
    cases a <;> simp [bitWords, ih]

theorem no_dup_cons_map (b : Bool) (xs : List (List Bool)) (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp [List.nodup_cons, h.1, ih h.2]

theorem bitWords_nodup (n : Nat) : (bitWords n).Nodup := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    rw [bitWords, List.nodup_append]
    refine ⟨no_dup_cons_map _ _ ih, no_dup_cons_map _ _ ih, ?_⟩
    intro a ha b hb h
    subst b
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨u, _, rfl⟩
    rcases hb with ⟨v, _, hv⟩
    cases hv

/-- Left cut originally n+j; remove x left and y right isolates. -/
def feasible (j : Int) (x y d : Nat) : Prop :=
  ∃ t : Nat, t ≤ x+y ∧ -(d : Int) ≤ j-(x : Int)+(t : Int) ∧
                                 j-(x : Int)+(t : Int) ≤ (d : Int)

theorem feasible_iff (j : Int) (x y d : Nat) :
    feasible j x y d ↔ -(y : Int)-(d : Int) ≤ j ∧ j ≤ (x : Int)+(d : Int) := by
  constructor
  · rintro ⟨t, ht, hl, hr⟩
    omega
  · intro ⟨hl,hr⟩
    by_cases h : - (d : Int) ≤ j-(x : Int)
    · exact ⟨0, Nat.zero_le _, by omega, by omega⟩
    · let t := ((x : Int)-j-(d : Int)).toNat
      have ht : (t : Int) = (x : Int)-j-(d : Int) := by
        dsimp [t]
        omega
      exact ⟨t, by omega, by omega, by omega⟩

def gap (j : Int) (x y : Nat) : Nat :=
  (max 0 (max (j-(x : Int)) (-(y : Int)-j))).toNat

theorem gap_le_iff (j : Int) (x y d : Nat) : gap j x y ≤ d ↔ feasible j x y d := by
  rw [feasible_iff]
  unfold gap
  have h : 0 ≤ max 0 (max (j-(x : Int)) (-(y : Int)-j)) := by omega
  omega

theorem gap_zero_iff (j : Int) (x y : Nat) :
    gap j x y = 0 ↔ -(y : Int) ≤ j ∧ j ≤ (x : Int) := by
  have h := gap_le_iff j x y 0
  rw [feasible_iff] at h
  simpa using h

theorem gap_pos_iff (j : Int) (x y d : Nat) (hd : 0 < d) :
    gap j x y = d ↔ j = (x : Int)+(d : Int) ∨ j = -(y : Int)-(d : Int) := by
  have h := gap_le_iff j x y d
  have g := gap_le_iff j x y (d-1)
  rw [feasible_iff] at h g
  omega

theorem positive_endpoints_distinct (x y d : Nat) (hd : 0 < d) :
    (x : Int)+(d : Int) ≠ -(y : Int)-(d : Int) := by omega

theorem feasible_interval_length (j : Int) (x y d : Nat) :
    feasible j x y d ↔
      ∃ k : Nat, k < x+y+2*d+1 ∧ j = -(y : Int)-(d : Int)+(k : Int) := by
  rw [feasible_iff]
  constructor
  · rintro ⟨hl, hr⟩
    let k := (j+(y : Int)+(d : Int)).toNat
    have hk : (k : Int) = j+(y : Int)+(d : Int) := by
      dsimp [k]
      omega
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k,hk,rfl⟩
    omega

theorem feasible_interval_injective (y d : Nat) :
    Function.Injective (fun k : Nat => -(y : Int)-(d : Int)+(k : Int)) := by
  intro k l h
  change -(y : Int)-(d : Int)+(k : Int) = -(y : Int)-(d : Int)+(l : Int) at h
  omega

theorem flipped_cut_model (j : Int) (x y d : Nat) :
    feasible (-j) y x d ↔ feasible j x y d := by
  rw [feasible_iff, feasible_iff]
  omega

theorem flipped_gap_model (j : Int) (x y : Nat) : gap (-j) y x = gap j x y := by
  apply Nat.le_antisymm
  · apply (gap_le_iff _ _ _ _).mpr
    rw [flipped_cut_model]
    exact (gap_le_iff _ _ _ _).mp (Nat.le_refl _)
  · apply (gap_le_iff _ _ _ _).mpr
    exact (flipped_cut_model j x y _).mp ((gap_le_iff _ _ _ _).mp (Nat.le_refl _))

theorem isolated_forbidden_count (r s a b : Nat) :
    r*s+r*b+a*s = r*(s+b)+a*s := by
  simp [Nat.mul_add, Nat.add_assoc]

theorem boundary_count (r s a b : Nat) :
    r*(b+s)+s*(a+r) = r*b+s*a+2*(r*s) := by
  simp [Nat.mul_add, Nat.two_mul, Nat.mul_comm s r]
  omega

theorem rectangle_after_conditioning (a b r s : Nat) :
    (a+r)*(b+s) = a*b+(r*s+r*b+a*s) := by
  simp [Nat.add_mul, Nat.mul_add]
  omega

theorem cut_lower (r s a b m : Nat) (ha : m ≤ a+r) (hb : m ≤ b+s) :
    (r+s)*m ≤ r*b+s*a+2*(r*s) := by
  have h₁ := Nat.mul_le_mul_left r hb
  have h₂ := Nat.mul_le_mul_left s ha
  rw [← boundary_count]
  simpa [Nat.add_mul] using Nat.add_le_add h₁ h₂

theorem cross_product_upper (r s : Nat) : 4*(r*s) ≤ (r+s)*(r+s) := by
  have hc : r*r+s*s+2*(r*s) = (r+s)*(r+s) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm s r]
    omega
  by_cases h : r ≤ s
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add] at hc ⊢
    omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ r by omega)
    simp only [Nat.add_mul, Nat.mul_add] at hc ⊢
    omega

end BipSparse

#print axioms BipSparse.xor_double
#print axioms BipSparse.xor_neq_same
#print axioms BipSparse.xor_pair_stable
#print axioms BipSparse.xor_stable_walk
#print axioms BipSparse.flip_proper
#print axioms BipSparse.flip_flagsOf
#print axioms BipSparse.flagsOf_flip
#print axioms BipSparse.flip_injective
#print axioms BipSparse.bitWords_count
#print axioms BipSparse.bitWords_sound
#print axioms BipSparse.bitWords_complete
#print axioms BipSparse.no_dup_cons_map
#print axioms BipSparse.bitWords_nodup
#print axioms BipSparse.feasible_iff
#print axioms BipSparse.gap_le_iff
#print axioms BipSparse.gap_zero_iff
#print axioms BipSparse.gap_pos_iff
#print axioms BipSparse.positive_endpoints_distinct
#print axioms BipSparse.feasible_interval_length
#print axioms BipSparse.feasible_interval_injective
#print axioms BipSparse.flipped_cut_model
#print axioms BipSparse.flipped_gap_model
#print axioms BipSparse.isolated_forbidden_count
#print axioms BipSparse.boundary_count
#print axioms BipSparse.rectangle_after_conditioning
#print axioms BipSparse.cut_lower
#print axioms BipSparse.cross_product_upper
