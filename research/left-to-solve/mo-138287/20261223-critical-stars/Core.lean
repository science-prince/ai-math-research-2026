import Lean

namespace CriticalMO138287

structure Positive where
  surplus : Rat
  ready : Rat
  count : Rat
  neighbors : Rat

structure Rest where
  debt : Rat
  count : Rat
  positiveNeighbors : Rat

def miss (p : Positive) : Rat := p.ready + p.neighbors - p.count
def loose (q : Rest) : Rat := q.debt - q.positiveNeighbors
def sumOn {α : Type} (f : α → Rat) (xs : List α) : Rat := (xs.map f).sum

@[simp] theorem sumOn_nil {α : Type} (f : α → Rat) : sumOn f [] = 0 := rfl
@[simp] theorem sumOn_cons {α : Type} (f : α → Rat) (x : α) (xs : List α) :
    sumOn f (x :: xs) = f x + sumOn f xs := rfl

theorem positive_split (p : Positive) : p.surplus * p.ready -
    p.surplus * p.count = p.surplus * miss p - p.surplus * p.neighbors := by
  unfold miss
  grind

theorem rest_split (q : Rest) :
    q.debt * q.count = loose q * q.count + q.positiveNeighbors * q.count := by
  unfold loose
  grind

theorem positive_sum_split (ps : List Positive) :
    sumOn (fun p => p.surplus * p.ready) ps -
    sumOn (fun p => p.surplus * p.count) ps =
    sumOn (fun p => p.surplus * miss p) ps -
    sumOn (fun p => p.surplus * p.neighbors) ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [sumOn_cons]
    have hp := positive_split p
    grind

theorem rest_sum_split (qs : List Rest) :
    sumOn (fun q => q.debt * q.count) qs =
    sumOn (fun q => loose q * q.count) qs +
    sumOn (fun q => q.positiveNeighbors * q.count) qs := by
  induction qs with
  | nil => simp only [sumOn_nil, Rat.add_zero]
  | cons q qs ih =>
    simp only [sumOn_cons]
    have hq := rest_split q
    grind

theorem exact_deficit (ps : List Positive) (qs : List Rest)
    (cross : sumOn (fun p => p.surplus * p.neighbors) ps =
             sumOn (fun q => q.positiveNeighbors * q.count) qs) :
    sumOn (fun p => p.surplus * p.ready) ps -
      (sumOn (fun p => p.surplus * p.count) ps -
       sumOn (fun q => q.debt * q.count) qs) =
    sumOn (fun p => p.surplus * miss p) ps +
    sumOn (fun q => loose q * q.count) qs := by
  have hp := positive_sum_split ps
  have hq := rest_sum_split qs
  grind

theorem sumOn_nonneg {α : Type} (f : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumOn f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [sumOn_cons]
    exact Rat.add_nonneg (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem sumOn_zero_iff {α : Type} (f : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) :
    sumOn f xs = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (.head _)
    have ht : ∀ y ∈ xs, 0 ≤ f y := fun y hy => h y (.tail _ hy)
    have hsum := sumOn_nonneg f xs ht
    simp only [sumOn_cons, List.mem_cons, forall_eq_or_imp, ← ih ht]
    grind

theorem sumOn_scale {α : Type} (f : α → Rat) (xs : List α) (a : Rat) :
    sumOn (fun x => a * f x) xs = a * sumOn f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOn_cons, ih, Rat.mul_add]

theorem deficit_zero_iff (ps : List Positive) (qs : List Rest)
    (hp : ∀ p ∈ ps, 0 < p.surplus ∧ 0 ≤ miss p)
    (hq : ∀ q ∈ qs, 0 ≤ loose q ∧ 0 ≤ q.count) :
    sumOn (fun p => p.surplus * miss p) ps +
    sumOn (fun q => loose q * q.count) qs = 0 ↔
    (∀ p ∈ ps, miss p = 0) ∧ (∀ q ∈ qs, loose q = 0 ∨ q.count = 0) := by
  have hpn : ∀ p ∈ ps, 0 ≤ p.surplus * miss p := fun p h =>
    Rat.mul_nonneg (by have := (hp p h).1; grind) (hp p h).2
  have hqn : ∀ q ∈ qs, 0 ≤ loose q * q.count := fun q h =>
    Rat.mul_nonneg (hq q h).1 (hq q h).2
  have hps := sumOn_nonneg _ _ hpn
  have hqs := sumOn_nonneg _ _ hqn
  constructor
  · intro h
    have hpz : sumOn (fun p => p.surplus * miss p) ps = 0 := by grind
    have hqz : sumOn (fun q => loose q * q.count) qs = 0 := by grind
    constructor
    · intro p hmem
      have hz := (sumOn_zero_iff _ _ hpn).mp hpz p hmem
      have hh := hp p hmem
      grind
    · intro q hmem
      have hz := (sumOn_zero_iff _ _ hqn).mp hqz q hmem
      grind
  · rintro ⟨hpz, hqz⟩
    rw [(sumOn_zero_iff _ _ hpn).mpr (by
          intro p hmem
          simp [hpz p hmem]),
        (sumOn_zero_iff _ _ hqn).mpr (by
          intro q hmem
          rcases hqz q hmem with h | h <;> simp [h])]
    exact Rat.add_zero 0

theorem proper_arc_witness (g z q : Nat)
    (hg : 0 < g) (hz : z + 1 < g) (hq0 : 0 < q) (hq : q < g) :
    ∃ r, r < g ∧ r ≤ z ∧ z < (r + q) % g := by
  by_cases hqz : z < q
  · refine ⟨0, hg, by omega, ?_⟩
    simpa [Nat.mod_eq_of_lt hq] using hqz
  · by_cases hzg : z + q < g
    · refine ⟨z, by omega, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt hzg]
      omega
    · let r := g - 1 - q
      have hr : r + q = g - 1 := by dsimp [r]; omega
      refine ⟨r, by omega, by omega, ?_⟩
      rw [hr, Nat.mod_eq_of_lt (by omega)]
      omega

theorem proper_arc_trivial_period (g z q : Nat)
    (hg : 0 < g) (hz : z + 1 < g) (hq : q < g)
    (h : ∀ r, r < g → (r ≤ z ↔ (r + q) % g ≤ z)) : q = 0 := by
  by_cases hn : q = 0
  · exact hn
  · obtain ⟨r, hr, hrz, hfar⟩ :=
      proper_arc_witness g z q hg hz (by omega) hq
    have hnear := (h r hr).mp hrz
    omega

theorem full_arc (g z : Nat) (hg : 0 < g) (hz : g - 1 ≤ z) (k : Nat) :
    k % g ≤ z := by
  have h := Nat.mod_lt k hg
  omega

theorem zero_positive_mixture (a b w : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (hw' : w < 1)
    (h : w*a + (1-w)*b = 0) : a = 0 ∧ b = 0 := by
  have h₁ : 0 ≤ w*a := Rat.mul_nonneg (by grind) ha
  have h₂ : 0 ≤ (1-w)*b := Rat.mul_nonneg (by grind) hb
  have fw : 0 < 1-w := by grind
  constructor
  · by_cases e : a = 0
    · exact e
    · have hpos := Rat.mul_pos hw (show 0 < a by grind)
      grind
  · by_cases e : b = 0
    · exact e
    · have hpos := Rat.mul_pos fw (show 0 < b by grind)
      grind

theorem active_leaf_mixture (a c b d w : Rat)
    (h₁ : a ≤ c) (h₂ : b ≤ d)
    (hw : 0 < w) (hw' : w < 1)
    (h : w*a + (1-w)*b = w*c + (1-w)*d) : a = c ∧ b = d := by
  have hh : w*(c-a) + (1-w)*(d-b) = 0 := by grind
  have ⟨ha, hb⟩ := zero_positive_mixture (c-a) (d-b) w
      (by grind) (by grind) hw hw' hh
  grind

theorem centered_deadline_rounding (u : Rat) (n : Nat)
    (hl : (n : Rat) - 1/2 ≤ u) (hh : u ≤ (n : Rat) + 1/2) :
    -(1/2 : Rat) ≤ u - n ∧ u - n ≤ 1/2 := by grind

theorem boundary_discrepancy_identity (p t scheduled letters elapsed planned : Rat)
    (hq : scheduled = t*p - letters) (ht : planned = t - elapsed) :
    scheduled - p*planned = p*elapsed - letters := by grind

theorem positive_edge_exclusion (a b : Rat) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a + b := by grind

theorem debt_charge (d m c : Rat) (h : d ≤ m) (hc : 0 ≤ c) :
    d*c ≤ m*c := Rat.mul_le_mul_of_nonneg_right h hc

#print axioms exact_deficit
#print axioms sumOn_nonneg
#print axioms sumOn_zero_iff
#print axioms sumOn_scale
#print axioms deficit_zero_iff
#print axioms proper_arc_witness
#print axioms proper_arc_trivial_period
#print axioms full_arc
#print axioms zero_positive_mixture
#print axioms active_leaf_mixture
#print axioms centered_deadline_rounding
#print axioms boundary_discrepancy_identity
#print axioms positive_edge_exclusion
#print axioms debt_charge

end CriticalMO138287
