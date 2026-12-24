import Lean

/-!
Algebraic core for the interval-return law of the Boole map.
This proof is over any Lean.Grind ordered field with specified positive inverse branches.
It imports only Lean. It is not a proof of unboundedness for x0=2 and does not
formalize the measure-theoretic limit steps.
-/
namespace BooleExcursion

open Lean.Grind Std

variable {K : Type} [Field K] [LE K] [LT K]
  [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

def step (x : K) : K := x - x⁻¹

theorem inv_pos {x : K} (hx : 0 < x) : 0 < x⁻¹ := by
  have hn : x ≠ 0 := by grind
  have he := Field.mul_inv_cancel hn
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  by_cases h : (0 : K) < x⁻¹
  · exact h
  · have hl : x⁻¹ ≤ 0 := by grind
    have hh : (0 : K) ≤ x * (-x⁻¹) := by
      apply OrderedRing.mul_nonneg
      · grind
      · grind
    rw [Ring.mul_neg, he] at hh
    grind

theorem inv_antitone {x y : K} (hx : 0 < x) (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := by grind
  have hxn : x ≠ 0 := by grind
  have hyn : y ≠ 0 := by grind
  have hp : 0 ≤ x⁻¹ * y⁻¹ := OrderedRing.mul_nonneg
    (Std.le_of_lt (inv_pos hx)) (Std.le_of_lt (inv_pos hy))
  have hm : (0 : K) ≤ (y - x) * (x⁻¹ * y⁻¹) :=
    OrderedRing.mul_nonneg (by grind) hp
  have hxe := Field.mul_inv_cancel hxn
  have hye := Field.mul_inv_cancel hyn
  have he : (y - x) * (x⁻¹ * y⁻¹) = x⁻¹ - y⁻¹ := by grind
  rw [he] at hm
  grind

theorem step_lt {x y : K} (hx : 0 < x) (hxy : x < y) : step x < step y := by
  have ha := inv_antitone hx (Std.le_of_lt hxy)
  unfold step
  grind

theorem step_le_iff {x y : K} (hx : 0 < x) (hy : 0 < y) :
    step x ≤ step y ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hlt : y < x := by grind
      have hs := step_lt hy hlt
      grind
  · intro h
    have ha := inv_antitone hx h
    unfold step
    grind

theorem step_inv (x : K) : step x⁻¹ = -step x := by
  unfold step
  rw [Field.inv_inv]
  grind

theorem step_symm (x : K) : step (-x) = -step x := by
  unfold step
  rw [Field.inv_neg]
  grind

theorem step_one : step (1 : K) = 0 := by
  simp [step, Field.inv_one, AddCommGroup.sub_eq_add_neg, AddCommGroup.add_neg_cancel]

theorem step_sq (x : K) (hx : x ≠ 0) :
    step x ^ (2 : Nat) = x ^ (2 : Nat) - 2 + (x⁻¹) ^ (2 : Nat) := by
  have he := Field.mul_inv_cancel hx
  unfold step
  grind

def outside : Nat → K → Prop
  | 0, _ => True
  | k+1, z => 1 ≤ z ∧ outside k (step z)

variable (q : Nat → K)
  (q0 : q 0 = 1) (qpos : ∀ n, 0 < q n)
  (qstep : ∀ n, step (q (n+1)) = q n)

include q0 qpos qstep in
theorem one_le_q (n : Nat) : 1 ≤ q n := by
  induction n with
  | zero => grind
  | succ n ih =>
    have hs := qstep n
    have hp := inv_pos (qpos (n+1))
    unfold step at hs
    grind

include q0 qpos qstep in
theorem outside_iff (n : Nat) (z : K) :
    outside (n+1) z ↔ q n ≤ z := by
  induction n generalizing z with
  | zero => simp [outside, q0]
  | succ n ih =>
    change (1 ≤ z ∧ outside (n+1) (step z)) ↔ q (n+1) ≤ z
    rw [ih, ← qstep n]
    have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
    have hq := one_le_q q q0 qpos qstep (n+1)
    constructor
    · intro ⟨hz,h⟩
      exact (step_le_iff (qpos (n+1)) (by grind)).mp h
    · intro h
      have hz : 1 ≤ z := by grind
      exact ⟨hz, (step_le_iff (qpos (n+1)) (by grind)).mpr h⟩

include q0 qpos qstep in
theorem exact_tail_cut (n : Nat) {x : K} (hx : 0 < x) :
    outside (n+1) (-step x) ↔ x ≤ (q (n+1))⁻¹ := by
  rw [outside_iff q q0 qpos qstep, ← qstep n]
  have hp := inv_pos (qpos (n+1))
  rw [← step_le_iff hx hp, step_inv]
  grind

include qpos qstep in
theorem sq_clock (n : Nat) :
    (q (n+1)) ^ (2 : Nat) = (q n) ^ (2 : Nat) + 2 - ((q (n+1))⁻¹)^ (2 : Nat) := by
  have he := step_sq (q (n+1)) (by have := qpos (n+1); grind)
  rw [qstep n] at he
  grind

include q0 qpos qstep in
theorem sq_enclosure (n : Nat) :
    (n : K) + 1 ≤ (q n)^ (2 : Nat) ∧ (q n)^ (2 : Nat) ≤ 2*(n : K)+1 := by
  induction n with
  | zero => simp [q0, Semiring.natCast_zero]; grind
  | succ n ih =>
    have hc := sq_clock q qpos qstep n
    have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
    have ha := inv_antitone h₁ (one_le_q q q0 qpos qstep (n+1))
    rw [Field.inv_one] at ha
    have hb := Std.le_of_lt (inv_pos (qpos (n+1)))
    have ht := OrderedRing.mul_nonneg hb hb
    have hz := OrderedRing.mul_nonneg hb (show (0 : K) ≤ 1 - (q (n+1))⁻¹ by grind)
    have : ((n+1 : Nat) : K) = (n : K)+1 := Semiring.natCast_succ n
    grind

theorem branch_weight_telescopes {d w : Nat → K} (h : ∀ n, w n = d n - d (n+1))
    (a k : Nat) : (List.range k |>.map (fun n => w (a+n))).foldl (·+·) 0 = d a - d (a+k) := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h]
    have hh : a+(k+1) = (a+k)+1 := by omega
    rw [hh]
    grind


def rootBranch (y s : K) : K := (y+s)/2

theorem rootBranch_pos {y s : K} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (hss : s^(2 : Nat) = y^(2 : Nat) + 4) : 0 < rootBranch y s := by
  have hy2 := OrderedRing.mul_nonneg hy hy
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hspos : 0 < s := by
    by_cases h : s = 0
    · grind
    · grind
  unfold rootBranch
  grind

theorem rootBranch_correct {y s : K} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (hss : s^(2 : Nat) = y^(2 : Nat) + 4) : step (rootBranch y s) = y := by
  have hp := rootBranch_pos hy hs hss
  have hz : rootBranch y s ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hz
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hquad : rootBranch y s * (rootBranch y s - y) = 1 := by
    unfold rootBranch
    grind
  unfold step
  grind

noncomputable def mag (x : K) : K := by
  classical
  exact if (0 : K) ≤ x then x else -x

theorem mag_neg (x : K) : mag (-x) = mag x := by
  classical
  unfold mag
  split <;> split <;> grind

theorem step_mag_nonnegative {x : K} (hx : 1 ≤ x) : 0 ≤ step x := by
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hxp : 0 < x := by grind
  have hh := (step_le_iff h₁ hxp).mpr hx
  simpa [step_one] using hh

theorem mag_of_step_outer {x : K} (hx : 1 ≤ mag x) :
    mag (step x) = step (mag x) := by
  classical
  have hp := step_mag_nonnegative hx
  have h : mag (step (mag x)) = step (mag x) := by
    change (if 0 ≤ step (mag x) then step (mag x) else -step (mag x)) = step (mag x)
    exact if_pos hp
  by_cases hxx : (0 : K) ≤ x
  · simpa [show mag x = x by simp [mag,hxx]] using h
  · rw [show mag x = -x by simp [mag,hxx]] at h ⊢
    simpa [step_symm, mag_neg] using h

theorem mag_of_step_inner {x : K} (hx : 0 < x) (hux : x ≤ 1) :
    mag (step x) = -step x := by
  classical
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hh := (step_le_iff hx h₁).mpr hux
  rw [step_one] at hh
  by_cases h : 0 ≤ step x
  · have hz : step x = 0 := by grind
    simp [mag,hz,AddCommGroup.neg_zero]
  · simp [mag,h]

def outsideSigned : Nat → K → Prop
  | 0, _ => True
  | n+1, z => 1 ≤ mag z ∧ outsideSigned n (step z)

theorem outsideSigned_eq (n : Nat) (z : K) :
    outsideSigned n z ↔ outside n (mag z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (1 ≤ mag z ∧ outsideSigned n (step z)) ↔
      (1 ≤ mag z ∧ outside n (step (mag z)))
    by_cases h : 1 ≤ mag z
    · rw [ih, mag_of_step_outer h]
    · simp [h]

include q0 qpos qstep in
theorem true_tail_cut (n : Nat) {x : K} (hx : 0 < x) (hux : x ≤ 1) :
    outsideSigned (n+1) (step x) ↔ x ≤ (q (n+1))⁻¹ := by
  rw [outsideSigned_eq, mag_of_step_inner hx hux]
  exact exact_tail_cut q q0 qpos qstep n hx

theorem local_derivative_weight (z d : K) (hz : 0 < z) :
    let dp := d*z^(2 : Nat)/(1+z^(2 : Nat))
    d-dp = dp/z^(2 : Nat) := by
  dsimp
  have h₁ : (0 : K) < 1 := OrderedRing.zero_lt_one
  have ht := OrderedRing.mul_lt_mul_of_pos_left (a := 0) (b := z) (c := z) hz hz
  rw [Semiring.mul_zero] at ht
  have hz3 : (1 + z^(2 : Nat)) ≠ 0 := by grind
  have h2n : z^(2 : Nat) ≠ 0 := by grind
  grind


#print axioms inv_pos
#print axioms inv_antitone
#print axioms step_lt
#print axioms step_le_iff
#print axioms step_inv
#print axioms step_symm
#print axioms step_one
#print axioms step_sq
#print axioms one_le_q
#print axioms outside_iff
#print axioms exact_tail_cut
#print axioms sq_clock
#print axioms sq_enclosure
#print axioms branch_weight_telescopes
#print axioms rootBranch_pos
#print axioms rootBranch_correct
#print axioms mag_neg
#print axioms step_mag_nonnegative
#print axioms mag_of_step_outer
#print axioms mag_of_step_inner
#print axioms outsideSigned_eq
#print axioms true_tail_cut
#print axioms local_derivative_weight

end BooleExcursion
