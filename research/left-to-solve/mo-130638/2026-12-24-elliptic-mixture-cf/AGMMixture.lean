import Lean

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

namespace AGMMixture

open Lean.Grind
universe u v
variable {R : Type u} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {A : Type v}

def sum (f : A→R) : List A → R
  | [] => 0
  | x::xs => f x+sum f xs

theorem sum_nonneg (f : A→R) (xs : List A) (h : ∀ x∈xs, 0≤f x) : 0≤sum f xs := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [sum]
    grind

theorem sum_pos_of_head (f : A→R) (x : A) (xs : List A) (hx : 0<f x) (h : ∀ x∈xs, 0≤f x) :
    0<sum f (x::xs) := by
  have ht := sum_nonneg f xs h
  simp only [sum]
  grind

structure PhaseRow (R : Type u) where
  level : R
  real : R
  imag : R

def phaseTerm (a b : PhaseRow R) : R :=
  (b.level-a.level)*(a.real*b.imag-b.real*a.imag)

def triangular (f : A→A→R) : List A → R
  | [] => 0
  | x::xs => sum (f x) xs + triangular f xs

theorem triangular_nonneg (f : A→A→R) (xs : List A)
    (h : xs.Pairwise (fun a b => 0≤f a b)) :
    0≤triangular f xs := by
  induction xs with
  | nil => simp [triangular]
  | cons x xs ih =>
    have ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have ht := ih h₂
    have hl := sum_nonneg (f x) xs h₁
    simp only [triangular]
    grind

theorem phase_linear (a : PhaseRow R) (xs : List (PhaseRow R)) :
    sum (phaseTerm a) xs =
      a.real*sum (fun b => b.level*b.imag) xs -
        a.imag*sum (fun b => b.level*b.real) xs -
        (a.level*a.real)*sum PhaseRow.imag xs +
        (a.level*a.imag)*sum PhaseRow.real xs := by
  induction xs with
  | nil => simp only [sum]; grind
  | cons x xs ih =>
    simp only [sum,ih,phaseTerm]
    grind

theorem phase_det (xs : List (PhaseRow R)) :
    triangular phaseTerm xs =
      sum (fun b => b.level*b.imag) xs * sum PhaseRow.real xs -
      sum (fun b => b.level*b.real) xs * sum PhaseRow.imag xs := by
  induction xs with
  | nil => simp only [triangular,sum]; grind
  | cons x xs ih =>
    rw [triangular,ih,phase_linear]
    simp only [sum]
    grind

theorem phase_det_nonneg (xs : List (PhaseRow R))
    (h : xs.Pairwise (fun a b => a.level≤b.level ∧ a.imag*b.real≤a.real*b.imag)) :
    0≤sum (fun b => b.level*b.imag) xs * sum PhaseRow.real xs -
      sum (fun b => b.level*b.real) xs * sum PhaseRow.imag xs := by
  rw [← phase_det]
  apply triangular_nonneg
  exact h.imp (fun hx => OrderedRing.mul_nonneg (show 0≤_ by have := hx.1; grind)
    (show 0≤_ by have := hx.2; grind))

structure Atom (R : Type u) where
  site : R
  weight : R

def moment (xs : List (Atom R)) (n : Nat) : R :=
  sum (fun a => a.weight*a.site^n) xs

def weightedMoment (xs : List (Atom R)) (n k : Nat) : R :=
  sum (fun a => a.weight*(1-a.site)^k*a.site^n) xs

def differences (f : Nat→R) : Nat → Nat → R
  | 0 => f
  | k+1 => fun n => differences f k n-differences f k (n+1)

theorem moment_difference_step (xs : List (Atom R)) (n k : Nat) :
    weightedMoment xs n k-weightedMoment xs (n+1) k =
      weightedMoment xs n (k+1) := by
  induction xs with
  | nil => simp only [weightedMoment,sum]; grind
  | cons x xs ih =>
    simp only [weightedMoment,sum,Semiring.pow_succ]
    change weightedMoment xs n k-weightedMoment xs (n+1) k =
      weightedMoment xs n (k+1) at ih
    unfold weightedMoment at ih
    grind

theorem alternating_differences (xs : List (Atom R)) (n k : Nat) :
    differences (moment xs) k n=weightedMoment xs n k := by
  induction k generalizing n with
  | zero =>
    simp [differences,moment,weightedMoment,Semiring.pow_zero,Semiring.mul_one]
  | succ k ih =>
    change differences (moment xs) k n-differences (moment xs) k (n+1)=weightedMoment xs n (k+1)
    rw [ih n,ih (n+1),moment_difference_step]

theorem pow_nonnegative (a : R) (h : 0≤a) (n : Nat) : 0≤a^n := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using (OrderedRing.zero_le_one (R:=R))
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih h

theorem pow_positive (a : R) (h : 0<a) (n : Nat) : 0<a^n := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using (OrderedRing.zero_lt_one (R:=R))
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih h

theorem mixture_complete_monotone (xs : List (Atom R))
    (h : ∀ a∈xs, 0≤a.weight ∧ 0≤a.site ∧ a.site≤1)
    (n k : Nat) : 0≤differences (moment xs) k n := by
  rw [alternating_differences]
  apply sum_nonneg
  intro a ha
  have h' := h a ha
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h'.1
    (pow_nonnegative _ (show 0≤1-a.site by have := h'.2.2; grind) k))
    (pow_nonnegative _ h'.2.1 n)

theorem mixture_complete_monotone_strict (a : Atom R) (xs : List (Atom R))
    (ha : 0<a.weight ∧ 0<a.site ∧ a.site<1)
    (h : ∀ b∈xs, 0≤b.weight ∧ 0≤b.site ∧ b.site≤1)
    (n k : Nat) : 0<differences (moment (a::xs)) k n := by
  rw [alternating_differences]
  apply sum_pos_of_head
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos ha.1
      (pow_positive _ (show 0<1-a.site by have := ha.2.2; grind) k))
      (pow_positive _ ha.2.1 n)
  · intro b hb
    have h' := h b hb
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h'.1
      (pow_nonnegative _ (show 0≤1-b.site by have := h'.2.2; grind) k))
      (pow_nonnegative _ h'.2.1 n)

def crossMomentTerm (n : Nat) (a b : Atom R) : R :=
  (a.weight*a.site^n)*(b.weight*b.site^n)*(a.site-b.site)*(a.site-b.site)

theorem moments_quadratic (a : Atom R) (xs : List (Atom R)) (n : Nat) :
    sum (crossMomentTerm n a) xs =
      (a.weight*a.site^n)*(a.site*a.site*moment xs n-
                           2*a.site*moment xs (n+1)+moment xs (n+2)) := by
  induction xs with
  | nil => simp only [sum,moment]; grind
  | cons b xs ih =>
    simp only [crossMomentTerm,sum,moment,ih,Semiring.pow_succ]
    grind

theorem moment_logconvex_det (xs : List (Atom R)) (n : Nat) :
    triangular (crossMomentTerm n) xs =
      moment xs n*moment xs (n+2)-moment xs (n+1)*moment xs (n+1) := by
  induction xs with
  | nil => simp only [triangular,moment,sum]; grind
  | cons b xs ih =>
    rw [triangular,ih,moments_quadratic]
    simp only [moment,sum,Semiring.pow_succ]
    grind

theorem mixture_logconvex (xs : List (Atom R)) (h : ∀ a∈xs, 0≤a.weight ∧ 0≤a.site)
    (n : Nat) : moment xs (n+1)*moment xs (n+1)≤moment xs n*moment xs (n+2) := by
  have aux : ∀ (ys : List (Atom R)), (∀ a∈ys, 0≤a.weight ∧ 0≤a.site) →
      ys.Pairwise (fun a b => 0≤crossMomentTerm n a b) := by
    intro ys hy
    induction ys with
    | nil => exact List.Pairwise.nil
    | cons a ys ih =>
      refine List.pairwise_cons.mpr ⟨?_,ih (fun b hb => hy b (List.mem_cons_of_mem _ hb))⟩
      intro b hb
      have h₁ := hy a List.mem_cons_self
      have h₂ := hy b (List.mem_cons_of_mem _ hb)
      have h₃ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₁.1 (pow_nonnegative _ h₁.2 n))
        (OrderedRing.mul_nonneg h₂.1 (pow_nonnegative _ h₂.2 n))
      have h₄ : 0≤ (a.site-b.site)*(a.site-b.site) := by
        simpa [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using
          (OrderedRing.sq_nonneg (a:=a.site-b.site))
      have h₅ := OrderedRing.mul_nonneg h₃ h₄
      unfold crossMomentTerm
      grind
  have ht := triangular_nonneg (crossMomentTerm n) xs (aux xs h)
  rw [moment_logconvex_det] at ht
  grind


theorem first_pair_pos (f : A→A→R) (a b : A) (xs : List A)
    (hh : 0<f a b) (h : (a::b::xs).Pairwise (fun u v => 0≤f u v)) :
    0<triangular f (a::b::xs) := by
  have ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
  have hf := sum_pos_of_head (f a) b xs hh (fun y hy => h₁ y (List.mem_cons_of_mem _ hy))
  have ht := triangular_nonneg f (b::xs) h₂
  rw [triangular]
  grind

theorem phase_det_strict (a b : PhaseRow R) (xs : List (PhaseRow R))
    (h : (a::b::xs).Pairwise (fun a b => a.level≤b.level ∧ a.imag*b.real≤a.real*b.imag))
    (ha : a.level<b.level) (hb : a.imag*b.real<a.real*b.imag) :
    0<sum (fun b => b.level*b.imag) (a::b::xs) * sum PhaseRow.real (a::b::xs) -
      sum (fun b => b.level*b.real) (a::b::xs) * sum PhaseRow.imag (a::b::xs) := by
  rw [← phase_det]
  apply first_pair_pos
  · unfold phaseTerm
    exact OrderedRing.mul_pos (by grind) (by grind)
  · exact h.imp (fun hp => OrderedRing.mul_nonneg (show 0≤_ by have := hp.1; grind)
      (show 0≤_ by have := hp.2; grind))

theorem cross_term_nonnegative (a b : Atom R) (n : Nat)
    (ha : 0≤a.weight ∧ 0≤a.site) (hb : 0≤b.weight ∧ 0≤b.site) :
    0≤crossMomentTerm n a b := by
  have h := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg ha.1 (pow_nonnegative _ ha.2 n))
    (OrderedRing.mul_nonneg hb.1 (pow_nonnegative _ hb.2 n))
  have hs : 0≤(a.site-b.site)*(a.site-b.site) := by
    simpa [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using
      (OrderedRing.sq_nonneg (a:=a.site-b.site))
  have hh := OrderedRing.mul_nonneg h hs
  unfold crossMomentTerm
  grind

theorem cross_term_positive (a b : Atom R) (n : Nat)
    (ha : 0<a.weight ∧ 0<a.site) (hb : 0<b.weight ∧ 0<b.site) (hn : a.site≠b.site) :
    0<crossMomentTerm n a b := by
  have hp := OrderedRing.mul_pos
    (OrderedRing.mul_pos ha.1 (pow_positive _ ha.2 n))
    (OrderedRing.mul_pos hb.1 (pow_positive _ hb.2 n))
  have h : 0<(a.site-b.site)*(a.site-b.site) := by
    by_cases h : a.site < b.site
    · exact OrderedRing.mul_pos_of_neg_of_neg (by grind) (by grind)
    · exact OrderedRing.mul_pos (by grind) (by grind)
  have hh := OrderedRing.mul_pos hp h
  unfold crossMomentTerm
  grind

theorem positive_weights_pairs (xs : List (Atom R)) (n : Nat)
    (h : ∀ a∈xs, 0≤a.weight ∧ 0≤a.site) :
    xs.Pairwise (fun a b => 0≤crossMomentTerm n a b) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    exact List.pairwise_cons.mpr
      ⟨fun b hb => cross_term_nonnegative a b n (h a List.mem_cons_self)
        (h b (List.mem_cons_of_mem _ hb)),
       ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem mixture_logconvex_strict (a b : Atom R) (xs : List (Atom R)) (n : Nat)
    (ha : 0<a.weight ∧ 0<a.site) (hb : 0<b.weight ∧ 0<b.site) (hn : a.site≠b.site)
    (h : ∀ c∈a::b::xs, 0≤c.weight ∧ 0≤c.site) :
    moment (a::b::xs) (n+1)*moment (a::b::xs) (n+1) <
      moment (a::b::xs) n*moment (a::b::xs) (n+2) := by
  have h₁ := positive_weights_pairs (a::b::xs) n h
  have h₂ := cross_term_positive a b n ha hb hn
  have h₃ := first_pair_pos (crossMomentTerm n) a b xs h₂ h₁
  rw [moment_logconvex_det] at h₃
  grind

end AGMMixture
#print axioms AGMMixture.sum_nonneg
#print axioms AGMMixture.sum_pos_of_head
#print axioms AGMMixture.triangular_nonneg
#print axioms AGMMixture.phase_linear
#print axioms AGMMixture.phase_det
#print axioms AGMMixture.phase_det_nonneg
#print axioms AGMMixture.moment_difference_step
#print axioms AGMMixture.alternating_differences
#print axioms AGMMixture.pow_nonnegative
#print axioms AGMMixture.pow_positive
#print axioms AGMMixture.mixture_complete_monotone
#print axioms AGMMixture.mixture_complete_monotone_strict
#print axioms AGMMixture.moments_quadratic
#print axioms AGMMixture.moment_logconvex_det
#print axioms AGMMixture.mixture_logconvex
#print axioms AGMMixture.first_pair_pos
#print axioms AGMMixture.phase_det_strict
#print axioms AGMMixture.cross_term_nonnegative
#print axioms AGMMixture.cross_term_positive
#print axioms AGMMixture.positive_weights_pairs
#print axioms AGMMixture.mixture_logconvex_strict
