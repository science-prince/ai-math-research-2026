import OMAStatements.S_mo_130638

-- Problem: modified arithmetic-geometric mean
-- Upstream: OMA.S_mo_130638.main
-- Credit: @science-prince
-- Original formalization by @Genbox. Parametric alternative from the two-square invariant.

namespace AGMGeneric

open Lean.Grind
universe u

variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

structure Trace (R : Type u) [Lean.Grind.Field R] [LE R] where
  a : Nat → R
  b : Nat → R
  x : Nat → R
  y : Nat → R
  z : Nat → R
  r : Nat → R
  w : Nat → R
  an : ∀ n, a (n+1) = (a n+b n)/2
  bn : ∀ n, b (n+1)*b (n+1) = a n*b n
  xn : ∀ n, x (n+1) = (x n+y n)/2
  yn : ∀ n, y (n+1) = z n+r n
  zn : ∀ n, z (n+1) = z n-r n
  rn : ∀ n, r n*r n = (x n-z n)*(y n-z n)
  wn : ∀ n, w (n+1) = 2*w n
  a0 : 0 ≤ a 0
  b0 : 0 ≤ b 0
  bnon : ∀ n, 0 ≤ b (n+1)
  rnon : ∀ n, 0 ≤ r n
  wnon : ∀ n, 0 ≤ w n
  x0 : x 0-z 0 = w 0*(a 0*a 0)
  y0 : y 0-z 0 = w 0*(b 0*b 0)

set_option maxHeartbeats 2000000 in
theorem a_nonnegative (v : Trace R) : ∀ n, 0 ≤ v.a n := by
  intro n
  induction n with
  | zero => exact v.a0
  | succ n h =>
    have hb : 0 ≤ v.b n := by
      cases n with
      | zero => exact v.b0
      | succ n => exact v.bnon n
    rw [v.an n]
    grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
set_option maxHeartbeats 2000000 in
theorem b_nonnegative (v : Trace R) (n : Nat) : 0 ≤ v.b n := by
  cases n with
  | zero => exact v.b0
  | succ n => exact v.bnon n

set_option maxHeartbeats 2000000 in
theorem unique_positive_root (r s : R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r*r = s*s) : r = s := by
  have he0 : (r-s)*(r+s) = 0 := by grind
  rcases Lean.Grind.Field.of_mul_eq_zero he0 with h | h <;> grind

set_option maxHeartbeats 2000000 in
theorem exact_radical (v : Trace R) (n : Nat)
    (hx : v.x n-v.z n = v.w n*(v.a n*v.a n))
    (hy : v.y n-v.z n = v.w n*(v.b n*v.b n)) :
    v.r n = v.w n*v.a n*v.b n := by
  apply unique_positive_root _ _ (v.rnon n)
  · exact Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (v.wnon n) (a_nonnegative v n)) (b_nonnegative v n)
  · rw [v.rn n,hx,hy]
    grind

set_option maxHeartbeats 2000000 in
theorem joint_invariant (v : Trace R) (n : Nat) :
    v.x n-v.z n = v.w n*(v.a n*v.a n) ∧
      v.y n-v.z n = v.w n*(v.b n*v.b n) := by
  induction n with
  | zero => exact ⟨v.x0,v.y0⟩
  | succ n ih =>
    have hr := exact_radical v n ih.1 ih.2
    constructor
    · rw [v.xn n,v.zn n,v.wn n,v.an n,hr]
      have hx := ih.1
      have hy := ih.2
      grind
    · rw [v.yn n,v.zn n,v.wn n,v.bn n,hr]
      grind

def drop (v : Trace R) (n : Nat) : R := v.w n*(v.a n*v.a n-v.b n*v.b n)/2

set_option maxHeartbeats 2000000 in
theorem positive_drop_formula (v : Trace R) (n : Nat) :
    v.x n-v.x (n+1) = drop v n := by
  rw [v.xn n, drop]
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  grind

set_option maxHeartbeats 2000000 in
theorem negative_step_formula (v : Trace R) (n : Nat) :
    v.y (n+1)-v.y n = v.w n*v.b n*(v.a n-v.b n) := by
  rw [v.yn n,exact_radical v n (joint_invariant v n).1 (joint_invariant v n).2]
  have hy := (joint_invariant v n).2
  grind

set_option maxHeartbeats 2000000 in
theorem double_gap (v : Trace R) (n : Nat) :
    v.x n-v.y n = 2*drop v n := by
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  unfold drop
  grind

def dropSum (v : Trace R) : Nat → R
  | 0 => 0
  | n+1 => dropSum v n + drop v n

set_option maxHeartbeats 2000000 in
theorem telescoping (v : Trace R) (n : Nat) :
    v.x n = v.x 0-dropSum v n := by
  induction n with
  | zero =>
    simp only [dropSum]
    grind
  | succ n ih =>
    have h := positive_drop_formula v n
    simp only [dropSum]
    grind


def agm (root : R → R) (a b : R) : Nat → R × R
  | 0 => (a,b)
  | n+1 => let p := agm root a b n
           ((p.1+p.2)/2,root (p.1*p.2))

def magm (root : R → R) (a b k : R) : Nat → R × R × R
  | 0 => (a*a+k,b*b+k,k)
  | n+1 =>
    let p := magm root a b k n
    let d := root ((p.1-p.2.2)*(p.2.1-p.2.2))
    ((p.1+p.2.1)/2,p.2.2+d,p.2.2-d)

set_option maxHeartbeats 2000000 in
theorem agm_nonneg (root : R → R) (hn : ∀ a, 0 ≤ root a)
    (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    0 ≤ (agm root a b n).1 ∧ 0 ≤ (agm root a b n).2 := by
  induction n with
  | zero => exact ⟨ha,hb⟩
  | succ n ih =>
    have h₁ := ih.1
    have h₂ := ih.2
    simp only [agm]
    constructor
    · grind
    · apply hn

set_option maxHeartbeats 2000000 in
theorem magm_nonneg (root : R → R) (hn : ∀ a, 0 ≤ root a)
    (a b k : R) (n : Nat) :
    0 ≤ (magm root a b k n).1-(magm root a b k n).2.2 ∧
      0 ≤ (magm root a b k n).2.1-(magm root a b k n).2.2 := by
  induction n with
  | zero =>
    have h₁ : 0 ≤ a*a := by
      simpa [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul] using
        (Lean.Grind.OrderedRing.sq_nonneg (a := a))
    have h₂ : 0 ≤ b*b := by
      simpa [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul] using
        (Lean.Grind.OrderedRing.sq_nonneg (a := b))
    simp only [magm]
    constructor <;> grind
  | succ n ih =>
    have h₁ := ih.1
    have h₂ := ih.2
    let p := magm root a b k n
    have hr := hn ((p.1-p.2.2)*(p.2.1-p.2.2))
    change 0 ≤ ((p.1+p.2.1)/2)-(p.2.2-root ((p.1-p.2.2)*(p.2.1-p.2.2))) ∧
      0 ≤ (p.2.2+root ((p.1-p.2.2)*(p.2.1-p.2.2)))-
          (p.2.2-root ((p.1-p.2.2)*(p.2.1-p.2.2)))
    change 0 ≤ p.1-p.2.2 at h₁
    change 0 ≤ p.2.1-p.2.2 at h₂
    constructor <;> grind

def twoPower (R : Type u) [Lean.Grind.Field R] : Nat → R
  | 0 => 1
  | n+1 => 2*twoPower R n

set_option maxHeartbeats 2000000 in
theorem twoPower_nonneg (n : Nat) : 0 ≤ twoPower R n := by
  induction n with
  | zero => exact Lean.Grind.OrderedRing.zero_le_one
  | succ n ih => exact Lean.Grind.OrderedRing.mul_nonneg (by grind) ih

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
set_option maxHeartbeats 2000000 in
theorem twoPower_eq_pow (n : Nat) : twoPower R n = (2:R)^n := by
  induction n with
  | zero => rw [twoPower,Lean.Grind.Semiring.pow_zero]
  | succ n ih => rw [twoPower,Lean.Grind.Semiring.pow_succ,ih,Lean.Grind.CommSemiring.mul_comm]

def traceOf (root : R → R) (h₁ : ∀ a, 0 ≤ root a)
    (h₂ : ∀ a, 0 ≤ a → root a*root a = a)
    (a b k : R) (ha : 0 ≤ a) (hb : 0 ≤ b) : Trace R where
  a := fun n => (agm root a b n).1
  b := fun n => (agm root a b n).2
  x := fun n => (magm root a b k n).1
  y := fun n => (magm root a b k n).2.1
  z := fun n => (magm root a b k n).2.2
  r := fun n =>
    let p := magm root a b k n
    root ((p.1-p.2.2)*(p.2.1-p.2.2))
  w := twoPower R
  an := fun _ => rfl
  bn := fun n => h₂ _ (Lean.Grind.OrderedRing.mul_nonneg
    (agm_nonneg root h₁ a b ha hb n).1 (agm_nonneg root h₁ a b ha hb n).2)
  xn := fun _ => rfl
  yn := fun _ => rfl
  zn := fun _ => rfl
  rn := fun n => h₂ _ (Lean.Grind.OrderedRing.mul_nonneg
    (magm_nonneg root h₁ a b k n).1 (magm_nonneg root h₁ a b k n).2)
  wn := fun _ => rfl
  a0 := ha
  b0 := hb
  bnon := fun _ => h₁ _
  rnon := fun _ => h₁ _
  wnon := twoPower_nonneg
  x0 := by simp only [magm, agm, twoPower]; grind
  y0 := by simp only [magm, agm, twoPower]; grind

def orderedSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => orderedSum f n + f n

set_option maxHeartbeats 2000000 in
theorem trace_drop_eq (root : R → R) (h₁ : ∀ a, 0 ≤ root a)
    (h₂ : ∀ a, 0 ≤ a → root a*root a = a)
    (a b k : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    drop (traceOf root h₁ h₂ a b k ha hb) n =
      (2:R)^n*(((agm root a b n).1^2-(agm root a b n).2^2)/2) := by
  simp only [drop,traceOf,twoPower_eq_pow,Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  grind

set_option maxHeartbeats 2000000 in
theorem actual_telescope (root : R → R) (h₁ : ∀ a, 0 ≤ root a)
    (h₂ : ∀ a, 0 ≤ a → root a*root a = a)
    (a b k : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    (magm root a b k n).1 = a*a+k -
      orderedSum (fun j => (2:R)^j*(((agm root a b j).1^2-(agm root a b j).2^2)/2)) n := by
  let v := traceOf root h₁ h₂ a b k ha hb
  have h (n : Nat) :
      dropSum v n =
        orderedSum (fun j => (2:R)^j*(((agm root a b j).1^2-(agm root a b j).2^2)/2)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [dropSum,orderedSum,ih,trace_drop_eq root h₁ h₂ a b k ha hb]
  exact (telescoping v n).trans (congrArg (v.x 0 - ·) (h n))

end AGMGeneric

namespace AGMStockAlignment

open Lean.Grind
universe u
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]


-- These mirror each branch of the archived original recurrence exactly,
-- changing only the scalar type and abstracting its square-root function.
def displayedAGM (root : R → R) (β : R) : Nat → R × R
  | 0 => (β,1)
  | n+1 => (((displayedAGM root β n).1+(displayedAGM root β n).2)/2,
    root ((displayedAGM root β n).1*(displayedAGM root β n).2))

def displayedMAGM (root : R → R) (β : R) : Nat → R × R × R
  | 0 => (β^2,1,0)
  | n+1 =>
    (((displayedMAGM root β n).1+(displayedMAGM root β n).2.1)/2,
      (displayedMAGM root β n).2.2 + root
        (((displayedMAGM root β n).1-(displayedMAGM root β n).2.2)*
          ((displayedMAGM root β n).2.1-(displayedMAGM root β n).2.2)),
      (displayedMAGM root β n).2.2 - root
        (((displayedMAGM root β n).1-(displayedMAGM root β n).2.2)*
          ((displayedMAGM root β n).2.1-(displayedMAGM root β n).2.2)))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
set_option maxHeartbeats 2000000 in
theorem ordinary_compatibility (root : R → R) (β : R) (n : Nat) :
    displayedAGM root β n = AGMGeneric.agm root β 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [displayedAGM,AGMGeneric.agm,ih]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
set_option maxHeartbeats 2000000 in
theorem modified_compatibility (root : R → R) (β : R) (n : Nat) :
    displayedMAGM root β n = AGMGeneric.magm root β 1 0 n := by
  induction n with
  | zero =>
    simp only [displayedMAGM,AGMGeneric.magm, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.add_zero]
  | succ n ih => simp only [displayedMAGM,AGMGeneric.magm,ih]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
set_option maxHeartbeats 2000000 in
theorem sum_compatibility (s : (Nat→R) → Nat → R)
    (hz : ∀ f, s f 0=0) (hs : ∀ f n, s f (n+1)=s f n+f n)
    (f : Nat → R) (n : Nat) : s f n=AGMGeneric.orderedSum f n := by
  induction n with
  | zero => exact hz f
  | succ n ih => rw [hs,AGMGeneric.orderedSum,ih]

set_option maxHeartbeats 2000000 in
theorem exact_stock_shape (root : R → R) (h₁ : ∀ x, 0 ≤ root x)
    (h₂ : ∀ x, 0 ≤ x → root x*root x = x)
    (s : (Nat→R) → Nat → R) (hz : ∀ f, s f 0=0)
    (hs : ∀ f n, s f (n+1)=s f n+f n) :
    ∀ β : R, 1<β → ∀ n : Nat,
      (displayedMAGM root β n).1 = β^2 -
        s (fun m => (2:R)^m*(((displayedAGM root β m).1^2-
                               (displayedAGM root β m).2^2)/2)) n := by
  intro β hβ n
  have h1 : (0:R)≤1 := Lean.Grind.OrderedRing.zero_le_one
  have hb : 0≤β := by grind
  rw [modified_compatibility, sum_compatibility s hz hs]
  simp only [ordinary_compatibility]
  have hh := AGMGeneric.actual_telescope root h₁ h₂ β 1 0 hb h1 n
  rw [Lean.Grind.Semiring.add_zero] at hh
  simpa only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] using hh

end AGMStockAlignment

open scoped BigOperators

private theorem real_agm_alignment (β : ℝ) (n : ℕ) :
    OMA.S_mo_130638.agm β n = AGMStockAlignment.displayedAGM Real.sqrt β n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OMA.S_mo_130638.agm,AGMStockAlignment.displayedAGM,ih]

private theorem real_magm_alignment (β : ℝ) (n : ℕ) :
    OMA.S_mo_130638.magm β n = AGMStockAlignment.displayedMAGM Real.sqrt β n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [OMA.S_mo_130638.magm,AGMStockAlignment.displayedMAGM,ih]

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  let rsum : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ m ∈ Finset.range n, f m
  have hz : ∀ f, rsum f 0 = 0 := by simp [rsum]
  have hs : ∀ f n, rsum f (n+1)=rsum f n+f n := by
    intro f n
    exact Finset.sum_range_succ f n
  rw [real_magm_alignment]
  simp only [real_agm_alignment]
  exact AGMStockAlignment.exact_stock_shape Real.sqrt Real.sqrt_nonneg
    (fun x h => Real.mul_self_sqrt h) rsum hz hs β hβ n
