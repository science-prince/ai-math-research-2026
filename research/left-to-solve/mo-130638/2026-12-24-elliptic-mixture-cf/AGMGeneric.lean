import Lean

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

namespace AGMGeneric

open Lean.Grind
universe u

variable {R : Type u} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

structure Trace (R : Type u) [Field R] [LE R] where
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

theorem b_nonnegative (v : Trace R) (n : Nat) : 0 ≤ v.b n := by
  cases n with
  | zero => exact v.b0
  | succ n => exact v.bnon n

theorem unique_positive_root (r s : R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r*r = s*s) : r = s := by
  have he0 : (r-s)*(r+s) = 0 := by grind
  rcases Field.of_mul_eq_zero he0 with h | h <;> grind

theorem exact_radical (v : Trace R) (n : Nat)
    (hx : v.x n-v.z n = v.w n*(v.a n*v.a n))
    (hy : v.y n-v.z n = v.w n*(v.b n*v.b n)) :
    v.r n = v.w n*v.a n*v.b n := by
  apply unique_positive_root _ _ (v.rnon n)
  · exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (v.wnon n) (a_nonnegative v n)) (b_nonnegative v n)
  · rw [v.rn n,hx,hy]
    grind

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

theorem positive_drop_formula (v : Trace R) (n : Nat) :
    v.x n-v.x (n+1) = drop v n := by
  rw [v.xn n, drop]
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  grind

theorem negative_step_formula (v : Trace R) (n : Nat) :
    v.y (n+1)-v.y n = v.w n*v.b n*(v.a n-v.b n) := by
  rw [v.yn n,exact_radical v n (joint_invariant v n).1 (joint_invariant v n).2]
  have hy := (joint_invariant v n).2
  grind

theorem double_gap (v : Trace R) (n : Nat) :
    v.x n-v.y n = 2*drop v n := by
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  unfold drop
  grind

def dropSum (v : Trace R) : Nat → R
  | 0 => 0
  | n+1 => dropSum v n + drop v n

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

theorem gap_square (v : Trace R) (n : Nat) :
    v.a (n+1)*v.a (n+1)-v.b (n+1)*v.b (n+1) = (v.a n-v.b n)*(v.a n-v.b n)/4 := by
  rw [v.an n,v.bn n]
  grind

theorem next_drop (v : Trace R) (n : Nat) (t : R)
    (ht : t*(v.a n+v.b n) = v.a n-v.b n) :
    drop v (n+1) = t*drop v n/2 := by
  unfold drop
  rw [v.wn n,show v.a (n+1)*v.a (n+1)-v.b (n+1)*v.b (n+1) =
    (v.a n-v.b n)*(v.a n-v.b n)/4 from gap_square v n]
  have hh : v.a n*v.a n-v.b n*v.b n = (v.a n-v.b n)*(v.a n+v.b n) := by grind
  rw [hh]
  have hh₂ : (v.a n-v.b n)*(v.a n-v.b n) =
      t*((v.a n-v.b n)*(v.a n+v.b n)) := by
    calc
      _ = (v.a n-v.b n)*(t*(v.a n+v.b n)) := congrArg ((v.a n-v.b n) * ·) ht.symm
      _ = _ := by grind
  rw [hh₂]
  grind

theorem normalize_root (a b t s : R)
    (ht : t*(a+b) = a-b) (hs : s*(a+b)*(s*(a+b)) = 4*a*b)
    (hn : a+b ≠ 0) : s*s+t*t = 1 := by
  have hl : t*(a+b)*(t*(a+b)) = (a-b)*(a-b) := by rw [ht]
  have hz : (s*s+t*t-1)*((a+b)*(a+b)) = 0 := by grind
  have hp : (a+b)*(a+b) ≠ 0 := by
    intro h
    rcases Field.of_mul_eq_zero h with h | h <;> contradiction
  rcases Field.of_mul_eq_zero hz with h | h
  · grind
  · contradiction

theorem landen (t s u : R) (hs : s*s+t*t = 1) (hu : u*(1+s) = 1-s) :
    u*(1+s)*(1+s) = t*t := by
  rw [hu]
  grind

theorem landen_squared_bounds (t s u : R) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (h : u*(1+s)*(1+s) = t*t) :
    t*t/4 ≤ u ∧ u ≤ t*t := by
  have hsq : (1+s)*(1+s) = 1+s*(2+s) := by grind
  have hlo : 1 ≤ (1+s)*(1+s) := by
    rw [hsq]
    have p := OrderedRing.mul_nonneg hs (show 0 ≤ 2+s by grind)
    grind
  have hhi : (1+s)*(1+s) ≤ 4 := by
    have h := OrderedRing.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ 3+s by grind)
    grind
  have h0 := OrderedRing.mul_le_mul_of_nonneg_left hlo hu
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hhi hu
  have h2 : u*((1+s)*(1+s)) = t*t := by
    simpa only [Semiring.mul_assoc] using h
  rw [h2] at h0 h1
  constructor <;> grind

theorem landen_quartic_bound (t s u : R) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (h : u*(1+s)*(1+s) = t*t) (hr : s*s+t*t = 1) :
    0 ≤ u-t*t/4 ∧ u-t*t/4 ≤ (t*t)*(t*t) := by
  have hb := landen_squared_bounds t s u hs hs' hu h
  have hi : 1-s ≤ t*t := by
    have w := OrderedRing.mul_nonneg hs (show 0 ≤ 1-s by grind)
    grind
  have hp := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ 3+s by grind)
  have hq := OrderedRing.mul_le_mul_of_nonneg_right (show 3+s ≤ 4 by grind)
    (show 0 ≤ t*t by
      simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using
        (OrderedRing.sq_nonneg (a := t)))
  have h0 : (1-s)*(3+s) ≤ 4*(t*t) := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h0 hu
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ 4*(t*t) by grind)
  constructor <;> grind

def finiteTail (u : Nat → R) (n : Nat) : Nat → R
  | 0 => 0
  | m+1 => u n + finiteTail u (n+1) m

theorem finite_tail_upper (u : Nat → R) (r : R) (n m : Nat)
    (hn : ∀ j, n ≤ j → 0 ≤ u j)
    (hc : ∀ j, n ≤ j → u (j+1) ≤ r*u j) :
    (1-r)*finiteTail u n m ≤ u n := by
  induction m generalizing n with
  | zero =>
    simp only [finiteTail, Semiring.mul_zero]
    exact hn n (Nat.le_refl n)
  | succ m ih =>
    have hh := ih (n+1) (fun j hj => hn j (by omega)) (fun j hj => hc j (by omega))
    have h := hc n (Nat.le_refl n)
    simp only [finiteTail]
    grind

theorem finite_tail_nonneg (u : Nat → R) (n m : Nat) (hn : ∀ j, n ≤ j → 0 ≤ u j) :
    0 ≤ finiteTail u n m := by
  induction m generalizing n with
  | zero => simp [finiteTail]
  | succ m ih =>
    have h := ih (n+1) (fun j hj => hn j (by omega))
    have h' := hn n (Nat.le_refl n)
    simp only [finiteTail]
    grind

theorem finite_tail_lower (u : Nat → R) (n m : Nat) (hn : ∀ j, n ≤ j → 0 ≤ u j) :
    u n ≤ finiteTail u n (m+1) := by
  have h := finite_tail_nonneg u (n+1) m (fun j hj => hn j (by omega))
  simp only [finiteTail]
  grind

theorem finite_tail_telescope (v : Trace R) (n m : Nat) :
    finiteTail (drop v) n m = v.x n-v.x (n+m) := by
  induction m generalizing n with
  | zero =>
    simp only [finiteTail, Nat.add_zero]
    grind
  | succ m ih =>
    simp only [finiteTail, ih]
    have h := positive_drop_formula v n
    rw [show n+ (m+1) = (n+1)+m by omega]
    grind

theorem derivative_landen (a b c d i ia ib jb : R)
    (hc : 2*c = a+b) (hd : d*d = a*b)
    (hhom : c*ia+d*ib = -i) (hchain : 2*b*jb = b*ia+d*ib) :
    b*b*i-b*(a*a-b*b)*jb =
      2*(d*d*i-d*(c*c-d*d)*ib)-a*b*i := by
  have h : b*(a*a-b*b)*jb = (a-b)*((b*c)*ia+c*d*ib) := by grind
  rw [h]
  have h' : (b*c)*ia = -b*i-b*d*ib := by
    have hw : b*(c*ia+d*ib) = -(b*i) := by rw [hhom]; grind
    grind
  rw [h']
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

theorem magm_nonneg (root : R → R) (hn : ∀ a, 0 ≤ root a)
    (a b k : R) (n : Nat) :
    0 ≤ (magm root a b k n).1-(magm root a b k n).2.2 ∧
      0 ≤ (magm root a b k n).2.1-(magm root a b k n).2.2 := by
  induction n with
  | zero =>
    have h₁ : 0 ≤ a*a := by
      simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using
        (OrderedRing.sq_nonneg (a := a))
    have h₂ : 0 ≤ b*b := by
      simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using
        (OrderedRing.sq_nonneg (a := b))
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

def twoPower (R : Type u) [Field R] : Nat → R
  | 0 => 1
  | n+1 => 2*twoPower R n

theorem twoPower_nonneg (n : Nat) : 0 ≤ twoPower R n := by
  induction n with
  | zero => exact OrderedRing.zero_le_one
  | succ n ih => exact OrderedRing.mul_nonneg (by grind) ih

theorem twoPower_eq_pow (n : Nat) : twoPower R n = (2:R)^n := by
  induction n with
  | zero => rw [twoPower,Semiring.pow_zero]
  | succ n ih => rw [twoPower,Semiring.pow_succ,ih,CommSemiring.mul_comm]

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
  bn := fun n => h₂ _ (OrderedRing.mul_nonneg
    (agm_nonneg root h₁ a b ha hb n).1 (agm_nonneg root h₁ a b ha hb n).2)
  xn := fun _ => rfl
  yn := fun _ => rfl
  zn := fun _ => rfl
  rn := fun n => h₂ _ (OrderedRing.mul_nonneg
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

theorem trace_drop_eq (root : R → R) (h₁ : ∀ a, 0 ≤ root a)
    (h₂ : ∀ a, 0 ≤ a → root a*root a = a)
    (a b k : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : Nat) :
    drop (traceOf root h₁ h₂ a b k ha hb) n =
      (2:R)^n*(((agm root a b n).1^2-(agm root a b n).2^2)/2) := by
  simp only [drop,traceOf,twoPower_eq_pow,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind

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

theorem square_mono_strict (a b : R) (ha : 0 ≤ a) (hab : a < b) : a*a < b*b := by
  have h := OrderedRing.mul_pos (show 0 < b-a by grind) (show 0 < b+a by grind)
  grind

theorem afield_nonneg_sq (a : R) : 0 ≤ a*a := by
  simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using
    (OrderedRing.sq_nonneg (a := a))

theorem trace_order (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n : Nat) :
    v.b n ≤ v.a n := by
  cases n with
  | zero => exact hzero
  | succ n =>
    have hn := afield_nonneg_sq (v.a n-v.b n)
    have hs := gap_square v n
    apply Classical.byContradiction
    intro h
    have he : v.a (n+1) < v.b (n+1) := by grind
    have hq := square_mono_strict _ _ (a_nonnegative v (n+1)) he
    grind

theorem trace_drop_nonneg (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n : Nat) :
    0 ≤ drop v n := by
  have hb := b_nonnegative v n
  have ha := a_nonnegative v n
  have hab := trace_order v hzero n
  have hq := OrderedRing.mul_nonneg (show 0 ≤ v.a n-v.b n by grind)
    (show 0 ≤ v.a n+v.b n by grind)
  have h : 0 ≤ v.a n*v.a n-v.b n*v.b n := by grind
  have hp := OrderedRing.mul_nonneg (v.wnon n) h
  unfold drop
  grind

theorem trace_drop_le_half (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n : Nat) :
    2*drop v (n+1) ≤ drop v n := by
  have hp := OrderedRing.mul_nonneg (b_nonnegative v n)
    (show 0 ≤ v.a n-v.b n by have := trace_order v hzero n; grind)
  have hh : (v.a n-v.b n)*(v.a n-v.b n) ≤ v.a n*v.a n-v.b n*v.b n := by grind
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hh (v.wnon n)
  unfold drop
  rw [v.wn n,gap_square v n]
  grind

theorem decay_multi (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n m : Nat) :
    (2:R)^m*drop v (n+m) ≤ drop v n := by
  induction m with
  | zero =>
    rw [Semiring.pow_zero, Nat.add_zero, Semiring.one_mul]
    apply Std.le_refl
  | succ m ih =>
    have h := trace_drop_le_half v hzero (n+m)
    have hw : 0 ≤ (2:R)^m := (twoPower_eq_pow m : twoPower R m = (2:R)^m) ▸ twoPower_nonneg m
    have hh := OrderedRing.mul_le_mul_of_nonneg_left h hw
    rw [Semiring.pow_succ,Nat.add_succ]
    grind

theorem step_nested (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n : Nat) :
    v.x (n+1) ≤ v.x n ∧ v.y n ≤ v.y (n+1) ∧ v.y n ≤ v.x n := by
  have d := trace_drop_nonneg v hzero n
  have hx := positive_drop_formula v n
  have hy := negative_step_formula v n
  have hx_y := double_gap v n
  have hm := OrderedRing.mul_nonneg (v.wnon n) (b_nonnegative v n)
  have hm' := OrderedRing.mul_nonneg hm (show 0 ≤ v.a n-v.b n by
    have := trace_order v hzero n
    grind)
  exact ⟨by grind,by grind,by grind⟩

theorem nest (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n m : Nat) (hnm : n ≤ m) :
    v.x m ≤ v.x n ∧ v.y n ≤ v.y m := by
  obtain ⟨k, hk⟩ := Nat.le.dest hnm
  rw [← hk]
  clear hk hnm
  induction k with
  | zero =>
    rw [Nat.add_zero]
    constructor <;> apply Std.le_refl
  | succ k ih =>
    have hh := step_nested v hzero (n+k)
    rw [Nat.add_succ]
    exact ⟨Std.IsPreorder.le_trans _ _ _ hh.1 ih.1,
      Std.IsPreorder.le_trans _ _ _ ih.2 hh.2.1⟩

theorem cross_nest (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (n m : Nat) : v.y n ≤ v.x m := by
  have hn := nest v hzero n (max n m) (Nat.le_max_left n m)
  have hm := nest v hzero m (max n m) (Nat.le_max_right n m)
  have h := (step_nested v hzero (max n m)).2.2
  exact Std.IsPreorder.le_trans _ _ _ hn.2 (Std.IsPreorder.le_trans _ _ _ h hm.1)

theorem least_upper_separator (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (L : R)
    (hup : ∀ n, v.y n ≤ L) (hleast : ∀ q : R, (∀ n, v.y n ≤ q) → L ≤ q) (n : Nat) :
    v.y n ≤ L ∧ L ≤ v.x n :=
  ⟨hup n, hleast (v.x n) (fun m => cross_nest v hzero m n)⟩

theorem uniform_enclosure (v : Trace R) (hzero : v.b 0 ≤ v.a 0) (L : R)
    (hL : ∀ n, v.y n ≤ L ∧ L ≤ v.x n)
    (harch : ∀ (B eps : R), 0 < eps → ∃ n : Nat, B < (2:R)^n*eps)
    (eps : R) (he : 0 < eps) :
    ∃ N : Nat, ∀ n, N ≤ n →
      0 ≤ v.x n-L ∧ v.x n-L < eps ∧ 0 ≤ L-v.y n ∧ L-v.y n < eps := by
  obtain ⟨N,hN⟩ := harch (2*drop v 0) eps he
  have hb := decay_multi v hzero 0 N
  rw [Nat.zero_add] at hb
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hb (show (0:R) ≤ 2 by grind)
  have ex : v.x N-v.y N < eps := by
    apply Classical.byContradiction
    intro h
    have hh : eps ≤ v.x N-v.y N := by grind
    have hn : 0 ≤ (2:R)^N := (twoPower_eq_pow N : twoPower R N = (2:R)^N) ▸ twoPower_nonneg N
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hh hn
    have hs := double_gap v N
    have heq : (2:R)^N*(v.x N-v.y N) = 2*((2:R)^N*drop v N) := by
      rw [hs, ← Semiring.mul_assoc, CommSemiring.mul_comm ((2:R)^N) (2:R), Semiring.mul_assoc]
    rw [heq] at hm
    have ha := Std.IsPreorder.le_trans _ _ _ hm hw
    grind
  refine ⟨N,?_⟩
  intro n hn
  have hh := nest v hzero N n hn
  have hn₁ := (hL n).1
  have hn₂ := (hL n).2
  have hN₁ := (hL N).1
  have hN₂ := (hL N).2
  exact ⟨by grind,by grind,by grind,by grind⟩

theorem elliptic_state (v : Trace R) (r : Nat → R)
    (h : ∀ n, r (n+1) = (r n+v.a n*v.b n)/2) (n : Nat) :
    v.z n+v.w n*r n = v.z 0+v.w 0*r 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [v.zn n, v.wn n, h n, exact_radical v n (joint_invariant v n).1 (joint_invariant v n).2]
    grind

theorem elliptic_separator (v : Trace R) (r : Nat → R)
    (h : ∀ n, r (n+1) = (r n+v.a n*v.b n)/2)
    (hbound : ∀ n, v.b n*v.b n ≤ r n ∧ r n ≤ v.a n*v.a n) (n : Nat) :
    v.y n ≤ v.z 0+v.w 0*r 0 ∧ v.z 0+v.w 0*r 0 ≤ v.x n := by
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  have hl := OrderedRing.mul_le_mul_of_nonneg_left (hbound n).1 (v.wnon n)
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (hbound n).2 (v.wnon n)
  rw [← elliptic_state v r h n]
  constructor <;> grind

theorem elliptic_change_vars (a b x u : R) (h : 2*x*u = x*x-a*b) :
    (x*x+a*a)*(x*x+b*b)=4*x*x*(u*u+((a+b)/2)*((a+b)/2)) := by
  have hs := congrArg (fun q : R => q*q) h
  grind

theorem elliptic_jacobian (a b x u : R) (h : 2*x*u = x*x-a*b) :
    (x*x+a*b)*(x*x+a*b)=4*x*x*(u*u+a*b) := by
  have hs := congrArg (fun q : R => q*q) h
  grind


theorem riccati_algebra (z f df l dl : R)
    (h : 2*(1-z)*l = 1-f)
    (hd : 2*(1-z)*(1-z)*dl = (1-f)-(1-z)*df)
    (he : 4*z*(1-z)*(dl+l*l)+4*(1-2*z)*l = 1) :
    2*z*(1-z)*df = 1-2*f+z*f*f := by
  have hh := congrArg (fun t : R => t*t) h
  have he' := congrArg (fun t : R => t*(1-z)) he
  have hw : 4*(1-2*z)*l*(1-z) = 2*(1-2*z)*(1-f) := by
    have hx := congrArg (fun t : R => t*(2*(1-2*z))) h
    grind
  grind

theorem wronskian_algebra (x a b ap bp app bpp : R)
    (ha : x*(1-x)*app+(1-2*x)*ap-a/4 = 0)
    (hb : x*(1-x)*bpp+(1-2*x)*bp-b/4 = 0) :
    x*(1-x)*(a*bpp-app*b)+(1-2*x)*(a*bp-ap*b) = 0 := by
  have hac := congrArg (fun z : R => z*b) ha
  have hbc := congrArg (fun z : R => a*z) hb
  grind

theorem scaled_coefficient_algebra (a b conv A B C n : R)
    (ha : a = 16*A) (hb : b = B) (hc : conv = C)
    (h : 2*(n+1)*b = 2*(n-1)*a+conv) :
    2*(n+1)*B = 32*(n-1)*A+C := by grind

/-- Numerator of the positive Riccati recurrence, computed by exact integer convolution. -/
def nextMass (xs : List Nat) : Nat :=
  let n := xs.length
  let c := (List.range n).foldl (fun t i => t+xs[i]?.getD 0*xs[n-1-i]?.getD 0) 0
  (32*(n-1)*xs[n-1]?.getD 0+c)/(2*(n+1))

def masses : Nat → List Nat
  | 0 => [8]
  | n+1 => let xs := masses n; xs++[nextMass xs]

theorem first_masses : (masses 6).take 7 =
    [8,16,128,1312,15104,186112,2398208] := by decide +kernel

end AGMGeneric
#print axioms AGMGeneric.a_nonnegative
#print axioms AGMGeneric.b_nonnegative
#print axioms AGMGeneric.unique_positive_root
#print axioms AGMGeneric.exact_radical
#print axioms AGMGeneric.joint_invariant
#print axioms AGMGeneric.positive_drop_formula
#print axioms AGMGeneric.negative_step_formula
#print axioms AGMGeneric.double_gap
#print axioms AGMGeneric.telescoping
#print axioms AGMGeneric.gap_square
#print axioms AGMGeneric.next_drop
#print axioms AGMGeneric.normalize_root
#print axioms AGMGeneric.landen
#print axioms AGMGeneric.landen_squared_bounds
#print axioms AGMGeneric.landen_quartic_bound
#print axioms AGMGeneric.finite_tail_upper
#print axioms AGMGeneric.finite_tail_nonneg
#print axioms AGMGeneric.finite_tail_lower
#print axioms AGMGeneric.finite_tail_telescope
#print axioms AGMGeneric.derivative_landen
#print axioms AGMGeneric.agm_nonneg
#print axioms AGMGeneric.magm_nonneg
#print axioms AGMGeneric.twoPower_nonneg
#print axioms AGMGeneric.twoPower_eq_pow
#print axioms AGMGeneric.trace_drop_eq
#print axioms AGMGeneric.actual_telescope
#print axioms AGMGeneric.square_mono_strict
#print axioms AGMGeneric.afield_nonneg_sq
#print axioms AGMGeneric.trace_order
#print axioms AGMGeneric.trace_drop_nonneg
#print axioms AGMGeneric.trace_drop_le_half
#print axioms AGMGeneric.decay_multi
#print axioms AGMGeneric.step_nested
#print axioms AGMGeneric.nest
#print axioms AGMGeneric.cross_nest
#print axioms AGMGeneric.least_upper_separator
#print axioms AGMGeneric.uniform_enclosure
#print axioms AGMGeneric.elliptic_state
#print axioms AGMGeneric.elliptic_separator
#print axioms AGMGeneric.elliptic_change_vars
#print axioms AGMGeneric.elliptic_jacobian
#print axioms AGMGeneric.riccati_algebra
#print axioms AGMGeneric.wronskian_algebra
#print axioms AGMGeneric.scaled_coefficient_algebra
#print axioms AGMGeneric.first_masses
