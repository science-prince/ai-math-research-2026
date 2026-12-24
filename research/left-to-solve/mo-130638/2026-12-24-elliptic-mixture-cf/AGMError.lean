import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace AGMError

structure Trace where
  a : Nat → Rat
  b : Nat → Rat
  x : Nat → Rat
  y : Nat → Rat
  z : Nat → Rat
  r : Nat → Rat
  w : Nat → Rat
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

theorem a_nonnegative (v : Trace) : ∀ n, 0 ≤ v.a n := by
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

theorem b_nonnegative (v : Trace) (n : Nat) : 0 ≤ v.b n := by
  cases n with
  | zero => exact v.b0
  | succ n => exact v.bnon n

theorem unique_positive_root (r s : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r*r = s*s) : r = s := by
  have he0 : (r-s)*(r+s) = 0 := by grind
  rcases Rat.mul_eq_zero.mp he0 with h | h <;> grind

theorem exact_radical (v : Trace) (n : Nat)
    (hx : v.x n-v.z n = v.w n*(v.a n*v.a n))
    (hy : v.y n-v.z n = v.w n*(v.b n*v.b n)) :
    v.r n = v.w n*v.a n*v.b n := by
  apply unique_positive_root _ _ (v.rnon n)
  · exact Rat.mul_nonneg (Rat.mul_nonneg (v.wnon n) (a_nonnegative v n)) (b_nonnegative v n)
  · rw [v.rn n,hx,hy]
    grind

theorem joint_invariant (v : Trace) (n : Nat) :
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

def drop (v : Trace) (n : Nat) : Rat := v.w n*(v.a n*v.a n-v.b n*v.b n)/2

theorem positive_drop_formula (v : Trace) (n : Nat) :
    v.x n-v.x (n+1) = drop v n := by
  rw [v.xn n, drop]
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  grind

theorem negative_step_formula (v : Trace) (n : Nat) :
    v.y (n+1)-v.y n = v.w n*v.b n*(v.a n-v.b n) := by
  rw [v.yn n,exact_radical v n (joint_invariant v n).1 (joint_invariant v n).2]
  have hy := (joint_invariant v n).2
  grind

theorem double_gap (v : Trace) (n : Nat) :
    v.x n-v.y n = 2*drop v n := by
  have hx := (joint_invariant v n).1
  have hy := (joint_invariant v n).2
  unfold drop
  grind

def dropSum (v : Trace) : Nat → Rat
  | 0 => 0
  | n+1 => dropSum v n + drop v n

theorem telescoping (v : Trace) (n : Nat) :
    v.x n = v.x 0-dropSum v n := by
  induction n with
  | zero =>
    simp only [dropSum]
    grind
  | succ n ih =>
    have h := positive_drop_formula v n
    simp only [dropSum]
    grind

theorem gap_square (v : Trace) (n : Nat) :
    v.a (n+1)*v.a (n+1)-v.b (n+1)*v.b (n+1) = (v.a n-v.b n)*(v.a n-v.b n)/4 := by
  rw [v.an n,v.bn n]
  grind

theorem next_drop (v : Trace) (n : Nat) (t : Rat)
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

theorem normalize_root (a b t s : Rat)
    (ht : t*(a+b) = a-b) (hs : s*(a+b)*(s*(a+b)) = 4*a*b)
    (hn : a+b ≠ 0) : s*s+t*t = 1 := by
  have hl : t*(a+b)*(t*(a+b)) = (a-b)*(a-b) := by rw [ht]
  have hz : (s*s+t*t-1)*((a+b)*(a+b)) = 0 := by grind
  have hp : (a+b)*(a+b) ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h | h <;> contradiction
  rcases Rat.mul_eq_zero.mp hz with h | h
  · grind
  · contradiction

theorem landen (t s u : Rat) (hs : s*s+t*t = 1) (hu : u*(1+s) = 1-s) :
    u*(1+s)*(1+s) = t*t := by
  rw [hu]
  grind

theorem landen_squared_bounds (t s u : Rat) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (h : u*(1+s)*(1+s) = t*t) :
    t*t/4 ≤ u ∧ u ≤ t*t := by
  have hsq : (1+s)*(1+s) = 1+s*(2+s) := by grind
  have hlo : 1 ≤ (1+s)*(1+s) := by
    rw [hsq]
    have p := Rat.mul_nonneg hs (show 0 ≤ 2+s by grind)
    grind
  have hhi : (1+s)*(1+s) ≤ 4 := by
    have h := Rat.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ 3+s by grind)
    grind
  have h0 := Rat.mul_le_mul_of_nonneg_left hlo hu
  have h1 := Rat.mul_le_mul_of_nonneg_left hhi hu
  have h2 : u*((1+s)*(1+s)) = t*t := by
    simpa only [Rat.mul_assoc] using h
  rw [h2] at h0 h1
  constructor <;> grind

theorem landen_quartic_bound (t s u : Rat) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (h : u*(1+s)*(1+s) = t*t) (hr : s*s+t*t = 1) :
    0 ≤ u-t*t/4 ∧ u-t*t/4 ≤ (t*t)*(t*t) := by
  have hb := landen_squared_bounds t s u hs hs' hu h
  have hi : 1-s ≤ t*t := by
    have w := Rat.mul_nonneg hs (show 0 ≤ 1-s by grind)
    grind
  have hp := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ 3+s by grind)
  have hq := Rat.mul_le_mul_of_nonneg_right (show 3+s ≤ 4 by grind)
    (show 0 ≤ t*t by
      rcases (Rat.le_total : 0 ≤ t ∨ t ≤ 0) with ht | ht
      · exact Rat.mul_nonneg ht ht
      · have h' := Rat.mul_nonneg (show 0 ≤ -t by grind) (show 0 ≤ -t by grind)
        grind)
  have h0 : (1-s)*(3+s) ≤ 4*(t*t) := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hu
  have h2 := Rat.mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ 4*(t*t) by grind)
  constructor <;> grind

def finiteTail (u : Nat → Rat) (n : Nat) : Nat → Rat
  | 0 => 0
  | m+1 => u n + finiteTail u (n+1) m

theorem finite_tail_upper (u : Nat → Rat) (r : Rat) (n m : Nat)
    (hn : ∀ j, n ≤ j → 0 ≤ u j)
    (hc : ∀ j, n ≤ j → u (j+1) ≤ r*u j) :
    (1-r)*finiteTail u n m ≤ u n := by
  induction m generalizing n with
  | zero =>
    simp only [finiteTail, Rat.mul_zero]
    exact hn n (Nat.le_refl n)
  | succ m ih =>
    have hh := ih (n+1) (fun j hj => hn j (by omega)) (fun j hj => hc j (by omega))
    have h := hc n (Nat.le_refl n)
    simp only [finiteTail]
    grind

theorem finite_tail_nonneg (u : Nat → Rat) (n m : Nat) (hn : ∀ j, n ≤ j → 0 ≤ u j) :
    0 ≤ finiteTail u n m := by
  induction m generalizing n with
  | zero => simp [finiteTail]
  | succ m ih =>
    have h := ih (n+1) (fun j hj => hn j (by omega))
    have h' := hn n (Nat.le_refl n)
    simp only [finiteTail]
    grind

theorem finite_tail_lower (u : Nat → Rat) (n m : Nat) (hn : ∀ j, n ≤ j → 0 ≤ u j) :
    u n ≤ finiteTail u n (m+1) := by
  have h := finite_tail_nonneg u (n+1) m (fun j hj => hn j (by omega))
  simp only [finiteTail]
  grind

theorem finite_tail_telescope (v : Trace) (n m : Nat) :
    finiteTail (drop v) n m = v.x n-v.x (n+m) := by
  induction m generalizing n with
  | zero => simp [finiteTail, Rat.sub_self]
  | succ m ih =>
    simp only [finiteTail, ih]
    have h := positive_drop_formula v n
    rw [show n+ (m+1) = (n+1)+m by omega]
    grind

theorem derivative_landen (a b c d i ia ib jb : Rat)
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

def conv (a b : List Rat) (n : Nat) : List Rat :=
  (List.range n).map fun k =>
    (List.range (k+1)).foldl (fun s j => s + a[j]?.getD 0 * b[k-j]?.getD 0) 0

def addSeries (a b : List Rat) (n : Nat) : List Rat :=
  (List.range n).map (fun k => a[k]?.getD 0 + b[k]?.getD 0)

def comp (a b : List Rat) (n : Nat) : List Rat :=
  a.foldr (fun c s => addSeries [c] (conv b s n) n) []

def coeffStep (g h : List Rat) (n : Nat) : List Rat :=
  (0:Rat) :: ((addSeries [1] (comp h g n) n).map fun c => c/2)

def firstG : List Rat := [0,0,1/4,0,1/8,0,5/64,0,7/128]
def firstH : List Rat := [0,1/2,0,1/16,0,1/32,0,41/2048,0]

theorem firstG_check :
    (firstG.take 9) = ((0:Rat)::0::(conv (addSeries [1] firstG 9)
      (addSeries [1] firstG 9) 7).map (· / 4)).take 9 := by decide +kernel

theorem firstH_check : firstH = (coeffStep firstG firstH 9).take 9 := by decide +kernel

theorem finite_pgf_mass : (1257/2048 : Rat) =
    firstH.foldl (· + ·) 0 := by decide +kernel

theorem short_bound (t a b rem : Rat) (h : b = 1+t/2+t*a/4+rem)
    (ha : 0 ≤ a-t*t/4 ∧ a-t*t/4 ≤ (t*t)*(t*t))
    (hrem : 0 ≤ rem ∧ rem ≤ t*t*(t*t)*t/4) (ht : 0 ≤ t) :
    0 ≤ b-1-t/2-t*t*t/16 ∧ b-1-t/2-t*t*t/16 ≤ t*t*(t*t)*t/2 := by
  have low := Rat.mul_le_mul_of_nonneg_left ha.1 ht
  have upper := Rat.mul_le_mul_of_nonneg_left ha.2 ht
  constructor <;> grind

theorem common_limit_trap (x y t e : Rat)
    (hxy : x-y=2*t) (ht : 0<t) (he₁ : t<e) (he₂ : e<2*t) :
    y < x-e ∧ x-e < x-t ∧ x-e < x := by
  constructor
  · grind
  · constructor <;> grind

end AGMError
#print axioms AGMError.a_nonnegative
#print axioms AGMError.b_nonnegative
#print axioms AGMError.unique_positive_root
#print axioms AGMError.exact_radical
#print axioms AGMError.joint_invariant
#print axioms AGMError.positive_drop_formula
#print axioms AGMError.negative_step_formula
#print axioms AGMError.double_gap
#print axioms AGMError.telescoping
#print axioms AGMError.gap_square
#print axioms AGMError.next_drop
#print axioms AGMError.normalize_root
#print axioms AGMError.landen
#print axioms AGMError.landen_squared_bounds
#print axioms AGMError.landen_quartic_bound
#print axioms AGMError.finite_tail_upper
#print axioms AGMError.finite_tail_nonneg
#print axioms AGMError.finite_tail_lower
#print axioms AGMError.finite_tail_telescope
#print axioms AGMError.derivative_landen
#print axioms AGMError.firstG_check
#print axioms AGMError.firstH_check
#print axioms AGMError.finite_pgf_mass
#print axioms AGMError.short_bound
#print axioms AGMError.common_limit_trap
