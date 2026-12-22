import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open scoped BigOperators

namespace ParityOrbitEntropy

noncomputable def e (x : ℝ) : ℝ := x * Real.log x

lemma e_mul (a b : ℝ) : e (a*b) = a*e b + b*e a := by
  by_cases ha : a=0
  · simp [ha,e]
  by_cases hb : b=0
  · simp [hb,e]
  unfold e
  rw [Real.log_mul ha hb]
  ring

lemma e_div_scale (a s : ℝ) (hs : 0 < s) : s * e (a/s) = e a - a * Real.log s := by
  have hn : s ≠ 0 := ne_of_gt hs
  have he : s*(a/s)=a := by field_simp
  have hd : (a/s)*s=a := by field_simp
  have hh := e_mul s (a/s)
  rw [he] at hh
  unfold e at *
  calc
    s * ((a/s) * Real.log (a/s)) =
        a * Real.log a - (a/s) * (s * Real.log s) := by linarith only [hh]
    _ = a * Real.log a - a * Real.log s := by rw [← mul_assoc,hd]

noncomputable def gap (a b : ℝ) : ℝ :=
  e a + e b - e (a+b) + (a+b) * Real.log 2

lemma gap_symm (a b : ℝ) : gap a b = gap b a := by
  simp only [gap, add_comm a b, add_comm (e a) (e b)]

lemma gap_half (a b : ℝ) : gap a b = e a + e b - 2 * e ((a+b)/2) := by
  have he := e_div_scale (a+b) 2 (by norm_num : (0:ℝ)<2)
  unfold gap
  linarith only [he]

lemma gap_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap a b = 0 ↔ a = b := by
  rw [gap_half]
  constructor
  · intro hg
    by_contra hne
    have h := Real.strictConvexOn_mul_log.2
      (show a ∈ Set.Ici (0:ℝ) from ha) (show b ∈ Set.Ici (0:ℝ) from hb)
      hne (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num)
      (show (1/2:ℝ)+(1/2)=1 by ring)
    simp only [smul_eq_mul] at h
    have he : (1/2:ℝ)*a + (1/2)*b = (a+b)/2 := by ring
    rw [he] at h
    change e ((a+b)/2) < (1/2:ℝ)*e a + (1/2)*e b at h
    linarith only [h,hg]
  · rintro rfl
    rw [show (a+a)/2=a by ring]
    ring

lemma gap_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gap a b := by
  rw [gap_half]
  have h := Real.convexOn_mul_log.2
    (show a ∈ Set.Ici (0:ℝ) from ha) (show b ∈ Set.Ici (0:ℝ) from hb)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+(1/2)=1 by ring)
  simp only [smul_eq_mul] at h
  have he : (1/2:ℝ)*a + (1/2)*b = (a+b)/2 := by ring
  rw [he] at h
  change e ((a+b)/2) ≤ (1/2:ℝ)*e a + (1/2)*e b at h
  linarith only [h]

lemma log_sum_two {a c s t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hs : 0 < s) (ht : 0 < t) :
    e (a+c) - (a+c)*Real.log (s+t) ≤
      (e a - a*Real.log s) + (e c - c*Real.log t) := by
  have hp : 0 < s+t := by positivity
  have hweights : s/(s+t)+t/(s+t)=1 := by
    rw [← add_div, div_self (ne_of_gt hp)]
  have h := Real.convexOn_mul_log.2
    (show a/s ∈ Set.Ici (0:ℝ) from div_nonneg ha hs.le)
    (show c/t ∈ Set.Ici (0:ℝ) from div_nonneg hc ht.le)
    (div_nonneg hs.le hp.le) (div_nonneg ht.le hp.le) hweights
  simp only [smul_eq_mul] at h
  have hleft : s/(s+t)*(a/s)+t/(s+t)*(c/t)=(a+c)/(s+t) := by
    field_simp
  rw [hleft] at h
  change e ((a+c)/(s+t)) ≤ (s/(s+t))*e (a/s)+(t/(s+t))*e (c/t) at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have hright : (s+t) * (s/(s+t)*e (a/s)+t/(s+t)*e (c/t)) =
      s*e (a/s)+t*e (c/t) := by
    field_simp
  rw [hright, e_div_scale (a+c) (s+t) hp, e_div_scale a s hs, e_div_scale c t ht] at hm
  exact hm

lemma gap_merge {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    gap (a+c) (b+d) ≤ gap a b + gap c d := by
  have hz : gap 0 0 = 0 := by simp [gap,e]
  by_cases hs : 0 < a+b
  · by_cases ht : 0 < c+d
    · have h₁ := log_sum_two ha hc hs ht
      have h₂ := log_sum_two hb hd hs ht
      have hst : a+c+(b+d) = a+b+(c+d) := by ring
      unfold gap
      rw [hst]
      unfold e at *
      linarith only [h₁,h₂]
    · have hcz : c = 0 := by linarith only [ht,hc,hd]
      have hdz : d = 0 := by linarith only [ht,hc,hd]
      simp [hcz,hdz,hz]
  · have haz : a = 0 := by linarith only [hs,ha,hb]
    have hbz : b = 0 := by linarith only [hs,ha,hb]
    simp [haz,hbz,hz]

lemma gap_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    gap (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, gap (a i) (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap,e]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha₀ := ha x (Finset.mem_insert_self _ _)
    have hb₀ := hb x (Finset.mem_insert_self _ _)
    have ha₁ : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb₁ : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    exact (gap_merge ha₀ hb₀ (Finset.sum_nonneg ha₁) (Finset.sum_nonneg hb₁)).trans
      (by linarith only [ih ha₁ hb₁])

lemma gap_images {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (g : ι → κ) (a b : ι → ℝ)
    (hgt : ∀ i ∈ s, g i ∈ t) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ j ∈ t, gap (∑ i ∈ s with g i = j, a i) (∑ i ∈ s with g i = j, b i))
      ≤ ∑ i ∈ s, gap (a i) (b i) := by
  calc
    _ ≤ ∑ j ∈ t, ∑ i ∈ s with g i = j, gap (a i) (b i) :=
      Finset.sum_le_sum (fun j _ => gap_sum _
        a b (fun i hi => ha i (Finset.mem_of_mem_filter i hi))
          (fun i hi => hb i (Finset.mem_of_mem_filter i hi)))
    _ = _ := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.left, fun hi => ⟨hi,hgt i hi⟩⟩

lemma log_collision {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : (∑ i ∈ s, p i) = 1)
    {C : ℝ} (hC : C = ∑ i ∈ s, p i ^ 2) :
    Real.exp (∑ i ∈ s, e (p i)) ≤ C := by
  have hc : 0 < C := by
    rw [hC]
    by_contra hh
    have hg : ∀ i ∈ s, p i = 0 := by
      intro i hi
      have hz : p i ^ 2 ≤ ∑ j ∈ s, p j ^ 2 :=
        Finset.single_le_sum (fun j hj => sq_nonneg (p j)) hi
      have hn : 0 ≤ p i := hp i hi
      nlinarith only [hz,hh,hn]
    have hz : (∑ i ∈ s, p i) = 0 :=
      Finset.sum_eq_zero hg
    linarith only [ht,hz]
  have hh : ∀ i ∈ s, e (p i) - p i*Real.log C ≤ p i^2/C - p i := by
    intro i hi
    by_cases hz : p i = 0
    · simp [hz,e]
    have hpi : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hz)
    have h := Real.log_le_sub_one_of_pos (div_pos hpi hc)
    rw [Real.log_div hz (ne_of_gt hc)] at h
    have hm := mul_le_mul_of_nonneg_left h (hp i hi)
    unfold e
    /- No derivative or floating-point approximations in this inequality. -/
    calc
      p i * Real.log (p i) - p i * Real.log C =
        p i * (Real.log (p i) - Real.log C) := by ring
      _ ≤ p i * (p i / C - 1) := hm
      _ = p i ^ 2 / C - p i := by ring
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    ht, ← hC, div_self (ne_of_gt hc), one_mul, sub_self] at hs
  exact (Real.exp_le_exp.mpr (by linarith only [hs])).trans_eq (Real.exp_log hc)

noncomputable def cost (q : ℕ) (p : ℕ → ℝ) : ℝ :=
  (q:ℝ) * Real.log 2 + ∑ i ∈ Finset.range (2^q), e (p i)

lemma cost_le_collision (q : ℕ) (p : ℕ → ℝ) (hp : ∀ i<2^q, 0 ≤ p i)
    (ht : (∑ i ∈ Finset.range (2^q), p i) = 1) :
    Real.exp (cost q p) ≤ (2:ℝ)^q * (∑ i ∈ Finset.range (2^q), p i^2) := by
  unfold cost
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (log_collision _ _ (fun i hi => hp i (Finset.mem_range.mp hi))
    ht rfl) (by positivity)

lemma cost_step (q : ℕ) (p next : ℕ → ℝ)
    (ht : (∑ i ∈ Finset.range (2^q), p i) = 1)
    (hpair : ∀ i < 2^q, next i + next (i+2^q) = p i) :
    cost (q+1) next = cost q p +
       ∑ i ∈ Finset.range (2^q), gap (next i) (next (i+2^q)) := by
  have htwo : 2^(q+1) = (2:ℕ)^q + 2^q := by rw [pow_succ]; ring
  unfold cost
  rw [htwo,Finset.sum_range_add, Nat.cast_add, Nat.cast_one]
  simp only [gap]
  have he : (∑ i ∈ Finset.range (2^q), e (next (2^q+i))) =
      ∑ i ∈ Finset.range (2^q), e (next (i+2^q)) := by
    exact Finset.sum_congr rfl (fun i _ => by rw [add_comm (2^q : ℕ) i])
  rw [he]
  have hs :
      (∑ i ∈ Finset.range (2^q), (e (next i) + e (next (i+2^q)) -
          e (next i + next (i+2^q)) + (next i + next (i+2^q)) * Real.log 2)) =
      (∑ i ∈ Finset.range (2^q), (e (next i) + e (next (i+2^q)) -
          e (p i) + p i * Real.log 2)) := by
    exact Finset.sum_congr rfl (fun i hi => by rw [hpair i (Finset.mem_range.mp hi)])
  rw [hs,Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ht]
  ring

#print axioms gap_images
#print axioms log_collision
#print axioms cost_le_collision
#print axioms cost_step
#print axioms e_mul
#print axioms gap_half
#print axioms gap_eq_zero_iff
#print axioms gap_nonneg
#print axioms gap_merge
#print axioms gap_sum

end ParityOrbitEntropy


open scoped BigOperators

namespace ParityResidues

def off (r : ℕ) : ℕ := if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5

def f (x : ℕ) : ℕ := 6*(x/4)+off (x%4)

lemma f_shift_four (x t : ℕ) : f (x+4*t)=f x+6*t := by
  unfold f
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4), Nat.add_mul_mod_self_left]
  omega

lemma f_shift_pow (q x t : ℕ) (hq : 1 ≤ q) :
    f (x+2^(q+1)*t)=f x+3*2^q*t := by
  cases q with
  | zero => omega
  | succ j =>
    rw [show 2^(j.succ+1)*t=4*((2:ℕ)^j*t) by
      simp only [Nat.succ_eq_add_one,pow_succ]
      ring]
    rw [f_shift_four, pow_succ]
    ring

lemma f_parity (x : ℕ) : f x % 2 = if x % 4 = 1 then 0 else 1 := by
  unfold f
  have hr : x%4<4 := Nat.mod_lt x (by decide)
  interval_cases h : x%4 <;> simp [off] <;> omega

lemma flip_mod {m : ℕ} (hm : 0 < m) (z : ℕ) :
    (z+3*m) % (m+m) =
      if z % (m+m) < m then z % (m+m)+m else z%(m+m)-m := by
  rw [show z+3*m=z+m+(m+m)*1 by ring]
  rw [Nat.add_mul_mod_self_left, ← Nat.mod_add_mod]
  let r := z % (m+m)
  have hr : r < m+m := Nat.mod_lt _ (by omega)
  change (r+m) % (m+m) = if r<m then r+m else r-m
  by_cases h : r<m
  · rw [if_pos h, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, show r+m = (r-m)+(m+m)*1 by omega]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma lift_flip (q x : ℕ) (hq : 1 ≤ q) :
    f (x+2^(q+1)) % 2^(q+1) =
      if f x % 2^(q+1) < 2^q then f x % 2^(q+1) + 2^q else f x % 2^(q+1) - 2^q := by
  have h := f_shift_pow q x 1 hq
  simp only [mul_one] at h
  rw [h, show 2^(q+1)=2^q+2^q by rw [pow_succ]; ring]
  exact flip_mod (by positivity) _

lemma select_low {m u r : ℕ} (hu : u < m+m) (hr : r < m) (X Y : ℝ) :
    let v := if u<m then u+m else u-m
    (if u=r then X else 0)+(if v=r then Y else 0) =
      if u%m=r then (if u<m then X else Y) else 0 := by
  by_cases hm : u<m
  · simp [hm,Nat.mod_eq_of_lt hm,show u+m ≠ r by omega]
  · have hrm : u%m = u-m := by
      calc
        u%m = ((u-m)+m*1)%m := congrArg (fun uw => uw%m) (by omega)
        _ = u-m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp [hm,hrm,show u ≠ r by omega]

lemma select_high {m u r : ℕ} (hu : u < m+m) (hr : r < m) (X Y : ℝ) :
    let v := if u<m then u+m else u-m
    (if u=r+m then X else 0)+(if v=r+m then Y else 0) =
      if u%m=r then (if u<m then Y else X) else 0 := by
  by_cases hm : u<m
  · simp [hm,Nat.mod_eq_of_lt hm,show u ≠ r+m by omega]
  · have hrm : u%m = u-m := by
      calc
        u%m = ((u-m)+m*1)%m := congrArg (fun uw => uw%m) (by omega)
        _ = u-m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have he : u=r+m ↔ u-m=r := by omega
    simp [hm,hrm,he,show u-m ≠ r+m by omega]

lemma balance_simple {a b : ℝ} (hs : a + b = 1) (ht : a = b/2) :
    a = 1/3 ∧ b = 2/3 := by constructor <;> linarith only [hs,ht]

lemma exact_limiting_collision (m : ℕ) (hm : 0 < m) :
    (2*(m:ℝ)) * (m * ((1:ℝ)/(3*m))^2 + m * ((2:ℝ)/(3*m))^2) = 10/9 := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  field_simp
  ring

#print axioms f_shift_four
#print axioms f_shift_pow
#print axioms f_parity
#print axioms flip_mod
#print axioms lift_flip
#print axioms select_low
#print axioms select_high
#print axioms balance_simple
#print axioms exact_limiting_collision

end ParityResidues

namespace ParityOrbitEntropy

open ParityResidues

lemma lifted_filter_low (m : ℕ) (hm : 0 < m) (T : ℕ → ℕ) (w : ℕ → ℝ)
    (hflip : ∀ x < m+m, T (x+(m+m))%(m+m) =
      if T x%(m+m)<m then T x%(m+m)+m else T x%(m+m)-m)
    (y : ℕ) (hy : y<m) :
    (∑ i ∈ Finset.range ((m+m)+(m+m)) with T i%(m+m)=y, w i) =
      ∑ i ∈ Finset.range (m+m) with T i%(m+m)%m=y,
        (if T i%(m+m)<m then w i else w (i+(m+m))) := by
  rw [Finset.sum_filter, Finset.sum_range_add,Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_comm (m+m) i, hflip i (Finset.mem_range.mp hi)]
  exact select_low (Nat.mod_lt _ (by omega)) hy _ _

lemma lifted_filter_high (m : ℕ) (hm : 0 < m) (T : ℕ → ℕ) (w : ℕ → ℝ)
    (hflip : ∀ x < m+m, T (x+(m+m))%(m+m) =
      if T x%(m+m)<m then T x%(m+m)+m else T x%(m+m)-m)
    (y : ℕ) (hy : y<m) :
    (∑ i ∈ Finset.range ((m+m)+(m+m)) with T i%(m+m)=y+m, w i) =
      ∑ i ∈ Finset.range (m+m) with T i%(m+m)%m=y,
        (if T i%(m+m)<m then w (i+(m+m)) else w i) := by
  rw [Finset.sum_filter, Finset.sum_range_add,Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_comm (m+m) i, hflip i (Finset.mem_range.mp hi)]
  exact select_high (Nat.mod_lt _ (by omega)) hy _ _

lemma gap_stationary_from_flip (m : ℕ) (hm : 0 < m) (T : ℕ → ℕ) (p w : ℕ → ℝ)
    (hflip : ∀ x < m+m, T (x+(m+m))%(m+m) =
      if T x%(m+m)<m then T x%(m+m)+m else T x%(m+m)-m)
    (hw : ∀ i < (m+m)+(m+m), 0 ≤ w i)
    (hp : ∀ y < m+m,
       p y = ∑ i ∈ Finset.range ((m+m)+(m+m)) with T i%(m+m)=y, w i) :
    (∑ y ∈ Finset.range m, gap (p y) (p (y+m))) ≤
      ∑ i ∈ Finset.range (m+m), gap (w i) (w (i+(m+m))) := by
  let g (i : ℕ) := T i%(m+m)%m
  let a (i : ℕ) := if T i%(m+m)<m then w i else w (i+(m+m))
  let b (i : ℕ) := if T i%(m+m)<m then w (i+(m+m)) else w i
  have ha : ∀ i ∈ Finset.range (m+m), 0 ≤ a i := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    dsimp [a]
    split <;> apply hw <;> omega
  have hb : ∀ i ∈ Finset.range (m+m), 0 ≤ b i := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    dsimp [b]
    split <;> apply hw <;> omega
  have hleft :
      (∑ y ∈ Finset.range m, gap (p y) (p (y+m))) =
      ∑ y ∈ Finset.range m, gap (∑ i ∈ Finset.range (m+m) with g i=y, a i)
        (∑ i ∈ Finset.range (m+m) with g i=y, b i) := by
    apply Finset.sum_congr rfl
    intro y hy
    have hy := Finset.mem_range.mp hy
    rw [hp y (by omega), hp (y+m) (by omega),
      lifted_filter_low m hm T w hflip y hy, lifted_filter_high m hm T w hflip y hy]
  rw [hleft]
  calc
    _ ≤ ∑ i ∈ Finset.range (m+m), gap (a i) (b i) :=
      gap_images _ _ g a b (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)) ha hb
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [a,b]
      split <;> simp_all [gap_symm]

#print axioms lifted_filter_low
#print axioms lifted_filter_high
#print axioms gap_stationary_from_flip

end ParityOrbitEntropy

namespace ParityOrbitEntropy

open ParityResidues

structure StationaryFamily (p : ℕ → ℕ → ℝ) : Prop where
  nonnegative : ∀ q i : ℕ, i < 2^q → 0 ≤ p q i
  normalized : ∀ q : ℕ, (∑ i ∈ Finset.range (2^q), p q i) = 1
  compatible : ∀ q i : ℕ, i < 2^q → p (q+1) i+p (q+1) (i+2^q) = p q i
  invariant : ∀ q y : ℕ, 1 ≤ q → y < 2^q →
    p q y = ∑ i ∈ Finset.range (2^(q+1)) with f i%(2^q)=y, p (q+1) i

noncomputable def increment (p : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2^q), gap (p (q+1) i) (p (q+1) (i+2^q))

noncomputable def collision (p : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  (2:ℝ)^q * ∑ i ∈ Finset.range (2^q), (p q i)^2

lemma increment_nonnegative {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ) :
    0 ≤ increment p q := by
  unfold increment
  apply Finset.sum_nonneg
  intro i hi
  have hi := Finset.mem_range.mp hi
  have h : (2:ℕ)^(q+1) = 2^q+2^q := by rw [pow_succ]; ring
  exact gap_nonneg (H.nonnegative _ _ (by omega)) (H.nonnegative _ _ (by omega))

lemma increment_step {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ) (hq : 1 ≤ q) :
    increment p q ≤ increment p (q+1) := by
  unfold increment
  have h₁ : (2:ℕ)^(q+1) = 2^q+2^q := by rw [pow_succ]; ring
  have h₂ : (2:ℕ)^((q+1)+1) = (2^q+2^q)+(2^q+2^q) := by
    rw [pow_succ, h₁]
    ring
  rw [h₁]
  apply gap_stationary_from_flip (2^q) (by positivity) f (p (q+1)) (p (q+1+1))
  · intro x hx
    simpa only [h₁] using lift_flip q x hq
  · intro i hi
    exact H.nonnegative _ _ (by omega)
  · intro y hy
    simpa only [h₁,h₂] using H.invariant (q+1) y (by omega) (by omega)

lemma increment_ge {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    increment p q ≤ increment p (q+n) := by
  induction n with
  | zero => simp
  | succ j ih =>
    exact ih.trans (increment_step H (q+j) (by omega))

lemma cost_growth {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    cost q (p q) + (n:ℝ)*increment p q ≤ cost (q+n) (p (q+n)) := by
  induction n with
  | zero => simp
  | succ j ih =>
    have h := cost_step (q+j) (p (q+j)) (p (q+j+1))
      (H.normalized _) (H.compatible _)
    change cost (q+j+1) (p (q+j+1)) = _ + increment p (q+j) at h
    rw [← Nat.add_assoc, h, Nat.cast_add, Nat.cast_one]
    have hg := increment_ge H q hq j
    linarith only [ih,hg]

lemma collision_growth {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    Real.exp (cost q (p q) + (n:ℝ)*increment p q) ≤ collision p (q+n) :=
  (Real.exp_le_exp.mpr (cost_growth H q hq n)).trans
    (cost_le_collision _ _ (H.nonnegative _) (H.normalized _))

lemma fair_split_at {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) (q : ℕ)
    (hq : increment p q = 0) (i : ℕ) (hi : i<2^q) :
    p (q+1) i = p (q+1) (i+2^q) := by
  have h : (2:ℕ)^(q+1) = 2^q+2^q := by rw [pow_succ]; ring
  have h₀ : 0 ≤ p (q+1) i := H.nonnegative _ _ (by omega)
  have h₁ : 0 ≤ p (q+1) (i+2^q) := H.nonnegative _ _ (by omega)
  apply (gap_eq_zero_iff h₀ h₁).mp
  have hg : gap (p (q+1) i) (p (q+1) (i+2^q)) ≤ increment p q := by
    unfold increment
    apply Finset.single_le_sum _ (Finset.mem_range.mpr hi)
    intro r hr
    have hr := Finset.mem_range.mp hr
    exact gap_nonneg (H.nonnegative _ _ (by omega)) (H.nonnegative _ _ (by omega))
  exact le_antisymm (hq ▸ hg) (gap_nonneg h₀ h₁)

lemma fair_weights {p : ℕ → ℕ → ℝ} (H : StationaryFamily p)
    (F : ∀ q : ℕ, 1 ≤ q → increment p q = 0) : p 1 0 = 1/3 ∧ p 1 1 = 2/3 := by
  have hsum := H.normalized 1
  norm_num [Finset.sum_range_succ] at hsum
  have h0 := H.invariant 1 0 (by decide) (by decide)
  norm_num [Finset.sum_filter, Finset.sum_range_succ, f, off] at h0
  have hpair := H.compatible 1 1 (by decide)
  norm_num at hpair
  have hfair := fair_split_at H 1 (F 1 (by decide)) 1 (by decide)
  norm_num at hfair
  apply balance_simple hsum
  linarith only [h0,hpair,hfair]

lemma fair_all_residues {p : ℕ → ℕ → ℝ} (H : StationaryFamily p)
    (F : ∀ q : ℕ, 1 ≤ q → increment p q = 0) :
    ∀ n r : ℕ, r < 2^(n+1) →
      p (n+1) r = (if r%2=0 then (1:ℝ)/3 else 2/3)/(2:ℝ)^n := by
  have hweights := fair_weights H F
  intro n
  induction n with
  | zero =>
    intro r hr
    have hr' : r<2 := by simpa using hr
    interval_cases r <;> simp [hweights.1,hweights.2]
  | succ n ih =>
    intro r hr
    let m : ℕ := 2^(n+1)
    have hm : m%2=0 := by simp [m,pow_succ]
    have ht : (2:ℕ)^(n.succ+1)=m+m := by
      simp only [m,Nat.succ_eq_add_one,pow_succ]
      ring
    have hr : r<m+m := ht ▸ hr
    have hd (s : ℕ) (hs : s<m) :
        p (n+1+1) s = p (n+1) s / 2 ∧
        p (n+1+1) (s+m) = p (n+1) s / 2 := by
      have hh := fair_split_at H (n+1) (F (n+1) (by omega)) s hs
      have hc := H.compatible (n+1) s hs
      change p (n+1+1) s = p (n+1+1) (s+m) at hh
      change p (n+1+1) s + p (n+1+1) (s+m) = p (n+1) s at hc
      constructor <;> linarith only [hh,hc]
    have he (z : ℝ) : (z / (2:ℝ)^n) / 2 = z / (2:ℝ)^n.succ := by
      rw [pow_succ]
      field_simp
    have heq : n.succ+1=n+1+1 := rfl
    rw [heq]
    by_cases h : r<m
    · rw [(hd r h).1, ih r h, he]
    · let s := r-m
      have hs : s<m := by dsimp [s]; omega
      have hrs : s+m=r := by dsimp [s]; omega
      have hmod : s%2=r%2 := by
        calc
          s%2 = (s+m)%2 := by rw [Nat.add_mod, hm,add_zero,Nat.mod_mod]
          _ = r%2 := congrArg (fun t : ℕ => t%2) hrs
      rw [← hrs, (hd s hs).2, ih s hs, show (s+m)%2=s%2 by rw [hrs,← hmod], he]

theorem invariant_collision_dichotomy {p : ℕ → ℕ → ℝ} (H : StationaryFamily p) :
    (∀ n r : ℕ, r < 2^(n+1) →
      p (n+1) r = (if r%2=0 then (1:ℝ)/3 else 2/3)/(2:ℝ)^n) ∨
    (∃ q : ℕ, ∃ c δ : ℝ, 1 ≤ q ∧ 0 < c ∧ 0 < δ ∧
      ∀ n : ℕ, c * Real.exp ((n:ℝ)*δ) ≤ collision p (q+n)) := by
  by_cases F : ∀ q : ℕ, 1 ≤ q → increment p q = 0
  · exact Or.inl (fair_all_residues H F)
  · push Not at F
    obtain ⟨q,hq,hne⟩ := F
    have hd := lt_of_le_of_ne (increment_nonnegative H q) (Ne.symm hne)
    refine Or.inr ⟨q, Real.exp (cost q (p q)), increment p q, hq, Real.exp_pos _, hd, ?_⟩
    intro n
    rw [← Real.exp_add]
    exact collision_growth H q hq n

theorem eventually_linear_forces_fair {p : ℕ → ℕ → ℝ} (H : StationaryFamily p)
    (hg : ∃ N : ℕ, ∀ q ≥ N, collision p q ≤ q) :
    ∀ n r : ℕ, r < 2^(n+1) →
      p (n+1) r = (if r%2=0 then (1:ℝ)/3 else 2/3)/(2:ℝ)^n := by
  rcases invariant_collision_dichotomy H with hfair | ⟨q,c,δ,hq,hc,hδ,hlo⟩
  · exact hfair
  obtain ⟨N,hN⟩ := hg
  let A := c*δ^2/2
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((N:ℝ)+(q:ℝ)+2/A+1)
  have hnpos : 0<(n:ℝ) := by
    have htwo : 0 < 2/A := by positivity
    linarith only [hn,htwo,(show 0 ≤ (N:ℝ) by positivity),(show 0 ≤ (q:ℝ) by positivity)]
  have hAt : 2 < (n:ℝ)*A := (div_lt_iff₀ hA).mp (by
    linarith only [hn,(show 0 ≤ (N:ℝ) by positivity),(show 0 ≤ (q:ℝ) by positivity)])
  have hNn : N ≤ n := by
    have htwo : 0 < 2/A := by positivity
    have hd : (N:ℝ) ≤ n := by linarith only [hn,htwo,(show 0 ≤ (q:ℝ) by positivity)]
    exact_mod_cast hd
  have hqn : (q:ℝ) ≤ n := by
    have htwo : 0 < 2/A := by positivity
    linarith only [hn,htwo,(show 0 ≤ (N:ℝ) by positivity)]
  have hexp : ((n:ℝ)*δ)^2/2 ≤ Real.exp ((n:ℝ)*δ) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (n:ℝ)*δ by positivity)
    linarith only [h,(show 0 ≤ (n:ℝ)*δ by positivity)]
  have hsq : A*(n:ℝ)^2 ≤ c*Real.exp ((n:ℝ)*δ) := by
    calc
      _ = c*(((n:ℝ)*δ)^2/2) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hc.le
  have hupper := hN (q+n) (by omega : N ≤ q+n)
  rw [Nat.cast_add] at hupper
  have hbig : 2*(n:ℝ) < A*(n:ℝ)^2 := by
    nlinarith only [mul_lt_mul_of_pos_left hAt hnpos]
  exfalso
  linarith only [hbig,hsq,hlo n,hupper,hqn]

#print axioms increment_step
#print axioms collision_growth
#print axioms fair_split_at
#print axioms fair_all_residues
#print axioms invariant_collision_dichotomy
#print axioms eventually_linear_forces_fair

end ParityOrbitEntropy
