import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/- Independent supplement to mse-158293, by @science-prince.
   f and u are the original definitions by @SulkBash. H2, the elementary
   shift, discrepancy and Cauchy lemmas are from the merged reduction by
   @perturbedmuffin. The sliding-window estimates below adapt that reduction
   to signed observables. This file does not assume a conjecture is true. -/
namespace DyadicTransfer
open Finset Filter Topology
open scoped Classical
def f (m : ℕ) : ℕ :=
  if m % 4 = 0 then 6 * (m / 4) + 1
  else if m % 4 = 1 then 6 * (m / 4) + 2
  else if m % 4 = 2 then 6 * (m / 4) + 3
  else 6 * (m / 4) + 5

/-- The orbit `u_0 = 2`, `u_{k+1} = f (u_k)`. -/
def u (k : ℕ) : ℕ := f^[k] 2

lemma shift_four (x t : ℕ) : f (x + 4 * t) = f x + 6 * t := by
  unfold f
  split_ifs <;> omega

lemma iterate_dyadic_shift (k x t : ℕ) :
    f^[k] (x + 2 ^ (k + 1) * t) = f^[k] x + 2 * 3 ^ k * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1 + 1) * t = 2 ^ (k + 1) * (2 * t) by rw [pow_succ]; ring]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [show 2 * 3 ^ k * (2 * t) = 4 * (3 ^ k * t) by ring, shift_four, pow_succ 3 k]
    ring

lemma next_odd_iff (m : ℕ) : Odd (f m) ↔ m % 4 ≠ 1 := by
  rw [Nat.odd_iff]
  unfold f
  split_ifs <;> omega

lemma prefix_increment (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ((Finset.range (K+1)).filter P).card =
    ((Finset.range K).filter P).card + (if P K then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P K <;> simp [h]

lemma parity_discrepancy (K : ℕ) :
    3 * ((Finset.range K).filter (fun k => Odd (u k))).card +
      ((Finset.range K).filter (fun k => u k % 4 = 1)).card +
      2 * (if Odd (u K) then 1 else 0) =
    2 * K + ((Finset.range K).filter (fun k => u k % 4 = 3)).card := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [prefix_increment, prefix_increment, prefix_increment]
    have hstep : u (K+1) = f (u K) := Function.iterate_succ_apply' _ _ _
    have hnext : Odd (f (u K)) ↔ u K % 4 ≠ 1 := next_odd_iff _
    simp only [hstep] at *
    simp only [hnext]
    simp only [Nat.odd_iff] at ih ⊢
    split_ifs at * <;> omega

lemma shifted_sum_bound (b : ℕ → ℝ) (hb0 : ∀ n, -1 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    (K i : ℕ) : |(∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k + i)| ≤ 2*i := by
  have split := (sum_range_add b K i).symm.trans
    ((congrArg (fun t => ∑ k ∈ range t, b k) (Nat.add_comm K i)).trans (sum_range_add b i K))
  have identity : (∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k + i) =
      (∑ j ∈ range i, b j) - ∑ j ∈ range i, b (K + j) := by
    simp only [Nat.add_comm i] at split
    linarith
  have bounds (s : ℕ) : -(i:ℝ) ≤ ∑ j ∈ range i, b (s + j) ∧ (∑ j ∈ range i, b (s + j)) ≤ i := by
    constructor
    · simpa using (sum_le_sum fun j (_:j ∈ range i) => hb0 (s + j))
    · calc
        _ ≤ ∑ _j ∈ range i, (1 : ℝ) := sum_le_sum fun j _ => hb1 (s + j)
        _ = _ := by simp
  have hstart := bounds 0
  simp only [zero_add] at hstart
  have hend := bounds K
  rw [identity, abs_le]
  constructor <;> linarith

/-- The scalar Cesàro mean differs from its sliding-window average by at most twice L/K. -/
lemma window_average_bound (b : ℕ → ℝ) (hb0 : ∀ n, -1 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    {L : ℕ} (hL : 0 < L) (K : ℕ) :
    |(∑ k ∈ range K, b k) / K - (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L)| ≤ (2*L)/K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have Lpos : (0 : ℝ) < L := by exact_mod_cast hL
  have Kpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hm : (0 : ℝ) < K * L := mul_pos Kpos Lpos
  have eqn : (∑ k ∈ range K, b k) / K - (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L) =
      (∑ i ∈ range L, ((∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k+i))) / (K*L) := by
    rw [sum_sub_distrib, sum_comm (s := range K) (t := range L)]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [eqn, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have h : |∑ i ∈ range L, ((∑ k ∈ range K, b k) - ∑ k ∈ range K, b (k+i))| ≤ (2*L:ℝ)*L := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i ∈ range L, (2*L : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact (shifted_sum_bound b hb0 hb1 K i).trans (by gcongr; exact (mem_range.mp hi).le)
      _ = _ := by simp; ring
  calc
    _ ≤ (2*L : ℝ) * L := h
    _ = (2*L : ℝ) / K * (K * L) := by field_simp

/-- Averaging all fixed-length windows preserves any limiting Cesàro mean. -/
lemma window_average (b : ℕ → ℝ) (hb0 : ∀ n, -1 ≤ b n) (hb1 : ∀ n, b n ≤ 1)
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, b k) / K -
      (∑ k ∈ range K, ∑ i ∈ range L, b (k+i)) / (K*L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (window_average_bound b hb0 hb1 hL)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)


lemma bin_cauchy {ι : Type*} (s : Finset ι) (h g : ι → ℝ) {Q K L A B : ℝ}
    (hQ : 0 < Q) (hK : 0 < K) (hL : 0 < L)
    (hh : (∑ i ∈ s, h i^2)*Q ≤ B*K^2)
    (hg : (∑ i ∈ s, g i^2) ≤ A*Q*L) :
    |(∑ i ∈ s, h i*g i)/(K*L)| ≤ Real.sqrt (A*B/L) := by
  have hH : (∑ i ∈ s, h i^2) ≤ B*K^2/Q := (le_div_iff₀ hQ).mpr hh
  have hHpos : 0 ≤ ∑ i ∈ s, h i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGpos : 0 ≤ ∑ i ∈ s, g i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS := (Finset.sum_mul_sq_le_sq_mul_sq s h g).trans <|
    mul_le_mul hH hg hGpos (hHpos.trans hH)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, div_pow, div_le_iff₀ (by positivity)]
  apply hCS.trans_eq
  field_simp

lemma bin_cauchy_linear {ι : Type*} (s : Finset ι) (h g : ι → ℝ) {Q K L A β : ℝ}
    (hQ : 0 < Q) (hK : 0 < K) (hL : 0 < L)
    (hh : (∑ i ∈ s, h i^2)*Q ≤ β*L*K^2)
    (hg : (∑ i ∈ s, g i^2) ≤ A*Q*L) :
    |(∑ i ∈ s, h i*g i)/(K*L)| ≤ Real.sqrt (A*β) := by
  have hc := bin_cauchy s h g hQ hK hL hh hg
  rwa [show A*(β*L)/L = A*β by field_simp] at hc


def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  let Q := 2^(L+1)
  let h := fun r : ℕ => (((range K).filter fun k => u k % Q = r).card : ℝ)
  (∑ r ∈ range Q, (h r)^2)*(Q:ℝ) ≤ η*L*(K:ℝ)^2

lemma twice {M : ℕ} {φ : ℕ → ℝ} (a : ∀ x, φ (x+M) = -φ x) (r t : ℕ) :
    φ (r + 2*M*t) = φ r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + 2*M*(t+1) = r+2*M*t+M+M by ring,a,a,neg_neg,ih]

lemma lift_flip (d : ℕ) (φ : ℕ → ℝ) (a : ∀ x, φ (x+2^(d+1)) = -φ x)
    (i r : ℕ) : φ (f^[i] (r+2^(d+i+1))) = -φ (f^[i] r) := by
  have hs := iterate_dyadic_shift i r (2^d)
  rw [←pow_add,show i+1+d=d+i+1 by omega] at hs
  obtain ⟨t,ht⟩ := (show Odd (3^i) by rw [Nat.odd_iff];simp [Nat.pow_mod])
  rw [hs,ht,show f^[i] r+2*(2*t+1)*2^d = f^[i] r + 2*2^(d+1)*t+2^(d+1) by rw [pow_succ];ring,
    a,twice a]

lemma lift_early (d : ℕ) (φ : ℕ → ℝ) (a : ∀ x, φ (x+2^(d+1)) = -φ x)
    (i L r : ℕ) (hi : i < L) : φ (f^[i] (r+2^(d+L+1))) = φ (f^[i] r) := by
  rw [show 2^(d+L+1) = 2*2^(d+i+1)*2^(L-i-1) by rw [←pow_succ',←pow_add];congr 1;omega]
  exact twice (φ:=fun y => φ (f^[i] y)) (M:=2^(d+i+1)) (fun x => lift_flip d φ a i x) r _

noncomputable def W (φ : ℕ → ℝ) (L r : ℕ) := ∑ i ∈ range L, φ (f^[i] r)

theorem energy (d : ℕ) (φ : ℕ → ℝ) (a : ∀ x, φ (x+2^(d+1)) = -φ x)
    (b : ∀ x, |φ x| ≤ 1) (L : ℕ) :
    (∑ r ∈ range (2^(d+L+1)), W φ L r ^ 2) ≤ (2^(d+L+1):ℝ)*L := by
  induction L with
  | zero => simp [W]
  | succ L ih =>
    have h (r : ℕ) : W φ (L+1) r ^ 2 + W φ (L+1) (2^(d+L+1)+r) ^ 2 ≤ 2*(W φ L r^2+1) := by
      have hs : W φ L (r+2^(d+L+1))=W φ L r :=
        sum_congr rfl fun i hi => lift_early d φ a i L r (mem_range.mp hi)
      have inc (j : ℕ) : W φ (L+1) j = W φ L j + φ (f^[L] j) := sum_range_succ _ _
      rw [Nat.add_comm _ r,inc,inc,hs,lift_flip d φ a]
      nlinarith [abs_le.mp (b (f^[L] r)) |>.1,abs_le.mp (b (f^[L] r)) |>.2]
    rw [show 2^(d+(L+1)+1) = 2^(d+L+1)+2^(d+L+1) by rw [←Nat.add_assoc d L 1,pow_succ];omega,
      sum_range_add,←sum_add_distrib]
    refine (sum_le_sum fun r _ => h r).trans ?_
    rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [←Nat.add_assoc d L 1,pow_succ _ (d+L+1)]
    linarith

lemma bins (d : ℕ) (φ : ℕ → ℝ) (a : ∀ x, φ (x+2^(d+1)) = -φ x) (L K : ℕ) :
    let Q := 2^(d+L+1)
    let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
    (∑ r ∈ range Q, h r * W φ L r) = ∑ k ∈ range K, ∑ i ∈ range L, φ (u (k+i)) := by
  intro Q h
  have maps (k : ℕ) (_ : k ∈ range K) : u k % Q ∈ range Q :=
    mem_range.mpr (Nat.mod_lt _ (by dsimp [Q];positivity))
  calc
    _ = ∑ k ∈ range K, W φ L (u k % Q) := by
      simpa only [h,sum_const,nsmul_eq_mul] using sum_fiberwise_of_maps_to' maps (W φ L)
    _ = _ := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
      have he : i<L := mem_range.mp hi
      have eq : Q = 2*2^(d+i+1)*2^(L-i-1) := by
        dsimp [Q];rw [←pow_succ',←pow_add];congr 1;omega
      have horbit : u (k+i) = f^[i] (u k) := by
        rw [u,Nat.add_comm k i,Function.iterate_add_apply];rfl
      have hm := twice (φ:=fun y => φ (f^[i] y)) (M:=2^(d+i+1)) (fun x => lift_flip d φ a i x) (u k%Q) (2^(L-i-1)*(u k/Q))
      rw [←mul_assoc,←eq,Nat.mod_add_div] at hm
      rw [horbit,hm]

theorem antiperiodic_zero (c : H2) (d : ℕ) (φ : ℕ → ℝ)
    (a : ∀ x, φ (x+2^(d+1)) = -φ x) (b : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, φ (u k))/K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε^2/32
  have hη : 0 < η := by dsimp [η];positivity
  have shift : Tendsto (fun L : ℕ => d+L) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_add_left L d) tendsto_id
  obtain ⟨L,hL,hcoll⟩ := ((eventually_gt_atTop d).and (shift.eventually (c η hη))).exists
  have hp : 0<L := by omega
  let Q := 2^(d+L+1)
  have hQ : (0:ℝ) < Q := by dsimp [Q];positivity
  have hL' : (0:ℝ) < L := by exact_mod_cast hp
  have small : Real.sqrt (1*(2*η)) < ε/2 := by
    apply (Real.sqrt_lt' (by positivity : 0 < ε/2)).mpr
    dsimp [η];nlinarith [sq_pos_of_pos hε]
  have hw := Metric.tendsto_nhds.mp (window_average (fun k => φ (u k))
    (fun k => (abs_le.mp (b (u k))).1) (fun k => (abs_le.mp (b (u k))).2) hp)
    (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),hcoll,hw] with K hK hE hw'
  let h (r : ℕ) := (((range K).filter (fun k => u k % Q = r)).card : ℝ)
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hc : (∑ r ∈ range Q, h r^2)*Q ≤ (2*η)*L*(K:ℝ)^2 := by
    refine le_trans hE ?_
    have hbound : ((d+L:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show d+L ≤ 2*L by omega)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hbound hη.le]
  have hg : (∑ r ∈ range Q, W φ L r ^ 2) ≤ (1:ℝ)*Q*L := by
    dsimp [Q];push_cast;rw [one_mul]; exact energy d φ a b L
  have hz := bin_cauchy_linear (range Q) h (W φ L) hQ hK' hL' hc hg
  have hs : (∑ r ∈ range Q, h r * W φ L r) = ∑ k ∈ range K, ∑ i ∈ range L, φ (u (k+i)) :=
    bins d φ a L K
  rw [hs] at hz
  simp only [Real.dist_eq,sub_zero] at hw' ⊢
  have htri := abs_sub_le ((∑ k ∈ range K, φ (u k))/(K:ℝ))
      ((∑ k ∈ range K, ∑ i ∈ range L, φ (u (k+i)))/((K:ℝ)*L)) 0
  rw [sub_zero,sub_zero] at htri
  linarith [hz.trans_lt small]

noncomputable def I (Q r y : ℕ) : ℝ := if y%Q=r then 1 else 0
noncomputable def rate (Q r K : ℕ) := (∑ k ∈ range K, I Q r (u k))/(K:ℝ)

lemma flipI {Q r : ℕ} (hr : r < Q) (x : ℕ) :
    I (2*Q) r (x+Q) - I (2*Q) (r+Q) (x+Q) = -(I (2*Q) r x - I (2*Q) (r+Q) x) := by
  unfold I
  have hp : 0<Q := by omega
  have hm := Nat.mod_lt x (show 0 < 2*Q by omega)
  rw [Nat.add_mod x Q, Nat.mod_eq_of_lt (show Q<2*Q by omega)]
  by_cases h : x%(2*Q)<Q
  · rw [Nat.mod_eq_of_lt (show x%(2*Q)+Q<2*Q by omega)]
    split_ifs <;> first | (exfalso;omega) | norm_num
  · rw [Nat.mod_eq_sub_mod (show 2*Q ≤ x%(2*Q)+Q by omega),
      Nat.mod_eq_of_lt (show x%(2*Q)+Q-2*Q<2*Q by omega)]
    split_ifs <;> first | (exfalso;omega) | norm_num

lemma splitI {Q r : ℕ} (hr : r < Q) (x : ℕ) :
    I Q r x = I (2*Q) r x + I (2*Q) (r+Q) x := by
  unfold I
  have hm := Nat.mod_lt x (show 0<2*Q by omega)
  rw [←Nat.mod_mod_of_dvd x (dvd_mul_left Q 2)]
  by_cases h : x%(2*Q)<Q
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> first | (exfalso;omega) | norm_num
  · rw [Nat.mod_eq_sub_mod (show Q ≤ x%(2*Q) by omega),
      Nat.mod_eq_of_lt (show x%(2*Q)-Q<Q by omega)]
    split_ifs <;> first | (exfalso;omega) | norm_num

lemma split_rate {Q r : ℕ} (hr : r < Q) (K : ℕ) :
    rate Q r K = rate (2*Q) r K + rate (2*Q) (r+Q) K := by
  unfold rate
  simp_rw [splitI hr, sum_add_distrib, add_div]

lemma diff_rate (c : H2) (d r : ℕ) (hr : r<2^(d+1)) :
    let Q := 2^(d+1)
    Tendsto (fun K => rate (2*Q) r K - rate (2*Q) (r+Q) K) atTop (𝓝 0) := by
  intro Q
  have h := antiperiodic_zero c d (fun x => I (2*Q) r x - I (2*Q) (r+Q) x)
    (flipI hr) (by intro x;unfold I;split_ifs <;> norm_num)
  simpa only [rate,sum_sub_distrib,sub_div] using h

lemma rate_count (Q r K : ℕ) :
    rate Q r K = (((range K).filter fun k => u k%Q=r).card:ℝ)/K := by
  simp [rate,I]

lemma parity_rate (c : H2) : Tendsto (rate 2 1) atTop (𝓝 (2/3)) := by
  have h := diff_rate c 0 1 (by decide)
  change Tendsto (fun K => rate 4 1 K - rate 4 3 K) atTop (𝓝 0) at h
  let e (K : ℕ) := (2:ℝ)*(if Odd (u K) then 1 else 0)/(K:ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero (fun K => by dsimp [e];split <;> positivity) _
      (show Tendsto (fun K : ℕ => (2:ℝ)/K) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    intro K;dsimp [e];split <;> simp; positivity
  have hu := (((tendsto_const_nhds (x:=(2:ℝ))).sub h).sub he).div_const (3:ℝ)
  simp only [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
  have hK' : (0:ℝ)<K := by exact_mod_cast hK
  have ha := parity_discrepancy K
  simp only [Nat.odd_iff] at ha
  have hb : (3:ℝ)*((range K).filter (fun k => u k%2 = 1)).card+
      ((range K).filter (fun k => u k%4 = 1)).card+
      2*(if u K%2 = 1 then 1 else 0) =
      2*K + ((range K).filter (fun k => u k%4 = 3)).card := by
    exact_mod_cast ha
  simp only [rate_count,e,Nat.odd_iff]
  field_simp
  linarith

noncomputable def wt (r : ℕ) : ℝ := if r%2=0 then 1 else 2
def Law : Prop :=
    ∀ d r : ℕ, r<2^(d+1) → Tendsto (rate (2^(d+1)) r) atTop (𝓝 (wt r/(3*2^d)))

theorem all_marginals (c : H2) : Law := by
  intro d
  induction d with
  | zero =>
    intro r hr
    have ho := parity_rate c
    norm_num at hr
    interval_cases r
    · norm_num [wt]
      have he := (tendsto_const_nhds (x:=(1:ℝ))).sub ho
      norm_num at he
      refine he.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
      have hK' : (0:ℝ)<K := by exact_mod_cast hK
      have hs := split_rate (Q:=1) (r:=0) (by decide) K
      have ht : rate 1 0 K = 1 := by
        simp only [rate,I,Nat.mod_one,if_true,sum_const,card_range,nsmul_eq_mul,mul_one]
        exact div_self hK'.ne'
      norm_num at hs
      linarith
    · simpa [wt] using ho
  | succ d ih =>
    let Q := 2^(d+1)
    have hQ : Q%2=0 := by dsimp [Q];rw [pow_succ];omega
    have both (s : ℕ) (hs : s<Q) :
        Tendsto (rate (2*Q) s) atTop (𝓝 (wt s/(3*2^(d+1)))) ∧
        Tendsto (rate (2*Q) (s+Q)) atTop (𝓝 (wt (s+Q)/(3*2^(d+1)))) := by
      have hf : Tendsto (fun K => rate (2*Q) s K-rate (2*Q) (s+Q) K) atTop (𝓝 0) := diff_rate c d s hs
      have hg : Tendsto (rate Q s) atTop (𝓝 (wt s/(3*2^d))) := ih s hs
      have hw : wt (s+Q)=wt s := by simp [wt,Nat.add_mod,hQ]
      rw [hw,show wt s/(3*2^(d+1)) = wt s/(3*2^d)/2 by rw [pow_succ];ring]
      constructor
      · have ha := (hg.add hf).div_const (2:ℝ)
        rw [add_zero] at ha
        exact ha.congr' (Eventually.of_forall fun K => by linarith [split_rate hs K])
      · have ha := (hg.sub hf).div_const (2:ℝ)
        rw [sub_zero] at ha
        exact ha.congr' (Eventually.of_forall fun K => by linarith [split_rate hs K])
    intro r hr
    rw [pow_succ' 2 (d+1)] at hr ⊢
    by_cases h : r<Q
    · exact (both r h).1
    · have hl : r-Q<Q := by change r<2*Q at hr;omega
      have hb := (both (r-Q) hl).2
      rw [Nat.sub_add_cancel (by omega : Q ≤ r)] at hb
      exact hb

lemma weight_sum (m : ℕ) : (∑ r ∈ range (2*m), wt r ^ 2) = 5*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ,sum_range_succ,ih]
    have h0 : wt (2*m) = 1 := by unfold wt;split <;> first |rfl|omega
    have h1 : wt (2*m+1) = 2 := by unfold wt;split <;> first |rfl|omega
    rw [h0,h1,Nat.cast_succ]
    ring

theorem collision_limit (h : Law) (L : ℕ) :
    let Q := 2^(L+1)
    Tendsto (fun K => (∑ r ∈ range Q, rate Q r K ^ 2)*(Q:ℝ)) atTop (𝓝 (10/9)) := by
  intro Q
  have ha : Tendsto (fun K => ∑ r ∈ range Q, rate Q r K ^ 2) atTop
      (𝓝 (∑ r ∈ range Q, (wt r / (3*2^L)) ^ 2)) := by
    apply tendsto_finsetSum
    intro r hr
    exact (h L r (mem_range.mp hr)).pow 2
  have hb : (∑ r ∈ range Q, (wt r / (3*2^L)) ^ 2) * (Q:ℝ) = 10/9 := by
    have he : Q = 2*2^L := pow_succ' _ _
    simp_rw [div_pow,div_eq_mul_inv]
    rw [← sum_mul,he,weight_sum]
    push_cast
    field_simp
    <;> ring
  rw [←hb]
  exact ha.mul_const _

theorem law_implies_collision (h : Law) : H2 := by
  intro η hη
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2/η))] with L hL
  have hm : (2:ℝ) ≤ η*L := by rw [mul_comm];exact (div_le_iff₀ hη).mp hL
  have hu := (collision_limit h L).eventually (Iio_mem_nhds (by norm_num : (10:ℝ)/9 < 2))
  filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with K hK hp
  dsimp only
  have hp' : (0:ℝ)<K := by exact_mod_cast hp
  let Q := 2^(L+1)
  change (∑ r ∈ range Q, rate Q r K ^ 2)*(Q:ℝ)<2 at hK
  simp_rw [rate_count, div_pow, div_eq_mul_inv] at hK
  rw [←sum_mul,mul_right_comm, ←div_eq_mul_inv] at hK
  exact (div_le_iff₀ (sq_pos_of_pos hp')).mp (hK.le.trans hm)

theorem collision_iff : H2 ↔ Law := ⟨all_marginals,law_implies_collision⟩

#print axioms antiperiodic_zero
#print axioms all_marginals
#print axioms collision_limit
#print axioms collision_iff
end DyadicTransfer
