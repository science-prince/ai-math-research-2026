import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace AcuteOrthoscheme

noncomputable def gram (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -Real.cos u, 0, 0;
     -Real.cos u, 1, -(1/2), 0;
     0, -(1/2), 1, -(1/2);
     0, 0, -(1/2), 1]

noncomputable def determinant (u : ℝ) : ℝ := (1 - 3 * Real.cos (2*u)) / 8

theorem gram_det (u : ℝ) : (gram u).det = determinant u := by
  rw [determinant, Real.cos_two_mul]
  have hh : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  simp [gram, Matrix.det_succ_row_zero, Fin.sum_univ_succ, hh]
  ring_nf

theorem exists_odd_inverse (m n : ℕ) (h : m.Coprime n) :
    ∃ k : ℕ, k.Coprime (2*n) ∧ Nat.ModEq n (k*m) 1 := by
  let a := ((m : ZMod n)⁻¹).val
  have ha : Nat.ModEq n (a*m) 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [a, Nat.cast_mul] using ZMod.val_inv_mul h
  have hac : a.Coprime n := Nat.coprime_of_mul_modEq_one _ ha
  by_cases hoa : Odd a
  · exact ⟨a, hoa.coprime_two_right.mul_right hac, ha⟩
  · have hon : Odd n := by
      by_contra hn
      have hea : Even a := Nat.not_odd_iff_even.mp hoa
      have hen : Even n := Nat.not_odd_iff_even.mp hn
      have hd : 2 ∣ a.gcd n := Nat.dvd_gcd (even_iff_two_dvd.mp hea) (even_iff_two_dvd.mp hen)
      rw [hac.gcd_eq_one] at hd
      norm_num at hd
    have hoa' : Odd (a+n) := by
      rw [Nat.odd_iff] at hoa hon ⊢
      omega
    have ha' : Nat.ModEq n ((a+n)*m) 1 := by
      rw [add_mul, Nat.add_modulus_mul_modEq_iff]
      exact ha
    exact ⟨a+n, hoa'.coprime_two_right.mul_right
      (Nat.coprime_of_mul_modEq_one _ ha'), ha'⟩

theorem cos_mul_mod (s n : ℕ) (hn : 0 < n) :
    Real.cos (2 * (s : ℝ) * Real.pi / n) =
      Real.cos (2 * ((s % n : ℕ) : ℝ) * Real.pi / n) := by
  have he := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mod_add_div s n)
  push_cast at he
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hθ : 2 * (s : ℝ) * Real.pi / n =
      2 * ((s % n : ℕ) : ℝ)*Real.pi/n + ((s/n : ℕ) : ℝ)*(2*Real.pi) := by
    field_simp [hn']
    rw [← he]
  rw [hθ, Real.cos_add_nat_mul_two_pi]

theorem determinant_minimum
    (m n : ℕ) (h : m.Coprime n) (hn : 3 ≤ n) :
    (∀ k : ℕ, k.Coprime (2*n) →
      determinant (Real.pi / n) ≤ determinant ((k : ℝ)*(m*Real.pi/n))) ∧
    ∃ k : ℕ, k.Coprime (2*n) ∧
      determinant ((k : ℝ)*(m*Real.pi/n)) = determinant (Real.pi/n) := by
  have hpos : 0 < n := by omega
  have ht (k : ℕ) : Real.cos (2*((k : ℝ)*(m*Real.pi/n))) =
      Real.cos (2 * (((k*m)%n : ℕ) : ℝ) * Real.pi/n) := by
    convert cos_mul_mod (k*m) n hpos using 2
    push_cast
    ring
  constructor
  · intro k hk
    have hk' : k.Coprime n := (Nat.coprime_mul_iff_right.mp hk).2
    have hrlt : (k*m)%n < n := Nat.mod_lt _ hpos
    have hrc : ((k*m)%n).Coprime n :=
      (ZMod.coprime_mod_iff_coprime _ _).mpr (hk'.mul_left h)
    have hrpos : 1 ≤ (k*m)%n := by
      by_contra hh
      have he : (k*m)%n = 0 := by omega
      rw [he, Nat.coprime_zero_left] at hrc
      omega
    let r := (k*m)%n
    let q := min r (n-r)
    have hqpos : (1:ℕ) ≤ q := by
      dsimp [q, r]
      omega
    have hqhi : 2*q ≤ n := by
      dsimp [q, r]
      omega
    have hfold : Real.cos (2 * (r:ℝ) * Real.pi / n) =
        Real.cos (2 * (q:ℝ) * Real.pi / n) := by
      by_cases hle : r ≤ n-r
      · simp [q, min_eq_left hle]
      · have hge : n-r ≤ r := by omega
        rw [show q = n-r by exact min_eq_right hge, Nat.cast_sub (show r ≤ n by exact hrlt.le)]
        rw [show 2 * ((n : ℝ) - r) * Real.pi / n =
            1 * (2*Real.pi) - (2*(r:ℝ)*Real.pi/n) by
          have hnne : (n:ℝ) ≠ 0 := by positivity
          field_simp [hnne]]
        simpa only [Nat.cast_one, one_mul] using
          (Real.cos_nat_mul_two_pi_sub (2*(r:ℝ)*Real.pi/n) 1).symm
    have hπ := Real.pi_pos
    have hqposR : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hqpos
    have hqhiR : 2*(q:ℝ) ≤ (n:ℝ) := by exact_mod_cast hqhi
    have hnR : (0:ℝ) < (n:ℝ) := by positivity
    have hcos : Real.cos (2*(q:ℝ)*Real.pi/n) ≤ Real.cos (2*Real.pi/n) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · apply (div_le_iff₀ hnR).mpr
        nlinarith
      · apply (div_le_div_iff_of_pos_right hnR).mpr
        nlinarith
    unfold determinant
    rw [ht k, show ((k*m)%n : ℕ) = r from rfl, hfold, ← mul_div_assoc]
    linarith
  · obtain ⟨k,hk,he⟩ := exists_odd_inverse m n h
    have he' : (k*m)%n = 1 := (show (k*m)%n = 1%n from he).trans
      (Nat.mod_eq_of_lt (show 1 < n by omega))
    refine ⟨k,hk,?_⟩
    unfold determinant
    rw [ht k, he']
    push_cast
    ring

theorem determinant_le_neg_six (n : ℕ) (hn : 6 ≤ n) :
    determinant (Real.pi/n) ≤ -(1:ℝ)/16 := by
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hf : 2*(Real.pi/n) ≤ Real.pi/3 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show (0:ℝ) < n by positivity)).mpr
    nlinarith [Real.pi_pos]
  have hc : Real.cos (Real.pi/3) ≤ Real.cos (2*(Real.pi/n)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hf
  rw [Real.cos_pi_div_three] at hc
  unfold determinant
  linarith

theorem determinant_positive_small (n : ℕ) (hn₁ : 3 ≤ n) (hn₂ : n ≤ 5) :
    0 < determinant (Real.pi/n) := by
  have hnR : (n:ℝ) ≤ 5 := by exact_mod_cast hn₂
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn₁
  have hnpos : (0:ℝ) < n := by positivity
  have h₁ : 2*(Real.pi/5) ≤ 2*(Real.pi/n) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (le_div_iff₀ hnpos).mpr
    nlinarith [Real.pi_pos]
  have h₂ : 2*(Real.pi/n) ≤ Real.pi := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hnpos).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h₂ h₁
  rw [Real.cos_two_mul (Real.pi/5), Real.cos_pi_div_five] at hc
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs : Real.sqrt 5 < 7/3 := by
    by_contra! ht
    have hp := mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ Real.sqrt 5 + 7/3 by positivity)
    nlinarith
  unfold determinant
  nlinarith

theorem all_conjugates_positive_iff (m n : ℕ) (h : m.Coprime n) (hn : 3 ≤ n) :
    (∀ k : ℕ, Nat.Coprime k (2*n) → 0 < (gram ((k:ℝ)*(m*Real.pi/n))).det) ↔ n ≤ 5 := by
  rcases determinant_minimum m n h hn with ⟨hlow,k,hk,he⟩
  simp only [gram_det]
  constructor
  · intro hi
    by_contra! hn5
    have := determinant_le_neg_six n (by omega)
    have hh := hi k hk
    linarith
  · intro hi j hj
    exact (determinant_positive_small n hn hi).trans_le (hlow j hj)

/-- The open interval |t| < 1/10 after the source substitution
    u/π = 1/4 + t/2 has only 1/4 among the all-positive cases. -/
theorem acute_window_denominator
    (m n : ℕ) (hn : 0 < n)
    (ha : n < 5*m) (hb : 10*m < 3*n)
    (hzero : 4*m ≠ n) :
    7 ≤ n := by
  by_contra! hh
  have hm : m ≤ 1 := by omega
  have hma : m = 1 := by omega
  subst m
  omega

theorem acute_window_negative_conjugate
    (m n : ℕ) (h : m.Coprime n) (hn : 0 < n)
    (ha : n < 5*m) (hb : 10*m < 3*n)
    (hzero : 4*m ≠ n) :
    ∃ k : ℕ, k.Coprime (2*n) ∧ (gram ((k:ℝ)*(m*Real.pi/n))).det ≤ -(1:ℝ)/16 := by
  have h6 := acute_window_denominator m n hn ha hb hzero
  rcases (determinant_minimum m n h (by omega)).2 with ⟨k,hk,he⟩
  exact ⟨k,hk,by rw [gram_det, he]; exact determinant_le_neg_six n (by omega)⟩

theorem gram_det_pi_div_three : (gram (Real.pi/3)).det = 5/16 := by
  rw [gram_det, determinant, Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

theorem gram_det_pi_div_four : (gram (Real.pi/4)).det = 1/8 := by
  rw [gram_det, determinant,
    show 2*(Real.pi/4) = Real.pi/2 by ring, Real.cos_pi_div_two]
  norm_num

theorem gram_det_pi_div_five : (gram (Real.pi/5)).det = (7-3*Real.sqrt 5)/32 := by
  rw [gram_det, determinant, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem determinant_base_compare (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    determinant (Real.pi/b) ≤ determinant (Real.pi/a) := by
  have haR : (2:ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ha' : (0:ℝ) < a := by linarith
  have hb' : (0:ℝ) < b := ha'.trans_le habR
  have hθ : 2*(Real.pi/b) ≤ 2*(Real.pi/a) := by
    gcongr
  have hθ' : 2*(Real.pi/a) ≤ Real.pi := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha').mpr
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθ' hθ
  unfold determinant
  linarith

/-- In the open source window the sharp worst-conjugate upper bound is attained
    at u = 2π/7 (equivalently t = 1/14). -/
theorem acute_window_sharp_upper_bound
    (m n : ℕ) (h : m.Coprime n) (hn : 0 < n)
    (ha : n < 5*m) (hb : 10*m < 3*n)
    (hzero : 4*m ≠ n) :
    ∃ k : ℕ, k.Coprime (2*n) ∧
      (gram ((k:ℝ)*(m*Real.pi/n))).det ≤ determinant (Real.pi/7) := by
  have h7 := acute_window_denominator m n hn ha hb hzero
  rcases (determinant_minimum m n h (by omega)).2 with ⟨k,hk,he⟩
  exact ⟨k,hk,by rw [gram_det, he]; exact determinant_base_compare 7 n (by decide) h7⟩

theorem sharpness_at_two_sevenths :
    (∀ k : ℕ, k.Coprime 14 → determinant (Real.pi/7) ≤
      (gram ((k:ℝ)*(2*Real.pi/7))).det) ∧
    (gram ((11:ℝ)*(2*Real.pi/7))).det = determinant (Real.pi/7) := by
  have ht := (determinant_minimum 2 7 (by decide) (by decide)).1
  constructor
  · intro k hk
    rw [gram_det]
    exact_mod_cast ht k hk
  · rw [gram_det, determinant, determinant,
      show 2*((11:ℝ)*(2*Real.pi/7)) = 2*(Real.pi/7)+(3:ℕ)*(2*Real.pi) by norm_num; ring,
      Real.cos_add_nat_mul_two_pi]


theorem gram_positive_between
    (u : ℝ) (hlo : Real.pi/5 ≤ u) (hhi : u ≤ Real.pi/2) :
    0 < (gram u).det := by
  rw [gram_det]
  have h0 := determinant_positive_small 5 (by decide) (by decide)
  have hmod : Real.cos (2*u) ≤ Real.cos (2*(Real.pi/5)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  push_cast at h0
  unfold determinant at *
  linarith

/-- The unsolved volume premise is an explicit hypothesis. This theorem does not
    assert it. If true for the stock V it excludes every noncentral rational u
    in the open parameter window, not merely the published reduction endpoint. -/
theorem conditional_nonrational_window (V : ℝ → ℝ)
    (hvol : ∀ m n k : ℕ, 0 < n → Nat.Coprime k (2*n) →
      ∀ u : ℝ, u = m*Real.pi/n → 0 < u → u < Real.pi/2 → 0 < (gram u).det →
        (∃ q : ℚ, V u = q) → 0 < (gram (k*u)).det)
    (m n : ℕ) (h : m.Coprime n) (hn : 0 < n)
    (ha : n < 5*m) (hb : 10*m < 3*n) (hzero : 4*m ≠ n) :
    ¬ (∃ q : ℚ, V (m*Real.pi/n) = q) := by
  intro hr
  rcases acute_window_negative_conjugate m n h hn ha hb hzero with ⟨k,hk,hneg⟩
  have hp : (0:ℝ) < n := by positivity
  have hπ := Real.pi_pos
  have haR : (n:ℝ) < 5*(m:ℝ) := by exact_mod_cast ha
  have hbR : 10*(m:ℝ) < 3*(n:ℝ) := by exact_mod_cast hb
  have ha' : Real.pi/5 ≤ (m:ℝ)*Real.pi/n := by
    apply (le_div_iff₀ hp).mpr
    nlinarith
  have hb' : (m:ℝ)*Real.pi/n < Real.pi/2 := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith
  have hg := gram_positive_between _ ha' hb'.le
  have hi := hvol m n k hn hk _ rfl ((by positivity : 0 < Real.pi/5).trans_le ha') hb' hg hr
  linarith

end AcuteOrthoscheme

#print axioms AcuteOrthoscheme.gram_det
#print axioms AcuteOrthoscheme.determinant_minimum
#print axioms AcuteOrthoscheme.determinant_le_neg_six
#print axioms AcuteOrthoscheme.all_conjugates_positive_iff
#print axioms AcuteOrthoscheme.acute_window_negative_conjugate
#print axioms AcuteOrthoscheme.gram_det_pi_div_five

#print axioms AcuteOrthoscheme.acute_window_sharp_upper_bound
#print axioms AcuteOrthoscheme.sharpness_at_two_sevenths

#print axioms AcuteOrthoscheme.conditional_nonrational_window
