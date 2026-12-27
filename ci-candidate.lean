import OMAStatements.S_mse_158293

-- Reduction mse-158293.R3: split the density theorem into a quadratic shadow
-- law and signed one-step decorrelation for the very same fixed seed.
-- Credit: @science-prince
--
-- The terminal shadow at j with horizon K is (2/3)^(K-j)*(u_K+1)-(u_j+1).
-- For e_j = 2*(u_(j+1)+1)-3*(u_j+1), 3*d_j = 2*d_(j+1)+e_j.
-- Squaring and summing gives 5*sum(d_j^2)+4*d_0^2 =
-- sum(e_j^2)+4*sum(e_j*d_(j+1)), since d_K=0.  The three values of e_j
-- are -1, 0, +1, and e_j^2 is the indicator of an even u_j.
-- The first hypothesis asks for a single non-signed real moment. The second
-- asks for cancellation of signed rounding errors against future shadow.
-- Neither needs the stronger joint dyadic equidistribution of R1.H2, nor is
-- this an existence/value split for the one residue-density of R2.

namespace OMA.R_mse_158293_R3

open Filter Topology Finset OMA.S_mse_158293

private lemma err_sq (k : ℕ) :
    (2*((u (k+1) : ℝ)+1)-3*((u k : ℝ)+1))^2 = if Odd (u k) then 0 else 1 := by
  have hs : u (k+1) = f (u k) := Function.iterate_succ_apply' _ _ _
  have hcases : u k % 4 = 0 ∨ u k % 4 = 1 ∨ u k % 4 = 2 ∨ u k % 4 = 3 := by omega
  have hd (r : ℕ) (hr : u k % 4 = r) :
      (u k : ℝ) = ((u k / 4 : ℕ) : ℝ)*4+(r : ℝ) := by
    have h : u k = u k / 4 * 4 + r := by
      simpa only [hr] using (Nat.div_add_mod' (u k) 4).symm
    exact_mod_cast h
  rw [hs]
  rcases hcases with h | h | h | h
  · have hpar : ¬Odd (u k) := by
      intro ho
      have hmod := Nat.odd_iff.mp ho
      omega
    rw [show f (u k) = 6 * (u k / 4) + 1 by simp [f,h], if_neg hpar]
    push_cast
    rw [hd 0 h]
    ring
  · have hpar : Odd (u k) := Nat.odd_iff.mpr (by omega)
    rw [show f (u k) = 6 * (u k / 4) + 2 by simp [f,h], if_pos hpar]
    push_cast
    rw [hd 1 h]
    ring
  · have hpar : ¬Odd (u k) := by
      intro ho
      have hmod := Nat.odd_iff.mp ho
      omega
    rw [show f (u k) = 6 * (u k / 4) + 3 by simp [f,h], if_neg hpar]
    push_cast
    rw [hd 2 h]
    ring
  · have hpar : Odd (u k) := Nat.odd_iff.mpr (by omega)
    rw [show f (u k) = 6 * (u k / 4) + 5 by simp [f,h], if_pos hpar]
    push_cast
    rw [hd 3 h]
    ring

private lemma err_mass (e : ℕ → ℝ)
    (he : ∀ k, (e k)^2 = if Odd (u k) then 0 else 1) (K : ℕ) :
    (∑ k ∈ range K, (e k)^2) = (K : ℝ) - (((range K).filter (fun k => Odd (u k))).card : ℝ) := by
  rw [← Finset.sum_boole (R := ℝ) (fun k => Odd (u k)) (range K)]
  calc
    (∑ k ∈ range K, (e k)^2) =
        ∑ k ∈ range K, ((1 : ℝ) - if Odd (u k) then 1 else 0) := by
      apply sum_congr rfl
      intro k _
      rw [he k]
      by_cases h : Odd (u k) <;> simp [h]
    _ = _ := by rw [sum_sub_distrib]; simp

private lemma terminal_energy (d e : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ j < K, 3*d j=2*d (j+1)+e j) (hK : d K=0) :
    5 * ((∑ j ∈ range K, (d j)^2)+(4/5)*(d 0)^2) -
      4 * (∑ j ∈ range K, e j*d (j+1)) = ∑ j ∈ range K, (e j)^2 := by
  have ht (n : ℕ) (hn : n ≤ K) :
      5*(∑ j ∈ range n, (d j)^2)+4*(d 0)^2 =
        (∑ j ∈ range n, (e j)^2)+4*(∑ j ∈ range n, e j*d (j+1))+4*(d n)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih (Nat.le_trans (Nat.le_succ n) hn)
      have hlin := hstep n (Nat.lt_of_succ_le hn)
      have hsq : (3*d n)^2 = (2*d (n+1)+e n)^2 := congrArg (fun x : ℝ => x^2) hlin
      simp only [sum_range_succ]
      nlinarith only [hprev, hsq]
  have h := ht K le_rfl
  rw [hK] at h
  nlinarith only [h]

private lemma normalized_identity (n A B card : ℝ) (hn : n ≠ 0)
    (h : 5*A-4*B=n-card) : card/n = 1-5*(A/n)+4*(B/n) := by
  apply (div_eq_iff hn).2
  rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
    div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
  linarith only [h]

/-- The fixed orbit's terminal shadow has its canonical mean square.
The initial correction is a bounded endpoint term, included for exact glue. -/
def H1 : Prop :=
  let d (K j : ℕ) : ℝ := (2/3)^(K-j)*((u K : ℝ)+1)-((u j : ℝ)+1)
  Tendsto (fun K : ℕ => ((∑ j ∈ range K, (d K j)^2)+(4/5)*(d K 0)^2)/K)
    atTop (𝓝 (1/15))

/-- The signed one-step rounding error decorrelates from the future shadow.
No assertion of convergence or value of any residue frequency is assumed. -/
def H2 : Prop :=
  let d (K j : ℕ) : ℝ := (2/3)^(K-j)*((u K : ℝ)+1)-((u j : ℝ)+1)
  let e (j : ℕ) : ℝ := 2*((u (j+1) : ℝ)+1)-3*((u j : ℝ)+1)
  Tendsto (fun K : ℕ => (∑ j ∈ range K, e j * d K (j+1))/K)
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mse_158293.main := by
  intro hm hc
  let d (K j : ℕ) : ℝ := (2/3)^(K-j)*((u K : ℝ)+1)-((u j : ℝ)+1)
  let e (j : ℕ) : ℝ := 2*((u (j+1) : ℝ)+1)-3*((u j : ℝ)+1)
  let M (K : ℕ) : ℝ := ((∑ j ∈ range K, (d K j)^2)+(4/5)*(d K 0)^2)/K
  let C (K : ℕ) : ℝ := (∑ j ∈ range K, e j*d K (j+1))/K
  have hM : Tendsto M atTop (𝓝 (1/15)) := hm
  have hC : Tendsto C atTop (𝓝 0) := hc
  have lim : Tendsto (fun K : ℕ => 1-5*M K+4*C K) atTop (𝓝 (2/3)) := by
    have h5 : Tendsto (fun K : ℕ => (5 : ℝ)*M K) atTop (𝓝 (5*(1/15))) :=
      tendsto_const_nhds.mul hM
    have h4 : Tendsto (fun K : ℕ => (4 : ℝ)*C K) atTop (𝓝 (4*0)) :=
      tendsto_const_nhds.mul hC
    convert (tendsto_const_nhds.sub h5).add h4 using 1
    norm_num
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  have hdstep (j : ℕ) (hj : j < K) : 3*d K j = 2*d K (j+1)+e j := by
    dsimp [d,e]
    rw [show K-j=(K-(j+1))+1 by omega,pow_succ]
    ring
  have hterm : d K K=0 := by simp [d]
  have hsum := terminal_energy (d K) e K hdstep hterm
  rw [err_mass e err_sq K] at hsum
  have hKn : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  exact (normalized_identity _ _ _ _ hKn hsum).symm

end OMA.R_mse_158293_R3
