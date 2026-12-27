import Lean

namespace W18Adjacent

def step (x : Nat) : Nat := (3*x + if x%4=1 then 1 else 0)/2

def adj (x : Nat) : Nat := 5*x + if x%2=0 then 2 else 3

def early (x : Nat) : Prop := step (x+1)=step x+1

def iter : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => step (iter n x)

theorem div_four_affine (x q : Nat) : step (x+4*q)=step x+6*q := by
  unfold step
  rw [show (x+4*q)%4=x%4 by omega]
  split <;> omega

theorem gap_one_two (x : Nat) :
    step x+1 ≤ step (x+1) ∧ step (x+1) ≤ step x+2 := by
  unfold step
  split <;> split <;> omega

theorem step_increasing {x y : Nat} (h : x<y) : step x < step y := by
  unfold step
  split <;> split <;> omega

theorem iter_increasing (n : Nat) {x y : Nat} (h : x<y) : iter n x < iter n y := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_increasing ih

theorem iter_le (n : Nat) {x y : Nat} (h : x≤y) : iter n x ≤ iter n y := by
  rcases Nat.lt_or_eq_of_le h with h|rfl
  · exact Nat.le_of_lt (iter_increasing _ h)
  · exact Nat.le_refl _

theorem iter_first (n x : Nat) : iter (n+1) x=iter n (step x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (iter (n+1) x)=step (iter n (step x))
    rw [ih]

theorem early_iff_four (x : Nat) : early x ↔ 4 ∣ adj x := by
  unfold early adj step
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> split <;> split <;> omega

theorem early_adj_step (x : Nat) (h : early x) : 2*adj (step x)=3*adj x := by
  unfold early step at h
  unfold adj step
  split at h <;> split at h <;> split <;> split <;> split <;> omega

theorem adj_even (x : Nat) : 2 ∣ adj x := by
  unfold adj
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> omega

theorem two_pow_div_three (n m : Nat) : 2^n ∣ 3*m ↔ 2^n ∣ m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    constructor
    · rintro ⟨k,hk⟩
      have h : 3*m = 2*(2^n*k) := by
        rw [hk,Nat.pow_succ]
        ac_rfl
      have hmp : m = 2*(m/2) := by omega
      have hd : 2^n ∣ 3*(m/2) := ⟨k,by omega⟩
      obtain ⟨j,hj⟩ := (ih _).mp hd
      exact ⟨j,by rw [hmp,hj,Nat.pow_succ]; ac_rfl⟩
    · rintro ⟨k,hk⟩
      exact ⟨3*k,by rw [hk]; ac_rfl⟩

theorem survive_step (n x : Nat) :
    iter (n+1) (x+1)=iter (n+1) x+1 ↔
      early x ∧ iter n (step x+1)=iter n (step x)+1 := by
  rw [iter_first,iter_first]
  constructor
  · intro h
    have he : early x := by
      by_cases hf : early x
      · exact hf
      · exfalso
        have hn : step x+1 < step (x+1) := by
          have hl := (gap_one_two x).1
          unfold early at hf
          omega
        have hh := iter_increasing n hn
        have hk : iter n (step x) < iter n (step x+1) :=
          iter_increasing n (Nat.lt_succ_self (step x))
        omega
    rw [show step (x+1)=step x+1 from he] at h
    exact ⟨he,h⟩
  · rintro ⟨he,h⟩
    rw [show step (x+1)=step x+1 from he]
    exact h

theorem survive_pow (n x : Nat) :
    iter n (x+1)=iter n x+1 ↔ 2^(n+1) ∣ adj x := by
  induction n generalizing x with
  | zero => simp [iter,adj_even]
  | succ n ih =>
    rw [survive_step, ih]
    constructor
    · rintro ⟨he,hm⟩
      have h := early_adj_step x he
      obtain ⟨q,hq⟩ := hm
      apply (two_pow_div_three _ _).mp
      exact ⟨q,by rw [← h,hq]; simp only [Nat.pow_succ]; ac_rfl⟩
    · intro h
      have h4 : (4:Nat) ∣ 2^(n+1+1) := by
        simpa using Nat.pow_dvd_pow 2 (show 2≤n+1+1 by omega)
      have he := (early_iff_four x).mpr (Nat.dvd_trans h4 h)
      have ht := early_adj_step x he
      refine ⟨he,?_⟩
      have h3 := (two_pow_div_three _ _).mpr h
      rw [← ht,Nat.pow_succ,Nat.mul_comm (2^(n+1)) 2] at h3
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0<(2:Nat))).mp h3

theorem exact_split (n x : Nat) :
    (iter n (x+1)=iter n x+1 ∧ iter (n+1) (x+1)=iter (n+1) x+2) ↔
      (2^(n+1) ∣ adj x ∧ ¬ 2^(n+2) ∣ adj x) := by
  constructor
  · rintro ⟨h₀,h₁⟩
    refine ⟨(survive_pow _ _).mp h₀,?_⟩
    intro hd
    have h := (survive_pow (n+1) x).mpr hd
    omega
  · rintro ⟨h₀,h₁⟩
    have h := (survive_pow n x).mpr h₀
    have hn : iter (n+1) (x+1) ≠ iter (n+1) x+1 := fun he =>
      h₁ ((survive_pow (n+1) x).mp he)
    have he := gap_one_two (iter n x)
    refine ⟨h,?_⟩
    rw [iter,iter,h] at hn ⊢
    omega

theorem eventually_split (x : Nat) : ∃ n, iter n x+2≤iter n (x+1) := by
  have pow_bound (k : Nat) : k<2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  let n := adj x
  have hp : n<2^(n+1) := by rw [Nat.pow_succ]; have h := pow_bound n; omega
  have hpos : 0<adj x := by unfold adj; split <;> omega
  have hn : ¬2^(n+1) ∣ adj x := by
    intro h
    have hl := Nat.le_of_dvd hpos h
    change 2^(n+1)≤n at hl
    omega
  have hneq : iter n (x+1)≠iter n x+1 := fun he => hn ((survive_pow n x).mp he)
  have hlt : iter n x < iter n (x+1) := iter_increasing n (Nat.lt_succ_self x)
  exact ⟨n,by omega⟩

theorem step_mod_parity (x : Nat) : step x%2=step (x%4)%2 := by
  have h : step x=step (x%4)+6*(x/4) := by
    have hx : (x%4)+4*(x/4)=x := by omega
    rw [← div_four_affine, hx]
  omega

def nextGap (r d : Nat) := step (r+d)-step r

theorem diff_step (x d : Nat) : step (x+d)-step x=nextGap (x%4) d := by
  have h0 : step x=step (x%4)+6*(x/4) := by
    have hx : (x%4)+4*(x/4)=x := by omega
    rw [← div_four_affine,hx]
  have h1 : step (x+d)=step (x%4+d)+6*(x/4) := by
    have hx : (x%4+d)+4*(x/4)=x+d := by omega
    rw [← div_four_affine,hx]
  rw [h0,h1]
  unfold nextGap
  omega

theorem nextGap_mono (r a b : Nat) (h : a≤b) : nextGap r a≤nextGap r b := by
  have hh := iter_le 1 (show r+a≤r+b by omega)
  change step (r+a)≤step (r+b) at hh
  unfold nextGap
  omega

theorem nextGap_add_four (r d q : Nat) :
    nextGap r (d+4*q)=nextGap r d+6*q := by
  have hl := iter_le 1 (show r≤r+d by omega)
  change step r≤step (r+d) at hl
  unfold nextGap
  rw [← Nat.add_assoc,div_four_affine]
  omega

theorem nextGap_avg (p d : Nat) (hp : p<2) :
    nextGap p d+nextGap (p+2) d=3*d := by
  have hb (r : Nat) (hr : r<4) : nextGap p r+nextGap (p+2) r=3*r := by
    have h₁ : p=0 ∨ p=1 := by omega
    have h₂ : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl|rfl|rfl <;> decide
  have h0 := nextGap_add_four p (d%4) (d/4)
  have h1 := nextGap_add_four (p+2) (d%4) (d/4)
  rw [Nat.mod_add_div] at h0 h1
  have h2 := hb (d%4) (by omega)
  omega

theorem iter_shift (n x t : Nat) :
    iter n (x+2^(n+1)*t)=iter n x+2*3^n*t := by
  induction n generalizing t with
  | zero => simp [iter]
  | succ n ih =>
    have h2 : 2^(n+1+1)*t=2^(n+1)*(2*t) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [h2,iter,ih]
    have h4 : 2*3^n*(2*t)=4*(3^n*t) := by grind
    rw [h4,div_four_affine,iter,Nat.pow_succ]
    grind

theorem pow_three_odd (n : Nat) : (3:Nat)^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem next_bit (n x r : Nat) (hr : r<4) (hp : r%2=iter n x%2) :
    ∃ t : Nat, iter n (x+2^(n+1)*t)%4=r := by
  by_cases h : iter n x%4=r
  · exact ⟨0,by simpa using h⟩
  · refine ⟨1,?_⟩
    rw [iter_shift,Nat.mul_one]
    have hh := pow_three_odd n
    omega

theorem flip_next_bit (n x : Nat) :
    iter n (x+2^(n+1))%4=(iter n x+2)%4 := by
  have h := iter_shift n x 1
  simp only [Nat.mul_one] at h
  rw [h]
  have hh := pow_three_odd n
  omega

theorem lift_two_residues (n x : Nat) :
    (iter n x%4)%2=(iter n (x+2^(n+1))%4)%2 ∧
      iter n x%4≠iter n (x+2^(n+1))%4 := by
  rw [flip_next_bit]
  omega

inductive Reach (p₀ d₀ : Nat) : Nat → Nat → Nat → Prop where
  | init : Reach p₀ d₀ 0 p₀ d₀
  | next {n p d r : Nat} :
      Reach p₀ d₀ n p d → r<4 → r%2=p →
      Reach p₀ d₀ (n+1) (step r%2) (nextGap r d)

theorem record_trace (p d n x : Nat) (hx : x%2=p) :
    Reach p d n (iter n x%2) (iter n (x+d)-iter n x) := by
  induction n with
  | zero => simpa [iter,hx] using (Reach.init : Reach p d 0 p d)
  | succ n ih =>
    rw [iter,iter]
    let a := iter n x
    let b := iter n (x+d)
    change Reach p d (n+1) (step a%2) (step b-step a)
    have hle : a≤b := iter_le _ (by omega)
    have hb : b=a+(b-a) := by omega
    have pp := step_mod_parity a
    have hg : step b-step a=nextGap (a%4) (b-a) := by
      calc
        _ = step (a+(b-a))-step a := congrArg (fun q => step q-step a) hb
        _ = _ := diff_step ..
    rw [pp,hg]
    apply Reach.next ih
    · omega
    · omega

theorem realize_trace {p₀ d₀ n p d : Nat} (hp₀ : p₀<2) (h : Reach p₀ d₀ n p d) :
    ∃ x, x%2=p₀ ∧ iter n x%2=p ∧ iter n (x+d₀)=iter n x+d := by
  induction h with
  | init => exact ⟨p₀,Nat.mod_eq_of_lt hp₀,Nat.mod_eq_of_lt hp₀,rfl⟩
  | @next n p d r hs hr hp ih =>
    obtain ⟨x,hx,hp',hd⟩ := ih
    have hm : r%2=iter n x%2 := hp.trans hp'.symm
    obtain ⟨t,ht⟩ := next_bit n x r hr hm
    let a := x+2^(n+1)*t
    have ha : a%2=p₀ := by
      dsimp [a]
      rw [Nat.pow_succ,show 2^n*2*t=2*(2^n*t) by ac_rfl]
      omega
    have h1 : iter n a=iter n x+2*3^n*t := iter_shift ..
    have h2 : iter n (a+d₀)=iter n (x+d₀)+2*3^n*t := by
      rw [show a+d₀=(x+d₀)+2^(n+1)*t by dsimp [a]; omega,iter_shift]
    have hev : iter n (a+d₀)=iter n a+d := by omega
    refine ⟨a,ha,?_,?_⟩
    · rw [iter,step_mod_parity]
      rw [ht]
    · rw [iter,iter,hev]
      have hh := diff_step (iter n a) d
      change iter n a%4=r at ht
      rw [ht] at hh
      have hh₀ : step (iter n a) ≤ step (iter n a+d) := by
        exact iter_le 1 (by omega)
      omega

theorem reach_exact (p₀ d₀ n p d : Nat) (hp₀ : p₀<2) :
    Reach p₀ d₀ n p d ↔ ∃ x, x%2=p₀ ∧ iter n x%2=p ∧ iter n (x+d₀)=iter n x+d := by
  refine ⟨realize_trace hp₀,?_⟩
  rintro ⟨x,hx,hp,hd⟩
  simpa only [hp,hd,Nat.add_sub_cancel_left] using record_trace p₀ d₀ n x hx

theorem step_near (x : Nat) : 2*step x≤3*x+1 ∧ 3*x≤2*step x+1 := by
  unfold step
  split <;> omega

theorem gap_near (r d : Nat) :
    2*nextGap r d≤3*d+2 ∧ 3*d≤2*nextGap r d+2 := by
  have h₀ := step_near r
  have h₁ := step_near (r+d)
  have hl : step r≤step (r+d) := iter_le 1 (by omega)
  unfold nextGap
  omega

def branchCount (cap : Nat) : Nat → Nat → Nat → Nat
  | 0,_,d => if d≤cap then 1 else 0
  | n+1,p,d => branchCount cap n (step p%2) (nextGap p d) +
      branchCount cap n (step (p+2)%2) (nextGap (p+2) d)

theorem count_full (cap n p d : Nat)
    (h : 3^n*(d+2)≤2^n*(cap+2)) : branchCount cap n p d=2^n := by
  induction n generalizing p d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at h
    have hd : d≤cap := by omega
    simp [branchCount, hd]
  | succ n ih =>
    have hbound (r : Nat) : 3^n*(nextGap r d+2)≤2^n*(cap+2) := by
      have hn : 2*(nextGap r d+2)≤3*(d+2) := by
        have hh := (gap_near r d).1
        omega
      have hm := Nat.mul_le_mul_left (3^n) hn
      have hm' : 2*(3^n*(nextGap r d+2))≤3*(3^n*(d+2)) := by
        simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm
      have h' : 3*(3^n*(d+2))≤2*(2^n*(cap+2)) := by
        simpa only [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
      omega
    rw [branchCount,ih _ _ (hbound p),ih _ _ (hbound (p+2)),Nat.pow_succ]
    omega

theorem count_empty (cap n p d : Nat)
    (h : 2^n*cap+2*3^n<3^n*d+2*2^n) : branchCount cap n p d=0 := by
  induction n generalizing p d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at h
    have hd : ¬d≤cap := by omega
    simp [branchCount, hd]
  | succ n ih =>
    have hbound (r : Nat) : 2^n*cap+2*3^n<3^n*nextGap r d+2*2^n := by
      have hm := Nat.mul_le_mul_left (3^n) (gap_near r d).2
      have hm' : 3*(3^n*d)≤2*(3^n*nextGap r d)+2*3^n := by
        simpa only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hm
      have h' : 2*(2^n*cap)+6*3^n<3*(3^n*d)+4*2^n := by
        simp only [Nat.pow_succ] at h
        have hcap : 2^n*2*cap=2*(2^n*cap) := by ac_rfl
        have hd : 3^n*3*d=3*(3^n*d) := by ac_rfl
        have h3 : 2*(3^n*3)=6*3^n := by omega
        have h2 : 2*(2^n*2)=4*2^n := by omega
        simpa only [hcap,hd,h3,h2] using h
      omega
    rw [branchCount,ih _ _ (hbound p),ih _ _ (hbound (p+2))]

theorem count_join (cap n p d a b : Nat)
    (ha : branchCount cap n (step p%2) (nextGap p d)=a)
    (hb : branchCount cap n (step (p+2)%2) (nextGap (p+2) d)=b) :
    branchCount cap (n+1) p d=a+b := by
  rw [branchCount,ha,hb]

private theorem low_9_0_4 : branchCount 63 9 0 4 = 0 := by
  exact count_empty 63 9 0 4 (by decide)

private theorem low_9_1_5 : branchCount 63 9 1 5 = 0 := by
  exact count_empty 63 9 1 5 (by decide)

private theorem low_10_0_3 : branchCount 63 10 0 3 = 0 := by
  exact count_join 63 9 0 3 0 0 low_9_0_4 low_9_1_5

private theorem low_9_0_5 : branchCount 63 9 0 5 = 0 := by
  exact count_empty 63 9 0 5 (by decide)

private theorem low_10_1_3 : branchCount 63 10 1 3 = 0 := by
  exact count_join 63 9 1 3 0 0 low_9_0_4 low_9_0_5

private theorem low_11_0_2 : branchCount 63 11 0 2 = 0 := by
  exact count_join 63 10 0 2 0 0 low_10_0_3 low_10_1_3

private theorem low_3_0_21 : branchCount 63 3 0 21 = 0 := by
  exact count_empty 63 3 0 21 (by decide)

private theorem low_3_1_21 : branchCount 63 3 1 21 = 0 := by
  exact count_empty 63 3 1 21 (by decide)

private theorem low_4_0_14 : branchCount 63 4 0 14 = 0 := by
  exact count_join 63 3 0 14 0 0 low_3_0_21 low_3_1_21

private theorem low_0_0_63 : branchCount 63 0 0 63 = 1 := by
  exact count_full 63 0 0 63 (by decide)

private theorem low_0_1_63 : branchCount 63 0 1 63 = 1 := by
  exact count_full 63 0 1 63 (by decide)

private theorem low_1_0_42 : branchCount 63 1 0 42 = 2 := by
  exact count_join 63 0 0 42 1 1 low_0_0_63 low_0_1_63

private theorem low_0_0_62 : branchCount 63 0 0 62 = 1 := by
  exact count_full 63 0 0 62 (by decide)

private theorem low_0_0_64 : branchCount 63 0 0 64 = 0 := by
  exact count_empty 63 0 0 64 (by decide)

private theorem low_1_1_42 : branchCount 63 1 1 42 = 1 := by
  exact count_join 63 0 1 42 1 0 low_0_0_62 low_0_0_64

private theorem low_2_0_28 : branchCount 63 2 0 28 = 3 := by
  exact count_join 63 1 0 28 2 1 low_1_0_42 low_1_1_42

private theorem low_1_0_43 : branchCount 63 1 0 43 = 0 := by
  exact count_empty 63 1 0 43 (by decide)

private theorem low_1_0_44 : branchCount 63 1 0 44 = 0 := by
  exact count_empty 63 1 0 44 (by decide)

private theorem low_2_1_29 : branchCount 63 2 1 29 = 0 := by
  exact count_join 63 1 1 29 0 0 low_1_0_43 low_1_0_44

private theorem low_3_0_19 : branchCount 63 3 0 19 = 3 := by
  exact count_join 63 2 0 19 3 0 low_2_0_28 low_2_1_29

private theorem low_2_0_30 : branchCount 63 2 0 30 = 0 := by
  exact count_empty 63 2 0 30 (by decide)

private theorem low_2_1_30 : branchCount 63 2 1 30 = 0 := by
  exact count_empty 63 2 1 30 (by decide)

private theorem low_3_0_20 : branchCount 63 3 0 20 = 0 := by
  exact count_join 63 2 0 20 0 0 low_2_0_30 low_2_1_30

private theorem low_4_1_13 : branchCount 63 4 1 13 = 3 := by
  exact count_join 63 3 1 13 3 0 low_3_0_19 low_3_0_20

private theorem low_5_0_9 : branchCount 63 5 0 9 = 3 := by
  exact count_join 63 4 0 9 0 3 low_4_0_14 low_4_1_13

private theorem low_1_1_43 : branchCount 63 1 1 43 = 0 := by
  exact count_empty 63 1 1 43 (by decide)

private theorem low_2_0_29 : branchCount 63 2 0 29 = 0 := by
  exact count_join 63 1 0 29 0 0 low_1_0_44 low_1_1_43

private theorem low_3_1_19 : branchCount 63 3 1 19 = 3 := by
  exact count_join 63 2 1 19 3 0 low_2_0_28 low_2_0_29

private theorem low_4_0_13 : branchCount 63 4 0 13 = 3 := by
  exact count_join 63 3 0 13 0 3 low_3_0_20 low_3_1_19

private theorem low_5_1_9 : branchCount 63 5 1 9 = 3 := by
  exact count_join 63 4 1 9 3 0 low_4_0_13 low_4_0_14

private theorem low_6_0_6 : branchCount 63 6 0 6 = 6 := by
  exact count_join 63 5 0 6 3 3 low_5_0_9 low_5_1_9

private theorem low_1_0_40 : branchCount 63 1 0 40 = 2 := by
  exact count_full 63 1 0 40 (by decide)

private theorem low_1_1_41 : branchCount 63 1 1 41 = 2 := by
  exact count_full 63 1 1 41 (by decide)

private theorem low_2_0_27 : branchCount 63 2 0 27 = 4 := by
  exact count_join 63 1 0 27 2 2 low_1_0_40 low_1_1_41

private theorem low_1_0_41 : branchCount 63 1 0 41 = 2 := by
  exact count_full 63 1 0 41 (by decide)

private theorem low_2_1_27 : branchCount 63 2 1 27 = 4 := by
  exact count_join 63 1 1 27 2 2 low_1_0_40 low_1_0_41

private theorem low_3_0_18 : branchCount 63 3 0 18 = 8 := by
  exact count_join 63 2 0 18 4 4 low_2_0_27 low_2_1_27

private theorem low_2_0_26 : branchCount 63 2 0 26 = 4 := by
  exact count_full 63 2 0 26 (by decide)

private theorem low_3_1_18 : branchCount 63 3 1 18 = 7 := by
  exact count_join 63 2 1 18 4 3 low_2_0_26 low_2_0_28

private theorem low_4_0_12 : branchCount 63 4 0 12 = 15 := by
  exact count_join 63 3 0 12 8 7 low_3_0_18 low_3_1_18

private theorem low_4_1_12 : branchCount 63 4 1 12 = 16 := by
  exact count_join 63 3 1 12 8 8 low_3_0_18 low_3_0_18

private theorem low_5_0_8 : branchCount 63 5 0 8 = 31 := by
  exact count_join 63 4 0 8 15 16 low_4_0_12 low_4_1_12

private theorem low_4_0_15 : branchCount 63 4 0 15 = 0 := by
  exact count_empty 63 4 0 15 (by decide)

private theorem low_4_1_15 : branchCount 63 4 1 15 = 0 := by
  exact count_empty 63 4 1 15 (by decide)

private theorem low_5_0_10 : branchCount 63 5 0 10 = 0 := by
  exact count_join 63 4 0 10 0 0 low_4_0_15 low_4_1_15

private theorem low_6_1_6 : branchCount 63 6 1 6 = 31 := by
  exact count_join 63 5 1 6 31 0 low_5_0_8 low_5_0_10

private theorem low_7_0_4 : branchCount 63 7 0 4 = 37 := by
  exact count_join 63 6 0 4 6 31 low_6_0_6 low_6_1_6

private theorem low_5_1_11 : branchCount 63 5 1 11 = 0 := by
  exact count_empty 63 5 1 11 (by decide)

private theorem low_6_0_7 : branchCount 63 6 0 7 = 0 := by
  exact count_join 63 5 0 7 0 0 low_5_0_10 low_5_1_11

private theorem low_6_0_8 : branchCount 63 6 0 8 = 0 := by
  exact count_empty 63 6 0 8 (by decide)

private theorem low_7_1_5 : branchCount 63 7 1 5 = 0 := by
  exact count_join 63 6 1 5 0 0 low_6_0_7 low_6_0_8

private theorem low_8_0_3 : branchCount 63 8 0 3 = 37 := by
  exact count_join 63 7 0 3 37 0 low_7_0_4 low_7_1_5

private theorem low_5_0_11 : branchCount 63 5 0 11 = 0 := by
  exact count_empty 63 5 0 11 (by decide)

private theorem low_6_1_7 : branchCount 63 6 1 7 = 0 := by
  exact count_join 63 5 1 7 0 0 low_5_0_10 low_5_0_11

private theorem low_7_0_5 : branchCount 63 7 0 5 = 0 := by
  exact count_join 63 6 0 5 0 0 low_6_0_8 low_6_1_7

private theorem low_8_1_3 : branchCount 63 8 1 3 = 37 := by
  exact count_join 63 7 1 3 37 0 low_7_0_4 low_7_0_5

private theorem low_9_0_2 : branchCount 63 9 0 2 = 74 := by
  exact count_join 63 8 0 2 37 37 low_8_0_3 low_8_1_3

private theorem low_6_0_3 : branchCount 63 6 0 3 = 64 := by
  exact count_full 63 6 0 3 (by decide)

private theorem low_6_1_3 : branchCount 63 6 1 3 = 64 := by
  exact count_full 63 6 1 3 (by decide)

private theorem low_7_0_2 : branchCount 63 7 0 2 = 128 := by
  exact count_join 63 6 0 2 64 64 low_6_0_3 low_6_1_3

private theorem low_7_1_1 : branchCount 63 7 1 1 = 128 := by
  exact count_full 63 7 1 1 (by decide)

private theorem low_8_0_1 : branchCount 63 8 0 1 = 256 := by
  exact count_join 63 7 0 1 128 128 low_7_0_2 low_7_1_1

private theorem low_5_0_6 : branchCount 63 5 0 6 = 32 := by
  exact count_full 63 5 0 6 (by decide)

private theorem low_5_1_6 : branchCount 63 5 1 6 = 32 := by
  exact count_full 63 5 1 6 (by decide)

private theorem low_6_0_4 : branchCount 63 6 0 4 = 64 := by
  exact count_join 63 5 0 4 32 32 low_5_0_6 low_5_1_6

private theorem low_4_0_10 : branchCount 63 4 0 10 = 16 := by
  exact count_full 63 4 0 10 (by decide)

private theorem low_3_0_16 : branchCount 63 3 0 16 = 8 := by
  exact count_full 63 3 0 16 (by decide)

private theorem low_3_0_17 : branchCount 63 3 0 17 = 8 := by
  exact count_full 63 3 0 17 (by decide)

private theorem low_4_1_11 : branchCount 63 4 1 11 = 16 := by
  exact count_join 63 3 1 11 8 8 low_3_0_16 low_3_0_17

private theorem low_5_0_7 : branchCount 63 5 0 7 = 32 := by
  exact count_join 63 4 0 7 16 16 low_4_0_10 low_4_1_11

private theorem low_6_1_5 : branchCount 63 6 1 5 = 63 := by
  exact count_join 63 5 1 5 32 31 low_5_0_7 low_5_0_8

private theorem low_7_0_3 : branchCount 63 7 0 3 = 127 := by
  exact count_join 63 6 0 3 64 63 low_6_0_4 low_6_1_5

private theorem low_3_1_17 : branchCount 63 3 1 17 = 8 := by
  exact count_full 63 3 1 17 (by decide)

private theorem low_4_0_11 : branchCount 63 4 0 11 = 16 := by
  exact count_join 63 3 0 11 8 8 low_3_0_16 low_3_1_17

private theorem low_5_1_7 : branchCount 63 5 1 7 = 32 := by
  exact count_join 63 4 1 7 16 16 low_4_0_10 low_4_0_11

private theorem low_6_0_5 : branchCount 63 6 0 5 = 63 := by
  exact count_join 63 5 0 5 31 32 low_5_0_8 low_5_1_7

private theorem low_7_1_3 : branchCount 63 7 1 3 = 127 := by
  exact count_join 63 6 1 3 64 63 low_6_0_4 low_6_0_5

private theorem low_8_0_2 : branchCount 63 8 0 2 = 254 := by
  exact count_join 63 7 0 2 127 127 low_7_0_3 low_7_1_3

private theorem low_9_1_1 : branchCount 63 9 1 1 = 510 := by
  exact count_join 63 8 1 1 256 254 low_8_0_1 low_8_0_2

private theorem low_10_0_1 : branchCount 63 10 0 1 = 584 := by
  exact count_join 63 9 0 1 74 510 low_9_0_2 low_9_1_1

private theorem low_7_0_6 : branchCount 63 7 0 6 = 0 := by
  exact count_empty 63 7 0 6 (by decide)

private theorem low_7_1_6 : branchCount 63 7 1 6 = 0 := by
  exact count_empty 63 7 1 6 (by decide)

private theorem low_8_0_4 : branchCount 63 8 0 4 = 0 := by
  exact count_join 63 7 0 4 0 0 low_7_0_6 low_7_1_6

private theorem low_8_1_5 : branchCount 63 8 1 5 = 0 := by
  exact count_empty 63 8 1 5 (by decide)

private theorem low_9_0_3 : branchCount 63 9 0 3 = 0 := by
  exact count_join 63 8 0 3 0 0 low_8_0_4 low_8_1_5

private theorem low_8_0_5 : branchCount 63 8 0 5 = 0 := by
  exact count_empty 63 8 0 5 (by decide)

private theorem low_9_1_3 : branchCount 63 9 1 3 = 0 := by
  exact count_join 63 8 1 3 0 0 low_8_0_4 low_8_0_5

private theorem low_10_0_2 : branchCount 63 10 0 2 = 0 := by
  exact count_join 63 9 0 2 0 0 low_9_0_3 low_9_1_3

private theorem low_11_1_1 : branchCount 63 11 1 1 = 584 := by
  exact count_join 63 10 1 1 584 0 low_10_0_1 low_10_0_2

private theorem low_12_0_1 : branchCount 63 12 0 1 = 584 := by
  exact count_join 63 11 0 1 0 584 low_11_0_2 low_11_1_1

private theorem low_7_0_1 : branchCount 63 7 0 1 = 128 := by
  exact count_full 63 7 0 1 (by decide)

private theorem low_8_1_1 : branchCount 63 8 1 1 = 256 := by
  exact count_join 63 7 1 1 128 128 low_7_0_1 low_7_0_2

private theorem low_9_0_1 : branchCount 63 9 0 1 = 510 := by
  exact count_join 63 8 0 1 254 256 low_8_0_2 low_8_1_1

private theorem low_10_1_1 : branchCount 63 10 1 1 = 584 := by
  exact count_join 63 9 1 1 510 74 low_9_0_1 low_9_0_2

private theorem low_11_0_1 : branchCount 63 11 0 1 = 584 := by
  exact count_join 63 10 0 1 0 584 low_10_0_2 low_10_1_1

private theorem low_12_1_1 : branchCount 63 12 1 1 = 584 := by
  exact count_join 63 11 1 1 584 0 low_11_0_1 low_11_0_2

theorem low_cert : branchCount 63 12 0 1 + branchCount 63 12 1 1 = 1168 := by
  rw [low_12_0_1,low_12_1_1]

private theorem high_8_0_6 : branchCount 85 8 0 6 = 0 := by
  exact count_empty 85 8 0 6 (by decide)

private theorem high_8_1_6 : branchCount 85 8 1 6 = 0 := by
  exact count_empty 85 8 1 6 (by decide)

private theorem high_9_0_4 : branchCount 85 9 0 4 = 0 := by
  exact count_join 85 8 0 4 0 0 high_8_0_6 high_8_1_6

private theorem high_9_1_5 : branchCount 85 9 1 5 = 0 := by
  exact count_empty 85 9 1 5 (by decide)

private theorem high_10_0_3 : branchCount 85 10 0 3 = 0 := by
  exact count_join 85 9 0 3 0 0 high_9_0_4 high_9_1_5

private theorem high_9_0_5 : branchCount 85 9 0 5 = 0 := by
  exact count_empty 85 9 0 5 (by decide)

private theorem high_10_1_3 : branchCount 85 10 1 3 = 0 := by
  exact count_join 85 9 1 3 0 0 high_9_0_4 high_9_0_5

private theorem high_11_0_2 : branchCount 85 11 0 2 = 0 := by
  exact count_join 85 10 0 2 0 0 high_10_0_3 high_10_1_3

private theorem high_5_0_9 : branchCount 85 5 0 9 = 32 := by
  exact count_full 85 5 0 9 (by decide)

private theorem high_5_1_9 : branchCount 85 5 1 9 = 32 := by
  exact count_full 85 5 1 9 (by decide)

private theorem high_6_0_6 : branchCount 85 6 0 6 = 64 := by
  exact count_join 85 5 0 6 32 32 high_5_0_9 high_5_1_9

private theorem high_5_0_8 : branchCount 85 5 0 8 = 32 := by
  exact count_full 85 5 0 8 (by decide)

private theorem high_4_0_15 : branchCount 85 4 0 15 = 16 := by
  exact count_full 85 4 0 15 (by decide)

private theorem high_4_1_15 : branchCount 85 4 1 15 = 16 := by
  exact count_full 85 4 1 15 (by decide)

private theorem high_5_0_10 : branchCount 85 5 0 10 = 32 := by
  exact count_join 85 4 0 10 16 16 high_4_0_15 high_4_1_15

private theorem high_6_1_6 : branchCount 85 6 1 6 = 64 := by
  exact count_join 85 5 1 6 32 32 high_5_0_8 high_5_0_10

private theorem high_7_0_4 : branchCount 85 7 0 4 = 128 := by
  exact count_join 85 6 0 4 64 64 high_6_0_6 high_6_1_6

private theorem high_2_0_36 : branchCount 85 2 0 36 = 4 := by
  exact count_full 85 2 0 36 (by decide)

private theorem high_2_1_36 : branchCount 85 2 1 36 = 4 := by
  exact count_full 85 2 1 36 (by decide)

private theorem high_3_0_24 : branchCount 85 3 0 24 = 8 := by
  exact count_join 85 2 0 24 4 4 high_2_0_36 high_2_1_36

private theorem high_3_1_24 : branchCount 85 3 1 24 = 8 := by
  exact count_join 85 2 1 24 4 4 high_2_0_36 high_2_0_36

private theorem high_4_0_16 : branchCount 85 4 0 16 = 16 := by
  exact count_join 85 3 0 16 8 8 high_3_0_24 high_3_1_24

private theorem high_2_0_39 : branchCount 85 2 0 39 = 0 := by
  exact count_empty 85 2 0 39 (by decide)

private theorem high_2_1_39 : branchCount 85 2 1 39 = 0 := by
  exact count_empty 85 2 1 39 (by decide)

private theorem high_3_0_26 : branchCount 85 3 0 26 = 0 := by
  exact count_join 85 2 0 26 0 0 high_2_0_39 high_2_1_39

private theorem high_1_0_56 : branchCount 85 1 0 56 = 2 := by
  exact count_full 85 1 0 56 (by decide)

private theorem high_1_1_55 : branchCount 85 1 1 55 = 2 := by
  exact count_full 85 1 1 55 (by decide)

private theorem high_2_0_37 : branchCount 85 2 0 37 = 4 := by
  exact count_join 85 1 0 37 2 2 high_1_0_56 high_1_1_55

private theorem high_0_0_86 : branchCount 85 0 0 86 = 0 := by
  exact count_empty 85 0 0 86 (by decide)

private theorem high_0_1_85 : branchCount 85 0 1 85 = 1 := by
  exact count_full 85 0 1 85 (by decide)

private theorem high_1_0_57 : branchCount 85 1 0 57 = 1 := by
  exact count_join 85 0 0 57 0 1 high_0_0_86 high_0_1_85

private theorem high_0_0_85 : branchCount 85 0 0 85 = 1 := by
  exact count_full 85 0 0 85 (by decide)

private theorem high_1_1_57 : branchCount 85 1 1 57 = 1 := by
  exact count_join 85 0 1 57 1 0 high_0_0_85 high_0_0_86

private theorem high_2_0_38 : branchCount 85 2 0 38 = 2 := by
  exact count_join 85 1 0 38 1 1 high_1_0_57 high_1_1_57

private theorem high_3_1_25 : branchCount 85 3 1 25 = 6 := by
  exact count_join 85 2 1 25 4 2 high_2_0_37 high_2_0_38

private theorem high_4_0_17 : branchCount 85 4 0 17 = 6 := by
  exact count_join 85 3 0 17 0 6 high_3_0_26 high_3_1_25

private theorem high_5_1_11 : branchCount 85 5 1 11 = 22 := by
  exact count_join 85 4 1 11 16 6 high_4_0_16 high_4_0_17

private theorem high_6_0_7 : branchCount 85 6 0 7 = 54 := by
  exact count_join 85 5 0 7 32 22 high_5_0_10 high_5_1_11

private theorem high_3_0_27 : branchCount 85 3 0 27 = 0 := by
  exact count_empty 85 3 0 27 (by decide)

private theorem high_3_1_27 : branchCount 85 3 1 27 = 0 := by
  exact count_empty 85 3 1 27 (by decide)

private theorem high_4_0_18 : branchCount 85 4 0 18 = 0 := by
  exact count_join 85 3 0 18 0 0 high_3_0_27 high_3_1_27

private theorem high_3_0_28 : branchCount 85 3 0 28 = 0 := by
  exact count_empty 85 3 0 28 (by decide)

private theorem high_4_1_18 : branchCount 85 4 1 18 = 0 := by
  exact count_join 85 3 1 18 0 0 high_3_0_26 high_3_0_28

private theorem high_5_0_12 : branchCount 85 5 0 12 = 0 := by
  exact count_join 85 4 0 12 0 0 high_4_0_18 high_4_1_18

private theorem high_5_1_12 : branchCount 85 5 1 12 = 0 := by
  exact count_join 85 4 1 12 0 0 high_4_0_18 high_4_0_18

private theorem high_6_0_8 : branchCount 85 6 0 8 = 0 := by
  exact count_join 85 5 0 8 0 0 high_5_0_12 high_5_1_12

private theorem high_7_1_5 : branchCount 85 7 1 5 = 54 := by
  exact count_join 85 6 1 5 54 0 high_6_0_7 high_6_0_8

private theorem high_8_0_3 : branchCount 85 8 0 3 = 182 := by
  exact count_join 85 7 0 3 128 54 high_7_0_4 high_7_1_5

private theorem high_1_0_55 : branchCount 85 1 0 55 = 2 := by
  exact count_full 85 1 0 55 (by decide)

private theorem high_2_1_37 : branchCount 85 2 1 37 = 4 := by
  exact count_join 85 1 1 37 2 2 high_1_0_55 high_1_0_56

private theorem high_3_0_25 : branchCount 85 3 0 25 = 6 := by
  exact count_join 85 2 0 25 2 4 high_2_0_38 high_2_1_37

private theorem high_4_1_17 : branchCount 85 4 1 17 = 6 := by
  exact count_join 85 3 1 17 6 0 high_3_0_25 high_3_0_26

private theorem high_5_0_11 : branchCount 85 5 0 11 = 22 := by
  exact count_join 85 4 0 11 16 6 high_4_0_16 high_4_1_17

private theorem high_6_1_7 : branchCount 85 6 1 7 = 54 := by
  exact count_join 85 5 1 7 32 22 high_5_0_10 high_5_0_11

private theorem high_7_0_5 : branchCount 85 7 0 5 = 54 := by
  exact count_join 85 6 0 5 0 54 high_6_0_8 high_6_1_7

private theorem high_8_1_3 : branchCount 85 8 1 3 = 182 := by
  exact count_join 85 7 1 3 128 54 high_7_0_4 high_7_0_5

private theorem high_9_0_2 : branchCount 85 9 0 2 = 364 := by
  exact count_join 85 8 0 2 182 182 high_8_0_3 high_8_1_3

private theorem high_8_0_1 : branchCount 85 8 0 1 = 256 := by
  exact count_full 85 8 0 1 (by decide)

private theorem high_7_0_3 : branchCount 85 7 0 3 = 128 := by
  exact count_full 85 7 0 3 (by decide)

private theorem high_7_1_3 : branchCount 85 7 1 3 = 128 := by
  exact count_full 85 7 1 3 (by decide)

private theorem high_8_0_2 : branchCount 85 8 0 2 = 256 := by
  exact count_join 85 7 0 2 128 128 high_7_0_3 high_7_1_3

private theorem high_9_1_1 : branchCount 85 9 1 1 = 512 := by
  exact count_join 85 8 1 1 256 256 high_8_0_1 high_8_0_2

private theorem high_10_0_1 : branchCount 85 10 0 1 = 876 := by
  exact count_join 85 9 0 1 364 512 high_9_0_2 high_9_1_1

private theorem high_5_0_14 : branchCount 85 5 0 14 = 0 := by
  exact count_empty 85 5 0 14 (by decide)

private theorem high_5_1_13 : branchCount 85 5 1 13 = 0 := by
  exact count_empty 85 5 1 13 (by decide)

private theorem high_6_0_9 : branchCount 85 6 0 9 = 0 := by
  exact count_join 85 5 0 9 0 0 high_5_0_14 high_5_1_13

private theorem high_5_0_13 : branchCount 85 5 0 13 = 0 := by
  exact count_empty 85 5 0 13 (by decide)

private theorem high_6_1_9 : branchCount 85 6 1 9 = 0 := by
  exact count_join 85 5 1 9 0 0 high_5_0_13 high_5_0_14

private theorem high_7_0_6 : branchCount 85 7 0 6 = 0 := by
  exact count_join 85 6 0 6 0 0 high_6_0_9 high_6_1_9

private theorem high_6_0_10 : branchCount 85 6 0 10 = 0 := by
  exact count_empty 85 6 0 10 (by decide)

private theorem high_7_1_6 : branchCount 85 7 1 6 = 0 := by
  exact count_join 85 6 1 6 0 0 high_6_0_8 high_6_0_10

private theorem high_8_0_4 : branchCount 85 8 0 4 = 0 := by
  exact count_join 85 7 0 4 0 0 high_7_0_6 high_7_1_6

private theorem high_7_0_7 : branchCount 85 7 0 7 = 0 := by
  exact count_empty 85 7 0 7 (by decide)

private theorem high_7_0_8 : branchCount 85 7 0 8 = 0 := by
  exact count_empty 85 7 0 8 (by decide)

private theorem high_8_1_5 : branchCount 85 8 1 5 = 0 := by
  exact count_join 85 7 1 5 0 0 high_7_0_7 high_7_0_8

private theorem high_9_0_3 : branchCount 85 9 0 3 = 0 := by
  exact count_join 85 8 0 3 0 0 high_8_0_4 high_8_1_5

private theorem high_7_1_7 : branchCount 85 7 1 7 = 0 := by
  exact count_empty 85 7 1 7 (by decide)

private theorem high_8_0_5 : branchCount 85 8 0 5 = 0 := by
  exact count_join 85 7 0 5 0 0 high_7_0_8 high_7_1_7

private theorem high_9_1_3 : branchCount 85 9 1 3 = 0 := by
  exact count_join 85 8 1 3 0 0 high_8_0_4 high_8_0_5

private theorem high_10_0_2 : branchCount 85 10 0 2 = 0 := by
  exact count_join 85 9 0 2 0 0 high_9_0_3 high_9_1_3

private theorem high_11_1_1 : branchCount 85 11 1 1 = 876 := by
  exact count_join 85 10 1 1 876 0 high_10_0_1 high_10_0_2

private theorem high_12_0_1 : branchCount 85 12 0 1 = 876 := by
  exact count_join 85 11 0 1 0 876 high_11_0_2 high_11_1_1

private theorem high_8_1_1 : branchCount 85 8 1 1 = 256 := by
  exact count_full 85 8 1 1 (by decide)

private theorem high_9_0_1 : branchCount 85 9 0 1 = 512 := by
  exact count_join 85 8 0 1 256 256 high_8_0_2 high_8_1_1

private theorem high_10_1_1 : branchCount 85 10 1 1 = 876 := by
  exact count_join 85 9 1 1 512 364 high_9_0_1 high_9_0_2

private theorem high_11_0_1 : branchCount 85 11 0 1 = 876 := by
  exact count_join 85 10 0 1 0 876 high_10_0_2 high_10_1_1

private theorem high_12_1_1 : branchCount 85 12 1 1 = 876 := by
  exact count_join 85 11 1 1 876 0 high_11_0_1 high_11_0_2

theorem high_cert : branchCount 85 12 0 1 + branchCount 85 12 1 1 = 1752 := by
  rw [high_12_0_1,high_12_1_1]

theorem count_ratio_cert : (1752:Nat)*2 = 1168*3 := by decide

theorem tail_power_constants : (3:Nat)^5 < 2^8 ∧ 13^5*2^3 > 10^5*3^3 := by decide

#print axioms low_cert
#print axioms high_cert
#print axioms count_ratio_cert
#print axioms tail_power_constants

#print axioms gap_near
#print axioms count_full
#print axioms count_empty

#print axioms div_four_affine
#print axioms gap_one_two
#print axioms step_increasing
#print axioms iter_increasing
#print axioms iter_first
#print axioms early_iff_four
#print axioms early_adj_step
#print axioms adj_even
#print axioms two_pow_div_three
#print axioms survive_step
#print axioms survive_pow
#print axioms exact_split
#print axioms eventually_split
#print axioms step_mod_parity
#print axioms diff_step
#print axioms nextGap_mono
#print axioms nextGap_avg
#print axioms iter_shift
#print axioms next_bit
#print axioms flip_next_bit
#print axioms lift_two_residues
#print axioms record_trace
#print axioms realize_trace
#print axioms reach_exact

end W18Adjacent
