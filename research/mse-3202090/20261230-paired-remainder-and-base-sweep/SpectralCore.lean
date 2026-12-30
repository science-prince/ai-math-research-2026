namespace CubicSpectralCore

def literalF (x y : Int) : Int := y*y*y-y+x

def eval (b a c y : Int) : Int := b+a*y+c*y*y

def step (x : Int) (v : Int × Int × Int) : Int × Int × Int :=
  let (b,a,c) := v
  (-b-x*c,b-a+c,a-c)

theorem step_eval (x y b a c : Int) :
    (y-1)*eval b a c y =
      eval (-b-x*c) (b-a+c) (a-c) y + c*literalF x y := by
  unfold eval literalF
  grind

theorem pair_forces_linear (x y b a c : Int)
    (hf : literalF x y ≠ 0)
    (hm : eval b a c y=0)
    (hn : eval (-b-x*c) (b-a+c) (a-c) y=0) :
    c=0 ∧ b=-(a*y) := by
  have Z := step_eval x y b a c
  rw [hm,hn,Int.mul_zero,Int.zero_add] at Z
  have hc : c=0 := (Int.mul_eq_zero.mp Z.symm).resolve_right hf
  exact ⟨hc, by simp [eval,hc] at hm; omega⟩

def P (q : Nat) : Nat → Nat × Nat × Nat
  | 0 => (1,0,0)
  | n+1 => let (b,a,c) := P q n
           (b+q*c,b+a+c,a+c)

theorem induct_bounds (q b a c : Nat) (hq : 2≤q)
    (hb : b≤q*c) (hca : c≤a) (hc : 0<c) :
    b+q*c≤q*(a+c) ∧ b+a+c≤q*(a+c) ∧ a+c≤b+a+c ∧ 0<a+c := by
  have c2 : 2*c≤a+c := by omega
  have B : b+q*c≤q*(a+c) := by
    calc
      b+q*c ≤ q*c+q*c := Nat.add_le_add_right hb (q*c)
      _ = q*(2*c) := by grind
      _ ≤ q*(a+c) := Nat.mul_le_mul_left q c2
  have u : q≤(q-1)*2 := by omega
  have t1 := Nat.mul_le_mul_right c u
  rw [Nat.mul_assoc] at t1
  have t2 := Nat.mul_le_mul_left (q-1) c2
  have A : b+a+c≤q*(a+c) := by
    calc
      b+a+c = b+(a+c) := by omega
      _ ≤ (q-1)*(a+c)+(a+c) := Nat.add_le_add_right (Nat.le_trans hb (Nat.le_trans t1 t2)) (a+c)
      _ = q*(a+c) := by
        have h : q-1+1=q := by omega
        conv => lhs; arg 2; rw [← Nat.one_mul (a+c)]
        rw [← Nat.add_mul,h]
  exact ⟨B,A,by omega,by omega⟩

theorem positive_bounds (q : Nat) (hq : 2≤q) (k : Nat) :
    let (b,a,c) := P q (k+2)
    b≤q*c ∧ a≤q*c ∧ c≤a ∧ 0<c := by
  induction k with
  | zero => simp [P]; omega
  | succ k ih =>
    have sn : k+1+2=(k+2)+1 := by omega
    rw [sn,P]
    generalize hz : P q (k+2)=T at ih ⊢
    rcases T with ⟨b,a,c⟩
    exact induct_bounds q b a c hq ih.1 ih.2.2.1 ih.2.2.2

theorem positive_eval (q p : Nat) (hq : 2≤q) (hqp : q<p) (k : Nat) :
    let (b,a,c) := P q (k+2)
    a*p < b+c*p^2 := by
  have hb := positive_bounds q hq k
  generalize hz : P q (k+2)=T at hb ⊢
  rcases T with ⟨b,a,c⟩
  have hbc : a≤q*c := hb.2.1
  have hcp : 0<c := hb.2.2.2
  calc
    a*p ≤ (q*c)*p := Nat.mul_le_mul_right p hbc
    _ = q*(c*p) := Nat.mul_assoc _ _ _
    _ < p*(c*p) := Nat.mul_lt_mul_of_pos_right hqp (Nat.mul_pos hcp (by omega : 0<p))
    _ = c*p^2 := by grind
    _ ≤ b+c*p^2 := by omega

def pack (odd : Bool) (b a c : Nat) : Int × Int × Int :=
  if odd then (-(b:Int), a, -(c:Int)) else (b, -(a:Int), c)

theorem signed_step_even (q b a c : Nat) :
    step q (pack false b a c) = pack true (b+q*c) (b+a+c) (a+c) := by
  simp [step,pack] <;> grind

theorem signed_step_odd (q b a c : Nat) :
    step q (pack true b a c) = pack false (b+q*c) (b+a+c) (a+c) := by
  simp [step,pack] <;> grind

def R (x : Int) : Nat → Int × Int × Int
  | 0 => (1,0,0)
  | n+1 => step x (R x n)

def evalR (x y : Int) (n : Nat) : Int :=
  let (b,a,c) := R x n
  eval b a c y

theorem step_evalR (x y : Int) (n : Nat) :
    (y-1)*evalR x y n = evalR x y (n+1) + (R x n).2.2*literalF x y := by
  simp only [evalR,R]
  generalize hz : R x n = T
  rcases T with ⟨b,a,c⟩
  exact step_eval x y b a c

theorem remainder_cong (x y : Int) (n : Nat) :
    literalF x y ∣ (y-1)^n-evalR x y n := by
  induction n with
  | zero => simp [evalR, R, eval]
  | succ n ih =>
    have hg := step_evalR x y n
    have H : literalF x y ∣ (y-1)*evalR x y n-evalR x y (n+1) := by
      refine ⟨(R x n).2.2, ?_⟩
      rw [hg,Int.mul_comm (literalF x y)]
      omega
    have H₂ : literalF x y ∣ (y-1)*((y-1)^n-evalR x y n) :=
      Int.dvd_mul_of_dvd_right ih
    have EQ : (y-1)^n.succ-evalR x y (n+1)
        = (y-1)*((y-1)^n-evalR x y n)+((y-1)*evalR x y n-evalR x y (n+1)) := by
      rw [Int.pow_succ]
      grind
    rw [EQ]
    exact Int.dvd_add H₂ H

theorem remainder_multiple (x y q : Int) (m n : Nat)
    (hF : q^m ∣ literalF x y) (hy : q∣y-1) (hmn : m≤n) :
    q^m ∣ evalR x y n := by
  have h := Int.dvd_trans hF (remainder_cong x y n)
  have hm : q^m ∣ (y-1)^m := by
    obtain ⟨k,hk⟩ := hy
    exact ⟨k^m,by rw [hk,Int.mul_pow]⟩
  have hn : q^m ∣ (y-1)^n := by
    have t := Int.dvd_mul_of_dvd_left (c:=(y-1)^(n-m)) hm
    rw [← Int.pow_add,Nat.add_sub_of_le hmn] at t
    exact t
  have c := Int.dvd_sub hn h
  have t : (y-1)^n-((y-1)^n-evalR x y n)=evalR x y n := by omega
  rwa [t] at c

theorem consecutive_eval_linear (x y : Int) (m : Nat)
    (hf : literalF x y ≠ 0)
    (h1 : evalR x y m = 0) (h2 : evalR x y (m+1)=0) :
    (R x m).2.2=0 ∧ (R x m).1 = -((R x m).2.1*y) := by
  simp only [evalR,R] at h1 h2
  generalize hz : R x m=T at h1 h2 ⊢
  rcases T with ⟨b,a,c⟩
  exact pair_forces_linear x y b a c hf h1 h2

theorem signed_repr (q : Nat) (n : Nat) :
    R q n = (let (b,a,c) := P q n; pack (n%2==1) b a c) := by
  induction n with
  | zero => simp [R,P,pack]
  | succ n ih =>
    rw [R,ih,P]
    generalize hz : P q n=T
    rcases T with ⟨b,a,c⟩
    have Ho : n%2=0 ∨ n%2=1 := by omega
    rcases Ho with He | Ho
    · have H : (n+1)%2=1 := by omega
      simpa [He,H] using signed_step_even q b a c
    · have H : (n+1)%2=0 := by omega
      simpa [Ho,H] using signed_step_odd q b a c

theorem actual_positive_even (q p m : Nat) (hq : 2≤q) (hqp : q<p)
    (hm : 2≤m) (he : m%2=0) : 0<evalR q p m := by
  have h := positive_eval q p hq hqp (m-2)
  rw [Nat.sub_add_cancel hm] at h
  unfold evalR
  rw [signed_repr]
  generalize hz : P q m=T at h ⊢
  rcases T with ⟨b,a,c⟩
  have th : ((a*p:Nat):Int)<((b+c*p^2:Nat):Int) := Int.ofNat_lt.mpr h
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at th
  simp [he,pack,eval]
  grind

#print axioms signed_repr
#print axioms actual_positive_even
#print axioms step_evalR
#print axioms remainder_cong
#print axioms remainder_multiple
#print axioms consecutive_eval_linear

#print axioms step_eval
#print axioms pair_forces_linear
#print axioms induct_bounds
#print axioms positive_bounds
#print axioms positive_eval
#print axioms signed_step_even
#print axioms signed_step_odd

end CubicSpectralCore
