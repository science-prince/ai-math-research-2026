import Std

namespace FibOddQuotientShift

def S (d x y : Int) : Prop := x % d = y % d

theorem sr (d x : Int) : S d x x := rfl
theorem st {d x y z : Int} (h : S d x y) (g : S d y z) : S d x z := Eq.trans h g
theorem ss {d x y : Int} (h : S d x y) : S d y x := Eq.symm h

theorem sa {d x y u v : Int} (h : S d x y) (g : S d u v) : S d (x+u) (y+v) := by
  unfold S at *
  rw [Int.add_emod, Int.add_emod y, h,g]

theorem sb {d x y u v : Int} (h : S d x y) (g : S d u v) : S d (x-u) (y-v) := by
  unfold S at *
  rw [Int.sub_emod, Int.sub_emod y,h,g]

theorem sm {d x y u v : Int} (h : S d x y) (g : S d u v) : S d (x*u) (y*v) := by
  unfold S at *
  rw [Int.mul_emod, Int.mul_emod y,h,g]

theorem sp {d x y : Int} (h : S d x y) (m : Nat) : S d (x^m) (y^m) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact sm ih h

def Q (a b : Int) : Nat → Int
  | 0 => 1
  | m+1 => b*b*Q a b m + a^(2*m+1)*(a-b)

theorem q_mul (a b : Int) (m : Nat) :
    (a+b) * Q a b m = a^(2*m+1)+b^(2*m+1) := by
  induction m with
  | zero => simp [Q, Int.pow_succ]
  | succ m ih =>
    have ep (x : Int) : x^(2*(m+1)+1) = x^(2*m+1)*x*x := by
      rw [show 2*(m+1)+1=(2*m+1+1)+1 by omega, Int.pow_succ, Int.pow_succ]
    simp only [Q, ep]
    calc
      _ = b*b*((a+b)*Q a b m) + a^(2*m+1)*(a*a-b*b) := by grind
      _ = _ := by rw [ih]; grind

theorem q_div {a b : Int} (h : a+b ≠ 0) (m : Nat) :
    Q a b m = (a^(2*m+1)+b^(2*m+1))/(a+b) := by
  rw [← q_mul, Int.mul_ediv_cancel_left _ h]

theorem q_congr {d a b c e : Int} (h : S d a c) (g : S d b e) (m : Nat) :
    S d (Q a b m) (Q c e m) := by
  induction m with
  | zero => exact sr _ _
  | succ m ih =>
    simp only [Q]
    exact sa (sm (sm g g) ih) (sm (sp h _) (sb h g))

theorem q_hom (a b t : Int) (m : Nat) :
    Q (a*t) (b*t) m = t^(2*m)*Q a b m := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, Q, ih, Int.mul_pow]
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [Int.pow_succ t]
    change b*t*(b*t)*(t^(2*m)*Q a b m)+(a^(2*m+1)*(t^(2*m)*t))*(a*t-b*t)
      = (t^(2*m)*t*t)*(b*b*Q a b m+a^(2*m+1)*(a-b))
    grind

def Cass (a b : Int) : Int := b*b-a*b-a*a

theorem cass (f : Nat → Int) (f0 : f 0 = 0) (f1 : f 1 = 1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) (i : Nat) : Cass (f i) (f (i+1)) = (-1 : Int)^i := by
  induction i with
  | zero => simp [Cass,f0,f1]
  | succ i ih =>
    change Cass (f (i+1)) (f (i+2)) = (-1 : Int)^(i+1)
    rw [fr, Int.pow_succ, ← ih]
    unfold Cass
    grind

theorem t_sq {a t d : Int} {i : Nat} (in0 : S d a 0)
    (c : Cass a t = (-1 : Int)^i) :
    S d (t*t) ((-1 : Int)^i) := by
  have h : S d (Cass a t) (Cass 0 t) :=
    sb (sb (sr d _) (sm in0 (sr d _))) (sm in0 in0)
  rw [c] at h
  simpa [Cass] using ss h

def fw : Nat → Int × Int
  | 0 => (0,1)
  | k+1 => let (a,b) := fw k; (b,a+b)

def bw : Nat → Int × Int
  | 0 => (0,1)
  | k+1 => let (a,b) := bw k; (b-a,a)

theorem forward (f : Nat → Int) (fr : ∀ n, f (n+2)=f n+f (n+1)) {d : Int} {i : Nat}
    (h : S d (f i) 0) (k : Nat) :
    S d (f (i+k)) ((fw k).1*f (i+1)) ∧ S d (f (i+k+1)) ((fw k).2*f (i+1)) := by
  induction k with
  | zero => simpa [fw] using And.intro h (sr d (f (i+1)))
  | succ k ih =>
    rcases ih with ⟨ha,hb⟩
    refine ⟨hb,?_⟩
    change S d (f ((i+k)+2)) (((fw k).1+(fw k).2)*f (i+1))
    rw [fr, Int.add_mul]
    exact sa ha hb

theorem backward (f : Nat → Int) (fr : ∀ n, f (n+2)=f n+f (n+1)) {d : Int} {i : Nat}
    (h : S d (f i) 0) (k : Nat) (hk : k ≤ i) :
    S d (f (i-k)) ((bw k).1*f (i+1)) ∧ S d (f (i-k+1)) ((bw k).2*f (i+1)) := by
  induction k with
  | zero => simpa [bw] using And.intro h (sr d (f (i+1)))
  | succ k ih =>
    have := ih (by omega : k≤i)
    rcases this with ⟨ha,hb⟩
    have j1 : i-k = i-(k+1)+1 := by omega
    have j2 : i-k+1 = i-(k+1)+2 := by omega
    rw [j1] at ha
    rw [j2] at hb
    refine ⟨?_,ha⟩
    change S d (f (i-(k+1))) (((bw k).2-(bw k).1)*f (i+1))
    rw [Int.sub_mul]
    have e : f (i-(k+1)) = f (i-(k+1)+2)-f (i-(k+1)+1) := by rw [fr]; omega
    rw [e]
    exact sb hb ha

theorem q_scale_mod {d a b t : Int} {i : Nat} (m : Nat)
    (h : S d (t*t) ((-1 : Int)^i)) :
    S d (Q (a*t) (b*t) m) (((-1 : Int)^(i*m))*Q a b m) := by
  rw [q_hom, Int.pow_mul, Int.pow_mul, show t^2 = t*t by simp [Int.pow_succ]]
  exact sm (sp h _) (sr d _)

theorem forward_quotient
    (f : Nat → Int) (f0 : f 0=0) (f1 : f 1=1) (fr : ∀ n, f (n+2)=f n+f (n+1))
    {d : Int} {i : Nat} (h : S d (f i) 0) (k m : Nat) :
    S d (Q (f (i+k)) (f (i+k+1)) m) (((-1 : Int)^(i*m))*Q (fw k).1 (fw k).2 m) := by
  obtain ⟨ha,hb⟩ := forward f fr h k
  exact st (q_congr ha hb m) (q_scale_mod m (t_sq h (cass f f0 f1 fr i)))

theorem backward_quotient
    (f : Nat → Int) (f0 : f 0=0) (f1 : f 1=1) (fr : ∀ n, f (n+2)=f n+f (n+1))
    {d : Int} {i : Nat} (h : S d (f i) 0) (k m : Nat) (hk : k≤i) :
    S d (Q (f (i-k)) (f (i-k+1)) m) (((-1 : Int)^(i*m))*Q (bw k).1 (bw k).2 m) := by
  obtain ⟨ha,hb⟩ := backward f fr h k hk
  exact st (q_congr ha hb m) (q_scale_mod m (t_sq h (cass f f0 f1 fr i)))
 
#print axioms q_div
#print axioms forward_quotient
#print axioms backward_quotient

theorem q_nat (a b : Nat) (m : Nat) (hp : 0 < a+b) :
    Q (a : Int) (b : Int) m =
      (((a^(2*m+1)+b^(2*m+1))/(a+b) : Nat) : Int) := by
  rw [q_div (by omega : (a : Int)+(b : Int) ≠ 0)]
  simp only [Int.natCast_ediv, Int.natCast_add, Int.natCast_pow]

def QNat (f : Nat → Nat) (n m : Nat) : Nat :=
  (f n^(2*m+1) + f (n+1)^(2*m+1)) / (f n+f (n+1))

theorem fibPos (f : Nat → Nat) (h1 : f 1=1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) (n : Nat) : 0 < f (n+1) := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    change 0 < f (n+2)
    rw [fr]
    omega

theorem forward_natural (f : Nat → Nat) (f0 : f 0=0) (f1 : f 1=1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) {d i : Nat} (h : d ∣ f i) (k m : Nat) :
    S (d : Int) (QNat f (i+k) m : Int) ((-1 : Int)^(i*m)*Q (fw k).1 (fw k).2 m) := by
  have mod0 : S (d : Int) ↑(f i) 0 := by
    unfold S
    rw [← Int.natCast_emod, Nat.mod_eq_zero_of_dvd h]
    simp
  have hh := forward_quotient (fun n => (f n : Int)) (by simp [f0]) (by simp [f1])
      (by intro n; simp [fr]) mod0 k m
  rw [q_nat _ _ _ (by have := fibPos f f1 fr (i+k); omega)] at hh
  exact hh

theorem backward_natural (f : Nat → Nat) (f0 : f 0=0) (f1 : f 1=1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) {d i : Nat} (h : d ∣ f i) (k m : Nat) (hk : k≤i) :
    S (d : Int) (QNat f (i-k) m : Int) ((-1 : Int)^(i*m)*Q (bw k).1 (bw k).2 m) := by
  have mod0 : S (d : Int) ↑(f i) 0 := by
    unfold S
    rw [← Int.natCast_emod,Nat.mod_eq_zero_of_dvd h]
    simp
  have hh := backward_quotient (fun n => (f n : Int)) (by simp [f0]) (by simp [f1])
      (by intro n; simp [fr]) mod0 k m hk
  rw [q_nat _ _ _ (by have := fibPos f f1 fr (i-k); omega)] at hh
  exact hh

theorem odd_sign (m : Nat) : (-1 : Int)^(2*m+1) = -1 := by
  rw [Int.pow_succ, Int.pow_mul]
  simp [Int.pow_succ, Int.one_pow]

theorem even_sign (i r : Nat) : (-1 : Int)^(i*(2*r)) = 1 := by
  rw [show i*(2*r)=2*(i*r) by ac_rfl, Int.pow_mul]
  simp [Int.pow_succ, Int.one_pow]

theorem q_val_00 (m : Nat) : Q 0 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Q,ih,Int.pow_succ]

theorem q_val_11 (m : Nat) : Q 1 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Q,ih]

theorem q_val_10 (m : Nat) : Q 1 0 m = 1 := by
  cases m <;> simp [Q,Int.pow_succ,Int.one_pow]

theorem q_val_m11 (m : Nat) : Q (-1) 1 m = (2*m+1 : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Q,odd_sign,ih]
    simp
    omega

theorem q_val_2m1 (m : Nat) : Q 2 (-1) m = 2^(2*m+1)-1 := by
  have h := q_mul 2 (-1) m
  rw [odd_sign] at h
  simpa [Int.sub_eq_add_neg] using h

theorem nearby_three (f : Nat → Nat) (f0 : f 0=0) (f1 : f 1=1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) (n r : Nat) :
    S ↑(f n) ↑(QNat f (n+1) (2*r)) 1 ∧
    S ↑(f (n+1)) ↑(QNat f (n+1) (2*r)) 1 ∧
    S ↑(f (n+2)) ↑(QNat f (n+1) (2*r)) 1 := by
  refine ⟨?_,?_,?_⟩
  · have h := forward_natural f f0 f1 fr (Nat.dvd_refl (f n)) 1 (2*r)
    simpa [fw,even_sign,q_val_11] using h
  · have h := forward_natural f f0 f1 fr (Nat.dvd_refl (f (n+1))) 0 (2*r)
    simpa [fw,even_sign,q_val_00] using h
  · have h := backward_natural f f0 f1 fr (Nat.dvd_refl (f (n+2))) 1 (2*r) (by omega)
    simpa [bw,even_sign,q_val_10,show n+2-1=n+1 by omega] using h

theorem next_two (f : Nat → Nat) (f0 : f 0=0) (f1 : f 1=1)
    (fr : ∀ n, f (n+2)=f n+f (n+1)) (n m : Nat) :
    S ↑(f (n+2)) ↑(QNat f n m) ((-1 : Int)^((n+2)*m)*(2*m+1 : Int)) ∧
    S ↑(f (n+3)) ↑(QNat f n m) ((-1 : Int)^((n+3)*m)*(2^(2*m+1)-1 : Int)) := by
  refine ⟨?_,?_⟩
  · have h := backward_natural f f0 f1 fr (Nat.dvd_refl (f (n+2))) 2 m (by omega)
    simpa [bw,q_val_m11] using h
  · have h := backward_natural f f0 f1 fr (Nat.dvd_refl (f (n+3))) 3 m (by omega)
    simpa [bw,q_val_2m1] using h

#print axioms forward_natural
#print axioms backward_natural
#print axioms nearby_three
#print axioms next_two

end FibOddQuotientShift
