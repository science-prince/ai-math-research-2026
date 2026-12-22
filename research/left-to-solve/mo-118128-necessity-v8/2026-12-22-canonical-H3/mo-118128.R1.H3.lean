import OMAReductions.R_mo_118128_R1
import Mathlib

/- Original problem: MO 118128. Registered step: mo-118128.R1.H3.
   Owner credit: @science-prince. Proof core from the author's published #163 packet;
   affine-to-Mathlib adapter local to this file. Exact upstream reduction by @RGerhardt-Pressmind.
-/

/- Mirror -/
namespace Mirror59

/-- Euclid's multiplicative characterization of a prime. -/
structure Prime (p : Nat) : Prop where
  gt : 1 < p
  euclid : ∀ x y, p ∣ x * y → p ∣ x ∨ p ∣ y

variable {p : Nat}

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

/-- J(n) = (2n-1)!!, with J(0)=1. -/
def J : Nat → Nat
  | 0 => 1
  | n+1 => J n * (2*n+1)

theorem noOne (h : Prime p) : ¬p ∣ 1 := by
  intro q
  have := Nat.le_of_dvd (by omega) q
  have := h.gt
  omega

theorem splitPower (h : Prime p) (k : Nat) {x y : Nat} (d : p^k ∣ x*y) :
    ∃ i j : Nat, i+j=k ∧ p^i ∣ x ∧ p^j ∣ y := by
  have hp := h.gt
  induction k generalizing x y with
  | zero => exact ⟨0,0,rfl,by simp only [Nat.pow_zero, Nat.one_dvd],by simp only [Nat.pow_zero, Nat.one_dvd]⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ p] at d
    rcases h.euclid x y (Nat.dvd_trans (Nat.dvd_mul_right p _) d) with f|g
    · obtain ⟨u,rfl⟩ := f
      rw [Nat.mul_assoc] at d
      obtain ⟨i,j,eq,a,b⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by omega) d)
      exact ⟨i+1,j,by omega,by rw [Nat.pow_succ,Nat.mul_comm _ p];exact Nat.mul_dvd_mul (Nat.dvd_refl _) a,b⟩
    · obtain ⟨u,rfl⟩ := g
      rw [Nat.mul_left_comm] at d
      obtain ⟨i,j,eq,a,b⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by omega) d)
      exact ⟨i,j+1,by omega,a,by rw [Nat.pow_succ,Nat.mul_comm _ p];exact Nat.mul_dvd_mul (Nat.dvd_refl _) b⟩

theorem removeUnit (h : Prime p) {k x y : Nat} (a : ¬p ∣ y) (d : p^k ∣ x*y) :
    p^k ∣ x := by
  obtain ⟨i,j,e,b,c⟩ := splitPower h k d
  have z : j=0 := by
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.pow_succ] at c
      exact (a (Nat.dvd_trans (Nat.dvd_mul_left p _) c)).elim
  rw [← e,z,Nat.add_zero]
  exact b

theorem powUnit (h : Prime p) {y : Nat} (a : ¬p ∣ y) (k : Nat) : ¬p ∣ y^k := by
  induction k with
  | zero => exact noOne h
  | succ k ih =>
    rw [Nat.pow_succ]
    intro b
    exact (h.euclid _ _ b).elim ih a

theorem stripFact (h : Prime p) (n : Nat) :
    ∃ u, fact n = p^(n/p) * fact (n/p) * u ∧ ¬p ∣ u := by
  have hp := h.gt
  induction n with
  | zero =>
    refine ⟨1,?_,noOne h⟩
    simp only [fact, Nat.zero_div, Nat.pow_zero, Nat.mul_one]
  | succ n ih =>
    obtain ⟨u,e,g⟩ := ih
    by_cases d : p ∣ n+1
    · refine ⟨u,?_,g⟩
      have z := Nat.mul_div_cancel' d
      rw [Nat.succ_div_of_dvd d] at z
      rw [fact,e,Nat.succ_div_of_dvd d,Nat.pow_succ,fact,← z]
      ac_rfl
    · refine ⟨u*(n+1),?_,fun b => (h.euclid _ _ b).elim g d⟩
      rw [fact,e,Nat.succ_div,if_neg d,Nat.add_zero,Nat.mul_assoc]
      rfl


theorem powBound (h : Prime p) {k n : Nat} (d : p^k ∣ p^n) : k ≤ n :=
  (Nat.pow_le_pow_iff_right h.gt).mp
    (Nat.le_of_dvd (Nat.pow_pos (by have := h.gt;omega)) d)

theorem factBound (h : Prime p) (hp : 3 ≤ p) (n : Nat) (hn : 0 < n)
    {k : Nat} (d : p^k ∣ fact n) : 2*k+1 ≤ n := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨u,f,g⟩ := stripFact h n
    rw [f] at d
    obtain ⟨i,j,e,a,b⟩ := splitPower h k (removeUnit h g d)
    have z := powBound h a
    have le : 3 * (n/p) ≤ n :=
      Nat.le_trans (Nat.mul_le_mul_right (n/p) hp) (Nat.mul_div_le n p)
    by_cases q : n/p = 0
    · rw [q,fact] at b
      have w := powBound h (n:=0) (by simpa only [Nat.pow_zero, Nat.dvd_one, Nat.pow_eq_one] using b)
      omega
    · have w := ih (n/p) (by omega) (by omega) b
      omega

theorem splitEven (n : Nat) : fact (2*n) = J n * 2^n * fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, fact, fact, ih, J, Nat.pow_succ, fact,
      show 2*n+1+1 = 2*(n+1) by omega]
    ac_rfl

theorem peel (n : Nat) : fact (2*n+1) = J (n+1) * 2^n * fact n := by
  rw [fact,splitEven,J]
  ac_rfl

theorem twoCop (h : Prime p) (hp : p = 2) (n : Nat) : ¬p ∣ J n := by
  induction n with
  | zero => exact noOne h
  | succ n ih =>
    rw [J]
    intro d
    rcases h.euclid _ _ d with g|g
    · exact ih g
    · subst p;omega

theorem noLargeJ (h : Prime p) (n : Nat) (hn : 0 < n) {k : Nat}
    (d : p^k ∣ J n) : k < n := by
  have q := h.gt
  by_cases hp : p = 2
  · have b : k=0 := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.pow_succ] at d
        exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)).elim
    omega
  cases n with
  | zero => omega
  | succ n =>
    have e : p^k ∣ fact (2*n+1) := by
      rw [peel]
      exact Nat.dvd_trans d (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    have := factBound h (by omega) _ (by omega) e
    omega

def last (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => last n k * (2*n-(2*k+1))

theorem splitJ (n k : Nat) (hk : k ≤ n) : J n = J (n-k)*last n k := by
  induction k with
  | zero => simp only [Nat.sub_zero, last, Nat.mul_one]
  | succ k ih =>
    rw [ih (by omega),last,show n-k=n-(k+1)+1 by omega,J,
        show 2*(n-(k+1))+1=2*n-(2*k+1) by omega]
    ac_rfl

theorem belowPow (h : Prime p) {a x j : Nat} (x0 : 0 < x)
    (x1 : x < p^(a+1)) (d : p^j ∣ x) : j ≤ a := by
  have hx := Nat.lt_of_le_of_lt (Nat.le_of_dvd x0 d) x1
  have := (Nat.pow_lt_pow_iff_right h.gt).mp hx
  omega

theorem reflect (h : Prime p) {a n k i : Nat} (div : p^a ∣ 2*n)
    (hs : 2*k ≤ p^a) (hk : k ≤ n) (d : p^i ∣ last n k) : p^i ∣ J k := by
  induction k generalizing i with
  | zero => exact d
  | succ k ih =>
    rw [last] at d
    rw [J]
    obtain ⟨u,v,e,f,g⟩ := splitPower h i d
    have va : v ≤ a := by
      by_cases b : v ≤ a
      · exact b
      have w : p^a ∣ 2*n-(2*k+1) := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : a ≤ v)) g
      have q : p^a ∣ 2*k+1 := by
        simpa only [Nat.sub_sub_self (by omega : 2*k+1 ≤ 2*n)] using Nat.dvd_sub div w
      have := Nat.le_of_dvd (by omega) q
      omega
    have x := Nat.dvd_trans (Nat.pow_dvd_pow p va) div
    have y : p^v ∣ 2*k+1 := by
      simpa only [Nat.sub_sub_self (by omega : 2*k+1 ≤ 2*n)] using Nat.dvd_sub x g
    rw [← e,Nat.pow_add]
    exact Nat.mul_dvd_mul (ih (by omega) (by omega) f) y

theorem mirror (h : Prime p) (hp : 3 ≤ p) {a n k i : Nat} (hn : n=p^a)
    (hk : k ≤ n) (d : p^i ∣ last n k) : p^i ∣ J k := by
  induction k generalizing i with
  | zero => exact d
  | succ k ih =>
    rw [last] at d
    rw [J]
    obtain ⟨u,v,e,f,g⟩ := splitPower h i d
    have va : v ≤ a := by
      apply belowPow h (by omega) _ g
      rw [Nat.pow_succ,← hn]
      have := Nat.mul_le_mul_left n hp
      omega
    have q : p^v ∣ 2*n :=
      Nat.dvd_trans (Nat.pow_dvd_pow p va) (by rw [← hn];exact Nat.dvd_mul_left _ _)
    have y : p^v ∣ 2*k+1 := by
      simpa only [Nat.sub_sub_self (by omega : 2*k+1 ≤ 2*n)] using Nat.dvd_sub q g
    rw [← e,Nat.pow_add]
    exact Nat.mul_dvd_mul (ih (by omega) f) y

def seg (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => seg n k * (n+(k+1))

theorem splitSeg (n k : Nat) : fact (n+k) = fact n*seg n k := by
  induction k with
  | zero => simp only [Nat.add_zero, seg, Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ,fact,ih,seg,Nat.mul_assoc,Nat.add_assoc]

theorem mirrorSeg (h : Prime p) (hp : 3 ≤ p) {a n k i : Nat} (hn : n=p^a)
    (hk : k ≤ n) (d : p^i ∣ seg n k) : p^i ∣ fact k := by
  induction k generalizing i with
  | zero => exact d
  | succ k ih =>
    rw [seg] at d
    rw [fact]
    obtain ⟨u,v,e,f,g⟩ := splitPower h i d
    have va : v ≤ a := by
      apply belowPow h (by omega) _ g
      rw [Nat.pow_succ,← hn]
      have := Nat.mul_le_mul_left n hp
      omega
    have q : p^v ∣ n := hn ▸ Nat.pow_dvd_pow p va
    have y : p^v ∣ k+1 := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub g q
    rw [← e,Nat.pow_add]
    exact Nat.mul_dvd_mul (ih (by omega) f) y

theorem transferFact (h : Prime p) (hp : 3 ≤ p) {a n k : Nat} (hn : n=p^a)
    (d : p^k ∣ J n) : p^k ∣ fact n := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.one_dvd]
  | succ k ih =>
    have u := ih (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : k ≤ k+1)) d)
    have w : p^(k+1+k) ∣ fact (n+n) := by
      rw [← Nat.two_mul,splitEven,Nat.pow_add]
      exact Nat.mul_dvd_mul (Nat.dvd_trans d (Nat.dvd_mul_right _ _)) u
    rw [splitSeg] at w
    obtain ⟨i,j,e,f,g⟩ := splitPower h _ w
    have l := mirrorSeg h hp hn (Nat.le_refl n) g
    by_cases b : k+1 ≤ i
    · exact Nat.dvd_trans (Nat.pow_dvd_pow p b) f
    · exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : k+1 ≤ j)) l

theorem primePowerBound (h : Prime p) {a n k : Nat} (hn : n=p^a)
    (d : p^k ∣ J n) : 2*k+1 ≤ n := by
  have gt := h.gt
  have pos : 0 < n := by rw [hn];exact Nat.pow_pos (by omega)
  by_cases hp : p=2
  · cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ] at d
      exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)).elim
  exact factBound h (by omega) n pos (transferFact h (by omega) hn d)

def light (p n : Nat) : Prop := ∀ k, 0 < k → k ≤ n → ∀ i, p^i ∣ last n k → i < k

theorem primeLight (h : Prime p) {a n : Nat} (hn : n=p^a) : light p n := by
  intro k h0 hk i d
  have gt := h.gt
  by_cases hp : p=2
  · have u : p^i ∣ J n := by
      rw [splitJ n k hk]
      exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
    cases i with
    | zero => omega
    | succ i =>
      rw [Nat.pow_succ] at u
      exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) u)).elim
  exact noLargeJ h k h0 (mirror h (by omega) hn hk d)

def lower (n a q : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => lower n a q c j + J j * q^(n-j) * (c j * a^j)

def scaled (n a q : Nat) (c : Nat → Nat) := J n*a^n + lower n a q c n

theorem powSelf {q : Nat} (d : p ∣ q) {i j : Nat} (h : i ≤ j) : p^i ∣ q^j := by
  obtain ⟨u,rfl⟩ := d
  rw [Nat.mul_pow]
  exact Nat.dvd_trans (Nat.pow_dvd_pow p h) (Nat.dvd_mul_right _ _)

theorem drop (h : Prime p) {n a q k : Nat} (c : Nat → Nat) (l : light p n)
    (pq : p ∣ q) (d : p^k ∣ J n) (j : Nat) (hj : j ≤ n) :
    p^(k+1) ∣ lower n a q c j := by
  induction j with
  | zero => exact Nat.dvd_zero _
  | succ j ih =>
    rw [lower]
    apply Nat.dvd_add (ih (by omega))
    rw [splitJ n (n-j) (by omega),Nat.sub_sub_self (by omega : j ≤ n)] at d
    obtain ⟨u,v,e,f,g⟩ := splitPower h k d
    have lt := l (n-j) (by omega) (by omega) v g
    rw [show k+1=u+(v+1) by omega,Nat.pow_add]
    exact Nat.dvd_trans (Nat.mul_dvd_mul f (powSelf pq (by omega : v+1 ≤ n-j))) (Nat.dvd_mul_right _ _)

theorem dominance (h : Prime p) {n a q k : Nat} (c : Nat → Nat) (l : light p n)
    (pq : p ∣ q) (pa : ¬p ∣ a) :
    p^k ∣ scaled n a q c ↔ p^k ∣ J n := by
  constructor
  · intro d
    induction k with
    | zero => simp only [Nat.pow_zero, Nat.one_dvd]
    | succ k ih =>
      have z := ih (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : k ≤ k+1)) d)
      have u := drop h (a:=a) c l pq z n (Nat.le_refl _)
      apply removeUnit h (powUnit h pa n)
      unfold scaled at d
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub d u
  · intro d
    have u := drop h (a:=a) c l pq d n (Nat.le_refl _)
    exact Nat.dvd_add (Nat.dvd_trans d (Nat.dvd_mul_right _ _))
      (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : k ≤ k+1)) u)

theorem forceDenominator (h : Prime p) {n a q m D : Nat} (c : Nat → Nat)
    (hn : n=p^m) (pq : p ∣ q) (pa : ¬p ∣ a) (d : q^n ∣ D * scaled n a q c) :
    p^((n+1)/2) ∣ D := by
  obtain ⟨i,j,e,f,g⟩ := splitPower h n
    (Nat.dvd_trans (powSelf pq (Nat.le_refl _)) d)
  have z := primePowerBound h hn ((dominance h c (primeLight h hn) pq pa).mp g)
  exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : (n+1)/2 ≤ i)) f


def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | x+1, k+1 => choose x k + choose x (k+1)

theorem cBound {x k : Nat} (h : x < k) : choose x k = 0 := by
  induction x generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ x ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose,ih (by omega),ih (by omega)]

theorem cSelf (x : Nat) : choose x x = 1 := by
  induction x with
  | zero => rfl
  | succ x ih => rw [choose,cBound (by omega : x < x+1),ih]

theorem cMult (x k : Nat) :
    (k+1)*choose x (k+1)+k*choose x k = x*choose x k := by
  induction x generalizing k with
  | zero =>
    cases k <;> simp only [Nat.zero_add, choose, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
  | succ x ih =>
    cases k with
    | zero =>
      have a := ih 0
      simp only [Nat.zero_add, Nat.one_mul, choose, Nat.mul_one, Nat.add_zero] at a ⊢
      omega
    | succ k =>
      have a := ih (k+1)
      have b := ih k
      rw [choose,choose,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      rw [Nat.succ_mul (k+1) (choose x (k+1)), Nat.succ_mul k (choose x k),
        Nat.succ_mul x (choose x k), Nat.succ_mul x (choose x (k+1))]
      omega

def b (n j : Nat) : Nat := choose (n+j) (2*j)
def coef (n j : Nat) : Nat := J j * b n j

theorem bRec (n j : Nat) :
    (2*j+1)*b (n+2) (j+1) = (2*n+3)*b (n+1) j + (2*j+1)*b n (j+1) := by
  unfold b
  let x := n+1+j
  rw [show n+2+(j+1)=x+1+1 by omega,show n+(j+1)=x by omega,
      show n+1+j=x by rfl,show 2*(j+1)=2*j+1+1 by omega,choose,choose,choose]
  have c := cMult x (2*j)
  have t : 2*n+3 + 2*j = x+x+1 := by omega
  have e := congrArg (fun z => z * choose x (2*j)) t
  rw [Nat.add_mul (2*n+3),Nat.succ_mul (x+x),Nat.add_mul x x] at e
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.succ_mul (2*j) (choose x (2*j))]
  omega

theorem coefRec (n j : Nat) :
    coef (n+2) (j+1) = (2*n+3)*coef (n+1) j + coef n (j+1) := by
  unfold coef
  rw [J,Nat.mul_assoc,bRec,Nat.mul_add]
  ac_rfl

def pref (n a q : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pref n a q k + coef n k * a^k * q^(n-k)

theorem coefHigh {n k : Nat} (h : n < k) : coef n k = 0 := by
  unfold coef b
  rw [cBound (by omega : n+k < 2*k),Nat.mul_zero]

theorem coefTop (n : Nat) : coef n n = J n := by
  unfold coef b
  rw [← Nat.two_mul,cSelf,Nat.mul_one]

theorem const (n : Nat) : coef n 0 = 1 := by simp only [coef, J, b, Nat.add_zero, Nat.mul_zero, choose,
    Nat.mul_one]

theorem prefStop (n a q k : Nat) (h : n < k) :
    pref n a q k = pref n a q (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = n
    · rw [e]
    · rw [pref,coefHigh (by omega),Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
      exact ih (by omega)

theorem termRec (n a q k : Nat) :
    coef (n+2) (k+1) * a^(k+1) * q^(n+2-(k+1)) =
    (2*n+3)*a*(coef (n+1) k * a^k * q^(n+1-k)) +
       q^2 * (coef n (k+1) * a^(k+1) * q^(n-(k+1))) := by
  rw [coefRec,Nat.add_mul,Nat.add_mul,
      show n+2-(k+1)=n+1-k by omega,Nat.pow_succ a k]
  rw [show (2*n+3)*coef (n+1) k * (a^k*a) * q^(n+1-k) =
      (2*n+3)*a*(coef (n+1) k * a^k * q^(n+1-k)) by ac_rfl]
  apply congrArg (Nat.add _)
  · by_cases h : n < k+1
    · rw [coefHigh h]
      simp only [Nat.zero_mul, Nat.mul_zero]
    · rw [show n+1-k = 2+(n-(k+1)) by omega,Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem pSucc (n a q k : Nat) :
    pref n a q (k+1) = pref n a q k + coef n k * a^k * q^(n-k) := by rw [pref]

theorem prefRec (n a q k : Nat) :
    pref (n+2) a q (k+1) =
      (2*n+3)*a*pref (n+1) a q k + q^2 * pref n a q (k+1) := by
  induction k with
  | zero =>
    simp only [pref,const,Nat.pow_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_zero,Nat.one_mul]
    rw [Nat.pow_add,Nat.mul_comm]
  | succ k ih =>
    rw [pref,ih,termRec,pSucc (n+1) a q k,pSucc n a q (k+1),
      Nat.mul_add ( (2*n+3)*a),Nat.mul_add (q^2)]
    ac_rfl

theorem prefLower (n a q k : Nat) : pref n a q k = lower n a q (b n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pref,lower,ih,coef]
    ac_rfl

theorem prefAll (n a q : Nat) : pref n a q (n+1) = scaled n a q (b n) := by
  rw [pSucc,coefTop,Nat.sub_self,Nat.pow_zero,Nat.mul_one,prefLower,scaled,Nat.add_comm]

/-- Right multiplication of a row by q L_n(a/q). -/
def advance (a q n : Nat) (row : Nat × Nat) : Nat × Nat :=
  ((2*n+1)*a*row.1+q*row.2,q*row.1)

def row (a q : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => advance a q n (row a q n)

theorem rowRec (a q n : Nat) :
    (row a q (n+2)).1 = (2*n+3)*a*(row a q (n+1)).1 + q^2 * (row a q n).1 := by
  change (2*(n+1)+1)*a*(row a q (n+1)).1 + q*(q*(row a q n).1) = _
  rw [show 2*(n+1)+1=2*n+3 by omega,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc q q]

theorem rowFormula (a q n : Nat) : (row a q n).1 = pref n a q (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp only [row, pref, const, Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.zero_add]
    | succ n =>
      cases n with
      | zero =>
        rw [pSucc,coefTop,pSucc,const]
        simp only [row, advance, Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one, pref, Nat.pow_zero,
            Nat.sub_zero, Nat.pow_one, Nat.add_comm, Nat.add_zero, J, Nat.sub_self]
      | succ n =>
        rw [rowRec, ih (n+1) (by omega),ih n (by omega),prefRec n a q (n+2),
          prefStop n a q (n+2+1) (by omega)]

theorem forceRow (h : Prime p) {n a q m D : Nat}
    (hn : n=p^m) (pq : p ∣ q) (pa : ¬p ∣ a) (d : q^n ∣ D * (row a q n).1) :
    p^((n+1)/2) ∣ D := by
  rw [rowFormula,prefAll] at d
  exact forceDenominator h (b n) hn pq pa d


theorem factor (q : Nat) (hq : 1 < q) : ∃ p, Prime p ∧ p ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h : ∃ d, d ∣ q ∧ 1 < d ∧ d < q
    · obtain ⟨d,dq,h1,h2⟩ := h
      obtain ⟨p,pr,pd⟩ := ih d h2 h1
      exact ⟨p,pr,Nat.dvd_trans pd dq⟩
    · refine ⟨q,⟨hq,?_⟩,Nat.dvd_refl _⟩
      intro x y d
      by_cases a : q ∣ x
      · exact .inl a
      · have qx := Nat.gcd_dvd_left q x
        have pos := Nat.gcd_pos_of_pos_left x (by omega : 0 < q)
        have le := Nat.le_of_dvd (by omega) qx
        have lt : Nat.gcd q x < q := by
          by_cases b : Nat.gcd q x = q
          · exact (a (b ▸ Nat.gcd_dvd_right q x)).elim
          omega
        have one : Nat.gcd q x = 1 := by
          by_cases b : 1 < Nat.gcd q x
          · exact (h ⟨_,qx,b,lt⟩).elim
          omega
        have e := Nat.dvd_gcd (Nat.dvd_mul_right q y) d
        rw [Nat.gcd_mul_right,one,Nat.one_mul] at e
        exact .inr e

/-- Every uniformly bounded family of denominators clearing the
    first coordinate of (1,1)P_n forces a reduced denominator of one. -/
theorem rigidity {a q B : Nat} (hq : 0 < q) (cop : Nat.Coprime a q)
    (bd : ∀ n : Nat, ∃ D : Nat, 0 < D ∧ D ≤ B ∧ q^n ∣ D * (row a q n).1) :
    q = 1 := by
  by_cases u : 1 < q
  · obtain ⟨p,h,d⟩ := factor q u
    have t : ¬p ∣ a := by
      intro v
      have c := Nat.dvd_gcd v d
      rw [cop.gcd_eq_one] at c
      exact noOne h c
    obtain ⟨D,pos,le,z⟩ := bd (p^(2*B))
    have m := Nat.le_of_dvd pos (forceRow h (m:=2*B) rfl d t z)
    have g : 2*B < p^(2*B) := Nat.lt_pow_self h.gt
    have w : (p^(2*B)+1)/2 < p^((p^(2*B)+1)/2) := Nat.lt_pow_self h.gt
    omega
  omega


end Mirror59

/- Peak -/
namespace Mirror59

variable {p n k i L : Nat}

def term (n t : Nat) := 2*n - (2*t+1)

def peak (p n k t : Nat) : Prop :=
  ∀ u, u < k → ∀ v, p^v ∣ term n u → p^v ∣ term n t

theorem peakAux (hk : 0 < k)
    (b : ∀ u, u < k → ∀ v, p^v ∣ term n u → v ≤ L) :
    ∃ t, t < k ∧ peak p n k t := by
  induction L with
  | zero =>
    refine ⟨0,hk,?_⟩
    intro u hu v d
    have := b u hu v d
    rw [show v=0 by omega,Nat.pow_zero]
    exact Nat.one_dvd _
  | succ L ih =>
    by_cases x : ∃ t, t < k ∧ p^(L+1) ∣ term n t
    · obtain ⟨t,ht,z⟩ := x
      refine ⟨t,ht,?_⟩
      intro u hu v d
      exact Nat.dvd_trans (Nat.pow_dvd_pow p (b u hu v d)) z
    · apply ih
      intro u hu v d
      have := b u hu v d
      by_cases g : v = L+1
      · exact (x ⟨u,hu,g ▸ d⟩).elim
      omega

theorem pick (h : Prime p) (hk : 0 < k) (kn : k ≤ n) (b : 2*n ≤ p^(L+1)) :
    ∃ t, t < k ∧ peak p n k t := by
  apply peakAux (L:=L) hk
  intro u hu v d
  unfold term at d
  exact belowPow h (by omega) (by omega) d

theorem termGap (h : Prime p) (hp : 3 ≤ p) {u t : Nat}
    (ut : u ≤ t) (tn : t < n) (a : p^i ∣ term n u) (b : p^i ∣ term n t) :
    p^i ∣ t-u := by
  have d := Nat.dvd_sub a b
  unfold term at d
  rw [show 2*n-(2*u+1)-(2*n-(2*t+1))=(t-u)*2 by omega] at d
  have clear : ¬p ∣ 2 := fun x => by have := Nat.le_of_dvd (by omega) x;omega
  exact removeUnit h clear d

theorem splitLast (n t j : Nat) :
    last n (t+j) = last n t * last (n-t) j := by
  induction j with
  | zero => simp only [Nat.add_zero, last, Nat.mul_one]
  | succ j ih =>
    rw [Nat.add_succ,last,ih,last,Nat.mul_assoc,
      show 2*n-(2*(t+j)+1)=2*(n-t)-(2*j+1) by omega]

theorem factLeft {t : Nat} (h : Prime p)
    (a : ∀ u, u < t → ∀ v, p^v ∣ term n u → p^v ∣ t-u)
    (d : p^i ∣ last n t) : p^i ∣ fact t := by
  induction t generalizing i n with
  | zero => exact d
  | succ t ih =>
    rw [Nat.add_comm t,splitLast] at d
    obtain ⟨r,s,e,f,g⟩ := splitPower h i d
    have u : p^r ∣ t+1 := by
      apply a 0 (by omega) r
      simpa only [term, Nat.mul_zero, Nat.zero_add, last, Nat.one_mul] using f
    rw [← e,Nat.pow_add,fact,Nat.mul_comm (fact t)]
    refine Nat.mul_dvd_mul u (ih ?_ g)
    intro j hj v z
    have z' : p^v ∣ term n (j+1) := by
      unfold term at *
      rwa [show 2*n-(2*(j+1)+1)=2*(n-1)-(2*j+1) by omega]
    simpa only [Nat.reduceSubDiff] using a (j+1) (by omega) v z'

theorem factRight (h : Prime p)
    (a : ∀ u, u < k → ∀ v, p^v ∣ term n u → p^v ∣ u+1)
    (d : p^i ∣ last n k) : p^i ∣ fact k := by
  induction k generalizing i with
  | zero => exact d
  | succ k ih =>
    rw [last] at d
    obtain ⟨r,s,e,f,g⟩ := splitPower h i d
    rw [← e,Nat.pow_add,fact]
    exact Nat.mul_dvd_mul (ih (fun u hu => a u (by omega)) f) (a k (by omega) s g)

theorem preciseFact (h : Prime p) (k : Nat)
    {v : Nat} (d : p^v ∣ fact k) : (p-1)*v ≤ k := by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    by_cases u0 : k=0
    · rw [u0,fact] at d
      have := powBound h (n:=0) (by simpa only [Nat.pow_zero, Nat.dvd_one, Nat.pow_eq_one] using d)
      rw [show v=0 by omega,Nat.mul_zero]
      omega
    obtain ⟨u,f,g⟩ := stripFact h k
    rw [f] at d
    obtain ⟨i,j,e,a,b⟩ := splitPower h v (removeUnit h g d)
    have z := powBound h a
    have l := Nat.mul_div_le k p
    have y := Nat.mul_le_mul_right (k/p) h.gt
    have w := ih (k/p) (by omega) b
    rw [← e,Nat.mul_add]
    have c := Nat.mul_le_mul_left (p-1) z
    rw [Nat.sub_mul p 1 (k/p),Nat.one_mul] at c
    omega

/-- Upper bound valid at every endpoint; L bounds the valuation
    at a single position in the interval. -/
theorem rangeBound (h : Prime p) (hp : 3 ≤ p) (kn : k ≤ n) (b : 2*n ≤ p^(L+1))
    (d : p^i ∣ last n k) : (p-1)*i ≤ k+(p-1)*L := by
  by_cases k0 : k=0
  · rw [k0,last] at d
    have := powBound h (n:=0) (by simpa only [Nat.pow_zero, Nat.dvd_one, Nat.pow_eq_one] using d)
    rw [show i=0 by omega,Nat.mul_zero];omega
  obtain ⟨t,ht,pk⟩ := pick h (by omega : 0 < k) kn b
  let j := k-(t+1)
  rw [show k=t+1+j by omega, splitLast,last] at d
  obtain ⟨r,s,e,f,g⟩ := splitPower h i d
  obtain ⟨u,v,l,y,z⟩ := splitPower h r f
  have u1 := preciseFact h _ (factLeft h (fun m hm w c =>
    termGap h hp (by omega) (by omega) c (pk m (by omega) w c)) y)
  have v1 : v ≤ L := belowPow h (by omega) (by omega) z
  have s1 : p^s ∣ fact j := by
    apply factRight h _ g
    intro m hm w c
    have g' : p^w ∣ term n (t+1+m) := by
      unfold term at *
      rwa [show 2*n-(2*(t+1+m)+1)=2*(n-(t+1))-(2*m+1) by omega]
    have u2 := termGap h hp (by omega) (by omega) (pk _ (by omega) w g') g'
    rwa [show t+1+m-t=m+1 by omega] at u2
  have s2 := preciseFact h _ s1
  have v2 := Nat.mul_le_mul_left (p-1) v1
  rw [← e,← l, Nat.mul_add,Nat.mul_add]
  omega

theorem lastAll (n : Nat) : last n n = J n := by
  have a := splitJ n n (Nat.le_refl n)
  simpa only [Nat.sub_self, J, Nat.one_mul] using a.symm

theorem halfBound (h : Prime p) (hp : 3 ≤ p) (kn : k ≤ n) (b : 2*n ≤ p^(L+1))
    (d : p^i ∣ last n k) : 2*i ≤ k+2*L := by
  by_cases v : i ≤ L
  · omega
  have a := rangeBound h hp kn b d
  have c := Nat.mul_le_mul_right (i-L) (by omega : 2 ≤ p-1)
  rw [Nat.mul_sub,Nat.mul_sub] at c
  omega

theorem nearLight (h : Prime p) (hp : 3 ≤ p) {a : Nat}
    (mult : p^a ∣ n) (size : 4*L ≤ p^a) (b : 2*n ≤ p^(L+1)) :
    light p n := by
  intro k hk kn i d
  by_cases u : k ≤ 2*L
  · have m := Nat.dvd_trans mult (Nat.dvd_mul_left n 2)
    exact noLargeJ h k hk (reflect h m (by omega) kn d)
  have := halfBound h hp kn b d
  omega

/-- Cheap transfer of common denominators by one reverse step.
    The two scaled coordinates of a transported row need not be coprime. -/
def clears (a q n D : Nat) : Prop :=
  q^n ∣ D * (row a q n).1 ∧ q^n ∣ D * (row a q n).2

theorem back {a q D m : Nat} (hq : 0 < q)
    (d : clears a q (m+1) D) : clears a q m (D*q) := by
  obtain ⟨f,g⟩ := d
  change q^(m+1) ∣ D*((2*m+1)*a*(row a q m).1+q*(row a q m).2) at f
  change q^(m+1) ∣ D*(q*(row a q m).1) at g
  rw [Nat.pow_succ,Nat.mul_comm _ q,Nat.mul_left_comm] at g
  have y := Nat.dvd_of_mul_dvd_mul_left hq g
  have x := Nat.dvd_trans (Nat.pow_dvd_pow q (by omega : m ≤ m+1)) f
  rw [Nat.mul_add,Nat.mul_left_comm D] at x
  have z := Nat.dvd_sub x (Nat.dvd_trans y (Nat.dvd_mul_left _ ((2*m+1)*a)))
  rw [Nat.add_sub_cancel_left,← Nat.mul_assoc] at z
  refine ⟨?_,z⟩
  rw [Nat.mul_comm D q,Nat.mul_assoc]
  exact Nat.dvd_trans y (Nat.dvd_mul_left _ _)

theorem backMany {a q D m z : Nat} (hq : 0 < q)
    (d : clears a q (m+z) D) : clears a q m (D*q^z) := by
  induction z generalizing D with
  | zero => simpa only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] using d
  | succ z ih =>
    have y := ih (back hq d)
    rw [Nat.pow_succ,Nat.mul_comm (q^z),← Nat.mul_assoc]
    exact y

theorem seekPower (h : Prime p) (t : Nat) (ht : 0 < t) :
    ∃ a : Nat, t ≤ p^a ∧ p^a ≤ t*p := by
  have u : ∀ v : Nat, t ≤ p^v → ∃ a : Nat, t ≤ p^a ∧ p^a ≤ t*p := by
    intro v
    induction v with
    | zero =>
      intro d
      have z := Nat.mul_le_mul_right p ht
      have one := h.gt
      simp only [Nat.pow_zero] at d
      refine ⟨0,?_,?_⟩
      · simpa only [Nat.pow_zero] using d
      · rw [Nat.pow_zero]
        rw [Nat.one_mul] at z
        omega
    | succ v ih =>
      intro d
      by_cases c : t ≤ p^v
      · exact ih c
      · refine ⟨v+1,d,?_⟩
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right p (by omega)
  exact u t (Nat.le_of_lt (Nat.lt_pow_self h.gt))

theorem leadBound (h : Prime p) (hp : 3 ≤ p) {m j : Nat}
    (b : 2*m ≤ p^(L+1)) (d : p^j ∣ J m) : j ≤ m/(p-1)+L := by
  rw [← lastAll] at d
  have y := rangeBound h hp (Nat.le_refl _) b d
  have z : j-L ≤ m/(p-1) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.mul_sub]
    omega
  omega

theorem boundDen (h : Prime p) (hp : 3 ≤ p) {a q b u m z D : Nat}
    (hq : 0 < q) (pq : p ∣ q) (eq : q=p^b*u) (pu : ¬p ∣ u)
    (pa : ¬p ∣ a) (sm : 2*m ≤ p^(L+1)) (l : light p m)
    (d : clears a q (m+z) D) :
    ∃ i : Nat, p^i ∣ D ∧ b*m ≤ i+b*z+m/(p-1)+L := by
  have y := (backMany hq d).1
  rw [rowFormula,prefAll] at y
  have t : p^(b*m) ∣ q^m := by
    rw [eq,Nat.pow_mul,Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  obtain ⟨r,j,e,f,g⟩ := splitPower h _ (Nat.dvd_trans t y)
  obtain ⟨i,v,c,di,dv⟩ := splitPower h _ f
  rw [eq,Nat.mul_pow,← Nat.pow_mul] at dv
  have k := powBound h (removeUnit h (powUnit h pu z) dv)
  have s := leadBound h hp sm ((dominance h _ l pq pa).mp g)
  exact ⟨i,di,by omega⟩

theorem sharpLower (h : Prime p) (hp : 3 ≤ p) {a q b u D : Nat}
    (hq : 0 < q) (pq : p ∣ q) (eq : q=p^b*u) (pu : ¬p ∣ u)
    (pa : ¬p ∣ a) (sm : 2*n ≤ p^(L+1)) (d : clears a q n D) :
    p^(b*n - (n/(p-1)+L+2*b*(4*(L+1)*p))) ∣ D := by
  obtain ⟨t,lb,ub⟩ := seekPower h (4*(L+1)) (by omega)
  let m := p^t * (n/p^t)
  let z := n % p^t
  have zn := Nat.zero_le z
  have oz : z+m=n := Nat.mod_add_div n (p^t)
  have sz : z ≤ 4*(L+1)*p := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt n
    (Nat.pow_pos (by omega : 0 < p)))) ub
  have bm : 2*m ≤ p^(L+1) := by omega
  have l := nearLight h hp (Nat.dvd_mul_right (p^t) (n/p^t)) (by omega) bm
  obtain ⟨i,di,Y⟩ := boundDen h hp hq pq eq pu pa bm l
    (show clears a q (m+z) D by rwa [show m+z=n by omega])
  have bz := Nat.mul_le_mul_left b sz
  have div := Nat.div_le_div_right (c:=p-1) (by omega : m ≤ n)
  have add : b*n=b*z+b*m := by rw [← Nat.mul_add,oz]
  apply Nat.dvd_trans _ di
  apply Nat.pow_dvd_pow
  rw [Nat.mul_assoc 2 b]
  omega

theorem lowFact (h : Prime p) (sm : n < p^L) :
    ∃ v : Nat, p^v ∣ fact n ∧ n ≤ (p-1)*(v+L) := by
  have hp := h.gt
  induction L generalizing n with
  | zero =>
    rw [Nat.pow_zero] at sm
    exact ⟨0,by simp only [Nat.pow_zero, Nat.one_dvd],by omega⟩
  | succ L ih =>
    have g : n/p < p^L := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rwa [Nat.pow_succ] at sm
    obtain ⟨v,vp,vb⟩ := ih g
    obtain ⟨u,z,_⟩ := stripFact h n
    refine ⟨n/p+v,?_,?_⟩
    · rw [z,Nat.pow_add]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) vp) (Nat.dvd_mul_right _ _)
    · have t := Nat.mod_add_div n p
      have e := Nat.mod_lt n (by omega : 0 < p)
      rw [show n/p+v+(L+1)=n/p+(v+L)+1 by omega,Nat.mul_succ,Nat.mul_add,
          Nat.sub_mul p 1 (n/p),Nat.one_mul]
      omega

theorem lowJ (h : Prime p) (hp : 3 ≤ p) (sm : 2*n < p^L) :
    ∃ i : Nat, p^i ∣ J n ∧ n ≤ (p-1)*(i+L) := by
  obtain ⟨v,vp,vb⟩ := lowFact h sm
  rw [splitEven] at vp
  obtain ⟨u,k,e,f,g⟩ := splitPower h _ vp
  have t := preciseFact h _ g
  have clear : ¬p ∣ 2 := fun x => by have := Nat.le_of_dvd (by omega) x;omega
  have d := removeUnit h (powUnit h clear n) f
  rw [← e,show u+k+L=u+L+k by omega,Nat.mul_add] at vb
  exact ⟨u,d,by omega⟩

theorem lowTerm (h : Prime p) (hp : 3 ≤ p) {q j : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) (kn : k ≤ n) (jk : j ≤ k) :
    p^(n/(p-1)-L) ∣ J j * q^(n-j) := by
  obtain ⟨r,dx,ex⟩ := lowJ (n:=j) h hp (L:=L) (by omega)
  have z : n/(p-1) - L ≤ r+(n-j) := by
    have t := Nat.mul_div_le n (p-1)
    have u := Nat.mul_le_mul_right (n-j) (by omega : 1 ≤ p-1)
    rw [Nat.one_mul] at u
    have b : (p-1)*(n/(p-1)) ≤ (p-1)*(r+L+(n-j)) := by
      rw [Nat.mul_add (p-1) (r+L)]
      omega
    have := Nat.le_of_mul_le_mul_left b (by omega)
    omega
  apply Nat.dvd_trans (Nat.pow_dvd_pow p z)
  rw [Nat.pow_add]
  exact Nat.mul_dvd_mul dx (powSelf pq (Nat.le_refl _))

theorem lowPref (h : Prime p) (hp : 3 ≤ p) {a q : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) (kn : k ≤ n+1) :
    p^(n/(p-1)-L) ∣ pref n a q k := by
  induction k with
  | zero => exact Nat.dvd_zero _
  | succ k ih =>
    rw [pref]
    apply Nat.dvd_add (ih (by omega))
    rw [coef,show J k*b n k*a^k*q^(n-k) = J k*q^(n-k)*(b n k*a^k) by ac_rfl]
    exact Nat.dvd_trans (lowTerm h hp sm pq (k:=n) (Nat.le_refl _) (by omega)) (Nat.dvd_mul_right _ _)

theorem prevRate (hp : 3 ≤ p) (n : Nat) :
    (n+1)/(p-1) ≤ n/(p-1)+1 := by
  have a : n+1 ≤ n+(p-1) := by omega
  have y := Nat.div_le_div_right (c:=p-1) a
  rwa [Nat.add_div_right n (by omega : 0 < p-1)] at y

theorem sharpUpper (h : Prime p) (hp : 3 ≤ p) {a q : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) :
    p^(n/(p-1)-L) ∣ (row a q n).1 ∧ p^(n/(p-1)-L) ∣ (row a q n).2 := by
  constructor
  · rw [rowFormula]
    exact lowPref h hp sm pq (Nat.le_refl _)
  · cases n with
    | zero => simp only [Nat.zero_div, Nat.zero_le, Nat.sub_eq_zero_of_le, Nat.pow_zero, Nat.one_dvd]
    | succ n =>
      change p^((n+1)/(p-1)-L) ∣ q * (row a q n).1
      rw [rowFormula]
      have z := lowPref (a:=a) h hp (n:=n) (L:=L) (by omega) pq (Nat.le_refl _)
      have y := prevRate hp n
      apply Nat.dvd_trans (Nat.pow_dvd_pow p (by omega :
        (n+1)/(p-1)-L ≤ n/(p-1)-L+1))
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul pq z

theorem unramifiedTwo (h : Prime p) (hp : p=2) {a q : Nat}
    (pq : p ∣ q) (pa : ¬p ∣ a) : ¬ p ∣ (row a q n).1 := by
  have u : light p n := by
    intro k hk kn i d
    have v : p^i ∣ J n := by
      rw [splitJ n k kn]
      exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
    cases i with
    | zero => omega
    | succ i =>
      rw [Nat.pow_succ] at v
      exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) v)).elim
  rw [rowFormula,prefAll]
  intro d
  apply twoCop h hp n
  have w := (dominance h (b n) u pq pa (k:=1)).mp (by simpa only [Nat.pow_one] using d)
  simpa only [Nat.pow_one] using w

theorem fullTwo (h : Prime p) (hp : p=2) {a q b D : Nat}
    (pq : p ∣ q) (bq : p^b ∣ q) (pa : ¬p ∣ a) (d : clears a q n D) :
    p^(b*n) ∣ D := by
  have z : p^(b*n) ∣ q^n := by
    rw [Nat.pow_mul]
    exact powSelf bq (Nat.le_refl _)
  exact removeUnit h (unramifiedTwo h hp pq pa) (Nat.dvd_trans z d.1)


end Mirror59

/- Height -/
namespace Mirror59.Row

variable {p n k i L : Nat} (x y : Nat)

def coef (x y n k : Nat) := Mirror59.coef n k * (if n%2=k%2 then x else y)

theorem coefHigh {n k : Nat} (h : n < k) : coef x y n k = 0 := by
  rw [coef,Mirror59.coefHigh h,Nat.zero_mul]

theorem coefTop (n : Nat) : coef x y n n = J n*x := by
  simp only [coef, Mirror59.coefTop, ↓reduceIte]

theorem const (n : Nat) : coef x y n 0 = if n%2=0 then x else y := by
  simp only [coef, Mirror59.const, Nat.zero_mod, Nat.one_mul]

theorem coefRec (n k : Nat) :
    coef x y (n+2) (k+1) = (2*n+3)*coef x y (n+1) k + coef x y n (k+1) := by
  unfold coef
  rw [Mirror59.coefRec,
    show (n+2)%2 = n%2 by omega,
    show (if (n+1)%2=k%2 then x else y) = (if n%2=(k+1)%2 then x else y) by
      simp only [show (n+1)%2=k%2 ↔ n%2=(k+1)%2 by omega],
    Nat.add_mul,Nat.mul_assoc]

def pref (x y n a q : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pref x y n a q k + coef x y n k * a^k * q^(n-k)

theorem prefStop (n a q k : Nat) (h : n < k) :
    pref x y n a q k = pref x y n a q (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = n
    · rw [e]
    · rw [pref,coefHigh x y (by omega),Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
      exact ih (by omega)

theorem termRec (n a q k : Nat) :
    coef x y (n+2) (k+1) * a^(k+1) * q^(n+2-(k+1)) =
    (2*n+3)*a*(coef x y (n+1) k * a^k * q^(n+1-k)) +
       q^2 * (coef x y n (k+1) * a^(k+1) * q^(n-(k+1))) := by
  rw [coefRec,Nat.add_mul,Nat.add_mul,
      show n+2-(k+1)=n+1-k by omega,Nat.pow_succ a k]
  rw [show (2*n+3)*coef x y (n+1) k * (a^k*a) * q^(n+1-k) =
      (2*n+3)*a*(coef x y (n+1) k * a^k * q^(n+1-k)) by ac_rfl]
  apply congrArg (Nat.add _)
  · by_cases h : n < k+1
    · rw [coefHigh x y h]
      simp only [Nat.zero_mul, Nat.mul_zero]
    · rw [show n+1-k = 2+(n-(k+1)) by omega,Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem pSucc (n a q k : Nat) :
    pref x y n a q (k+1) = pref x y n a q k + coef x y n k * a^k * q^(n-k) := by rw [pref]

theorem prefRec (n a q k : Nat) :
    pref x y (n+2) a q (k+1) =
      (2*n+3)*a*pref x y (n+1) a q k + q^2 * pref x y n a q (k+1) := by
  induction k with
  | zero =>
    simp only [pref,const,Nat.pow_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one]
    rw [Nat.pow_add,show (n+2)%2=n%2 by omega]
    ac_rfl
  | succ k ih =>
    rw [pref,ih,termRec,pSucc x y (n+1) a q k,pSucc x y n a q (k+1),
      Nat.mul_add ( (2*n+3)*a),Nat.mul_add (q^2)]
    ac_rfl
def row (x y a q : Nat) : Nat → Nat × Nat
  | 0 => (x,y)
  | n+1 => advance a q n (row x y a q n)

theorem rowRec (a q n : Nat) :
    (row x y a q (n+2)).1 = (2*n+3)*a*(row x y a q (n+1)).1 + q^2 * (row x y a q n).1 := by
  change (2*(n+1)+1)*a*(row x y a q (n+1)).1 + q*(q*(row x y a q n).1) = _
  rw [show 2*(n+1)+1=2*n+3 by omega,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc q q]

theorem rowFormula (a q n : Nat) : (row x y a q n).1 = pref x y n a q (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp only [row, pref, const, Nat.zero_mod, ↓reduceIte, Nat.pow_zero, Nat.mul_one,
        Nat.sub_self, Nat.zero_add]
    | succ n =>
      cases n with
      | zero =>
        rw [pSucc,coefTop,pSucc,const]
        simp only [row, advance, Nat.mul_comm, Nat.zero_mul, Nat.zero_add, Nat.mul_one, pref, Nat.mod_succ,
            Nat.succ_ne_self, ↓reduceIte, Nat.pow_zero, Nat.sub_zero, Nat.pow_one, Nat.add_comm,
            Nat.add_zero, J, Nat.sub_self]
      | succ n =>
        rw [rowRec, ih (n+1) (by omega),ih n (by omega),prefRec x y n a q (n+2),
          prefStop x y n a q (n+2+1) (by omega)]

theorem lowPref (h : Prime p) (hp : 3 ≤ p) {a q : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) (kn : k ≤ n+1) :
    p^(n/(p-1)-L) ∣ pref x y n a q k := by
  induction k with
  | zero => exact Nat.dvd_zero _
  | succ k ih =>
    rw [pref]
    apply Nat.dvd_add (ih (by omega))
    rw [coef,Mirror59.coef,show J k*b n k*(if n%2=k%2 then x else y)*a^k*q^(n-k) = J k*q^(n-k)*(b n k*(if n%2=k%2 then x else y)*a^k) by ac_rfl]
    exact Nat.dvd_trans (lowTerm h hp sm pq (k:=n) (Nat.le_refl _) (by omega)) (Nat.dvd_mul_right _ _)
theorem sharpUpper (h : Prime p) (hp : 3 ≤ p) {a q : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) :
    p^(n/(p-1)-L) ∣ (row x y a q n).1 ∧ p^(n/(p-1)-L) ∣ (row x y a q n).2 := by
  constructor
  · rw [rowFormula]
    exact lowPref x y h hp sm pq (Nat.le_refl _)
  · cases n with
    | zero => simp only [Nat.zero_div, Nat.zero_le, Nat.sub_eq_zero_of_le, Nat.pow_zero, Nat.one_dvd]
    | succ n =>
      change p^((n+1)/(p-1)-L) ∣ q * (row x y a q n).1
      rw [rowFormula]
      have z := lowPref x y (a:=a) h hp (n:=n) (L:=L) (by omega) pq (Nat.le_refl _)
      have y := prevRate hp n
      apply Nat.dvd_trans (Nat.pow_dvd_pow p (by omega :
        (n+1)/(p-1)-L ≤ n/(p-1)-L+1))
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul pq z


theorem rowOnes (a q m : Nat) : row 1 1 a q m = Mirror59.row a q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [row,Mirror59.row,ih]

def common (a q n D : Nat) : Prop :=
  ∀ x y, q^n ∣ D * (row x y a q n).1 ∧ q^n ∣ D * (row x y a q n).2

theorem toClears {a q D : Nat} (d : common a q n D) : clears a q n D := by
  have z := d 1 1
  rw [rowOnes] at z
  exact z

theorem lowerHeight (h : Prime p) (hp : 3 ≤ p) {a q b u D : Nat}
    (hq : 0 < q) (pq : p ∣ q) (eq : q=p^b*u) (pu : ¬p ∣ u)
    (pa : ¬p ∣ a) (sm : 2*n ≤ p^(L+1)) (d : common a q n D) :
    p^(b*n - (n/(p-1)+L+2*b*(4*(L+1)*p))) ∣ D :=
  sharpLower h hp hq pq eq pu pa sm (toClears d)

theorem lowerTwo (h : Prime p) (hp : p=2) {a q b D : Nat}
    (pq : p ∣ q) (bq : p^b ∣ q) (pa : ¬p ∣ a) (d : common a q n D) :
    p^(b*n) ∣ D :=
  fullTwo h hp pq bq pa (toClears d)

theorem upperHeight (h : Prime p) (hp : 3 ≤ p) {a q : Nat}
    (sm : 2*n < p^L) (pq : p ∣ q) :
    common a q n (q^n / p^(n/(p-1)-L)) := by
  intro r s
  have u : p^(n/(p-1)-L) ∣ q^n :=
    powSelf pq (Nat.le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _))
  have w := Nat.div_mul_cancel u
  have y' := sharpUpper r s (a:=a) h hp sm pq
  constructor
  · have z := Nat.mul_dvd_mul_left (q^n / p^(n/(p-1)-L)) y'.1
    rwa [w] at z
  · have z := Nat.mul_dvd_mul_left (q^n / p^(n/(p-1)-L)) y'.2
    rwa [w] at z


end Mirror59.Row

/- Sample -/
namespace Mirror59.Sample

/-- Product of the factorials forced by triangular coefficient comparison. -/
def mults (m : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => mults m j * fact (m*(j+1))

def count (L m : Nat) := 4*L+6*m+3
def cols (L : Nat) := 4*(L+1)

theorem fpos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [fact]; exact Nat.mul_pos ih (by omega)

theorem mpos (m n : Nat) : 0 < mults m n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [mults]; exact Nat.mul_pos ih (fpos _)

theorem fweak {n k : Nat} (h : n ≤ k) : fact n ≤ fact k := by
  induction k with
  | zero =>
    rw [show n=0 by omega] <;> exact Nat.le_refl _
  | succ k ih =>
    by_cases g : n=k+1
    · rw [g] <;> exact Nat.le_refl _
    rw [fact]
    exact Nat.le_trans (ih (by omega)) (Nat.le_mul_of_pos_right _ (by omega))

theorem fpower (n t : Nat) : n^t ≤ fact (n+t) := by
  induction t with
  | zero => rw [Nat.pow_zero]; exact fpos _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.add_succ,fact]
    exact Nat.mul_le_mul ih (by omega)

theorem fmajo (n : Nat) : fact n ≤ 2^(n*n) := by
  induction n with
  | zero => simp only [fact, Nat.mul_zero, Nat.pow_zero, Std.le_refl]
  | succ n ih =>
    have a : n+1 ≤ 2^n := Nat.lt_two_pow_self
    rw [fact]
    apply Nat.le_trans (Nat.mul_le_mul ih a)
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by omega : 0 < 2)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem mlarge {m : Nat} (hm : 0 < m) (K t : Nat) :
    (K^(m*K))^t ≤ mults m (2*K+t) := by
  induction t with
  | zero => rw [Nat.pow_zero];exact mpos _ _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.add_succ,mults]
    apply Nat.mul_le_mul ih
    have g : K ≤ m*K := Nat.le_mul_of_pos_left _ hm
    apply Nat.le_trans (Nat.pow_le_pow_left g (m*K))
    apply Nat.le_trans (fpower _ _)
    apply fweak
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_left_comm m 2]
    omega

theorem grid {m K : Nat} (hm : 0 < m) (hk : 0 < K) :
    4*m ≤ 4*m*K ∧ 4*K ≤ 4*m*K ∧ 0 < 4*m*K := by
  have g := Nat.le_mul_of_pos_right m hk
  have t := Nat.le_mul_of_pos_left K hm
  rw [Nat.mul_assoc]
  omega

theorem entry {m K L A n j : Nat} (hm : 0 < m) (hk : 0 < K)
    (gridEq : L = 4*m*K) (ha : 0 < A)
    (hn : n ≤ count L m) (hj : j ≤ 4*K) :
    2^n * A^(n+j+1) ≤ (2*A)^(10*L) := by
  have := grid hm hk
  unfold count at hn
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right ha (by omega))

theorem detUpper {L A : Nat} (hL : 0 < L) (ha : 0 < A) :
    fact (cols L)*((2*A)^(10*L))^(cols L) ≤ (2*A)^(144*(L*L)) := by
  have u : cols L ≤ 8*L := by unfold cols;omega
  have g : 2 ≤ 2*A := by omega
  have f := Nat.le_trans (fmajo (cols L)) (Nat.pow_le_pow_left g _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ f)
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul u u) (Nat.mul_le_mul_left (10*L) u))
  rw [show 8*L*(8*L)=64*(L*L) by
        rw [Nat.mul_mul_mul_comm],
      show 10*L*(8*L)=80*(L*L) by
        rw [Nat.mul_mul_mul_comm]]
  omega

theorem closeExponent {m K : Nat} (hm : 0 < m) (hk : 0 < K) :
    144*(4*m*K*(4*m*K)) < 2000*m*(m*K)*(2*K) := by
  have p := Nat.mul_pos (Nat.mul_pos hm hm) (Nat.mul_pos hk hk)
  have q : 144*(4*m*K*(4*m*K))=2304*(m*m*(K*K)) := by
    change _=(144*(4*4))*(m*m*(K*K))
    ac_rfl
  have u : 2000*m*(m*K)*(2*K)=4000*(m*m*(K*K)) := by
    change _=(2000*2)*(m*m*(K*K))
    ac_rfl
  rw [q,u]
  omega

/-- An explicit finite grid. L is a multiple of m so the degree-mj
    column replacements include j=1,...,4K. -/
theorem finiteHeight {A m K : Nat} (ha : 0 < A) (hm : 0 < m)
    (kEq : K=(2*A)^(2000*m)) :
    let L := 4*m*K
    let D := cols L
    let X := (2*A)^(10*L)
    (∀ n j, n ≤ count L m → j ≤ 4*K → 2^n*A^(n+j+1) ≤ X) ∧
    fact D*X^D < mults m (4*K) := by
  have hk : 0 < K := by rw [kEq];exact Nat.pow_pos (by omega)
  dsimp only
  refine ⟨fun _ _ hn hj => entry hm hk rfl ha hn hj,?_⟩
  have g := grid hm hk
  apply Nat.lt_of_le_of_lt (detUpper g.2.2 ha)
  rw [show 4*K = 2*K+2*K by omega]
  apply Nat.lt_of_lt_of_le _ (mlarge hm K (2*K))
  have y : (K^(m*K))^(2*K)=(2*A)^(2000*m*(m*K)*(2*K)) := by
    rw [Nat.pow_mul (2*A),Nat.pow_mul (2*A),← kEq]
  rw [y]
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2*A)).mpr (closeExponent hm hk)


end Mirror59.Sample

/- Symbol -/
namespace Mirror59.Symbol

variable {ι : Type} {r s d : Nat}

abbrev Seq := Nat → Int
abbrev Data (ι : Type) := Nat → ι → Int

/-- Finite integral linear forms on the input row. -/
inductive Lin (ι : Type) where
  | proj (i : ι)
  | plus (u v : Lin ι)
  | scale (c : Int) (u : Lin ι)

def Lin.val : Lin ι → (ι → Int) → Int
  | .proj i, x => x i
  | .plus u v, x => u.val x + v.val x
  | .scale c u, x => c*u.val x

def Lin.subst : Lin ι → (ι → Lin ι) → Lin ι
  | .proj i, t => t i
  | .plus u v, t => .plus (u.subst t) (v.subst t)
  | .scale c u, t => .scale c (u.subst t)

theorem Lin.val_subst (u : Lin ι) (t : ι → Lin ι) (x : ι → Int) :
    (u.subst t).val x = u.val (fun i => (t i).val x) := by
  induction u with
  | proj i => rfl
  | plus u v a b => simp only [subst,val,a,b]
  | scale c u a => simp only [subst,val,a]

/-- Degree-d polynomial linear form in Horner form, allowing zero top. -/
inductive Poly (ι : Type) : Nat → Type where
  | base (u : Lin ι) : Poly ι 0
  | step {k : Nat} (p : Poly ι k) (u : Lin ι) : Poly ι (k+1)

def Poly.val : {k : Nat} → Poly ι k → Nat → (ι → Int) → Int
  | _, .base u, _, x => u.val x
  | _, .step p u, n, x => (n : Int) * p.val n x + u.val x

def Poly.top : {k : Nat} → Poly ι k → Lin ι
  | _, .base u => u
  | _, .step p _ => p.top

/-- Integral span of all binomial sample columns below level r. -/
inductive Low (X : Data ι) (r : Nat) : Seq → Prop where
  | zero : Low X r (fun _ => 0)
  | gen (i : ι) {k : Nat} (hk : k < r) :
      Low X r (fun n => (choose n k : Int)*X n i)
  | plus {f g : Seq} : Low X r f → Low X r g → Low X r (fun n => f n + g n)
  | scale (c : Int) {f : Seq} : Low X r f → Low X r (fun n => c*f n)

variable {X : Data ι} {f g : Seq}

theorem Low.change (a : Low X r f) (e : ∀ n, f n = g n) : Low X r g :=
  (funext e) ▸ a

theorem Low.raise (a : Low X r f) (h : r ≤ s) : Low X s f := by
  induction a with
  | zero => exact .zero
  | gen i hk => exact .gen i (by omega)
  | plus _ _ l m => exact .plus l m
  | scale c _ l => exact .scale c l

theorem Low.form (u : Lin ι) (h : r < s) :
    Low X s (fun n => (choose n r : Int)*u.val (X n)) := by
  induction u with
  | proj i => exact .gen i h
  | plus u v a b =>
    apply (Low.plus a b).change
    intro n
    rw [Lin.val,Int.mul_add]
  | scale c u a =>
    apply (Low.scale c a).change
    intro n
    rw [Lin.val,Int.mul_left_comm]

theorem chooseMul (n k : Nat) :
    (k+1 : Int)* (choose n (k+1) : Int) + k*(choose n k : Int) =
      n*(choose n k : Int) := by
  have e := congrArg (fun i : Nat => (i : Int)) (cMult n k)
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] using e

theorem Low.time (a : Low X r f) (j : Nat) :
    Low X (r+1) (fun n => ((n+j : Nat) : Int)*f n) := by
  induction a with
  | zero =>
    apply Low.zero.change
    intro n
    exact (Int.mul_zero _).symm
  | @gen i k hk =>
    have h₁ : k+1 < r+1 := by omega
    have h₂ : k < r+1 := by omega
    apply (Low.plus (Low.scale ((k:Int)+1) (Low.gen i h₁))
      (Low.scale ((k:Int)+j) (Low.gen i h₂))).change
    intro n
    have e := congrArg (fun z : Int => z * X n i) (chooseMul n k)
    rw [Int.natCast_add]
    grind only
  | plus _ _ l m =>
    apply (Low.plus l m).change
    intro n
    rw [Int.mul_add]
  | scale c _ l =>
    apply (Low.scale c l).change
    intro n
    rw [Int.mul_left_comm]

def mark (X : Data ι) (r : Nat) (u : Lin ι) (n : Nat) : Int :=
  (fact r : Int)*((choose n r : Int)*u.val (X n))

def Lead (X : Data ι) (r : Nat) (f : Seq) (u : Lin ι) : Prop :=
  Low X r (fun n => f n - mark X r u n)

variable {u v : Lin ι}

theorem Lead.weaken (a : Lead X r f u) : Low X (r+1) f := by
  have b : Low X (r+1) (mark X r u) :=
    .scale (fact r) (.form u (by omega))
  unfold Lead at a
  apply (Low.plus (a.raise (by omega : r ≤ r+1)) b).change
  intro n
  omega

theorem Lead.plus (a : Lead X r f u) (b : Lead X r g v) :
    Lead X r (fun n => f n + g n) (.plus u v) := by
  unfold Lead at *
  apply (Low.plus a b).change
  intro n
  simp only [mark,Lin.val,Int.mul_add]
  omega

theorem Lead.scale (a : Lead X r f u) (c : Int) :
    Lead X r (fun n => c*f n) (.scale c u) := by
  unfold Lead at *
  apply (Low.scale c a).change
  intro n
  simp only [mark,Lin.val]
  grind only

theorem Lead.addLow (a : Lead X r f u) (b : Low X r g) :
    Lead X r (fun n => f n + g n) u := by
  unfold Lead at *
  apply (Low.plus a b).change
  intro n
  grind only

theorem triangular (r j n : Nat) :
    ((n+j : Nat) : Int)*(fact r : Int)*(choose n r : Int) =
      (fact (r+1) : Int)*(choose n (r+1) : Int) +
      ((r : Int)+j)*(fact r : Int)*(choose n r : Int) := by
  have e := congrArg (fun z : Int => z*(fact r : Int)) (chooseMul n r)
  rw [fact,Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind only

theorem Lead.time (a : Lead X r f u) (j : Nat) :
    Lead X (r+1) (fun n => ((n+j : Nat) : Int)*f n) u := by
  unfold Lead at *
  have b : Low X (r+1) (mark X r u) :=
    .scale (fact r) (.form u (by omega))
  apply (Low.plus (a.time j) (Low.scale ((r : Int)+j) b)).change
  intro n
  have e := congrArg (fun z : Int => z*u.val (X n)) (triangular r j n)
  simp only [mark]
  grind only

theorem formLead (Y : Data ι) (V : ι → Lin ι)
    (a : ∀ i, Lead X r (fun n => Y n i) (V i))
    (p : Lin ι) : Lead X r (fun n => p.val (Y n)) (p.subst V) := by
  induction p with
  | proj i => exact a i
  | plus u v l m => exact l.plus m
  | scale c u l => exact l.scale c

theorem polyLead (Y : Data ι) (V : ι → Lin ι)
    (a : ∀ i, Lead X r (fun n => Y n i) (V i))
    (p : Poly ι d) (j : Nat) :
    Lead X (r+d) (fun n => p.val (n+j) (Y n)) (p.top.subst V) := by
  induction p with
  | base u => exact formLead Y V a u
  | @step k p u ih =>
    have z := (formLead Y V a u).weaken
    exact (ih.time j).addLow (z.raise (by omega))

/-- Symbolic powers of the leading coefficient matrix. -/
def topPower (T : ι → Poly ι d) : Nat → ι → Lin ι
  | 0, i => .proj i
  | j+1, i => (T i).top.subst (topPower T j)

theorem shifted (T : ι → Poly ι d)
    (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (j : Nat) (i : ι) :
    Lead X (d*j) (fun n => X (n+j) i) (topPower T j i) := by
  induction j generalizing i with
  | zero =>
    unfold Lead
    apply Low.zero.change
    intro n
    simp only [Nat.add_zero, mark, Nat.mul_zero, fact, Int.cast_ofNat_Int, choose, topPower, Lin.val,
        Int.one_mul, Int.sub_self]
  | succ j ih =>
    have z := polyLead (X:=X) (r:=d*j) (fun n => X (n+j)) (topPower T j) ih (T i) j
    rw [Nat.mul_succ,topPower,show (fun n => X (n+(j+1)) i) =
        (fun n => (T i).val (n+j) (X (n+j))) from funext fun n => h (n+j) i]
    exact z

/-- Allow earlier levels and columns of the same level other than i. -/
inductive Other (X : Data ι) (r : Nat) (i : ι) : Seq → Prop where
  | low {f : Seq} : Low X r f → Other X r i f
  | same (k : ι) (hk : k ≠ i) : Other X r i (fun n => (choose n r : Int)*X n k)
  | plus {f g : Seq} : Other X r i f → Other X r i g → Other X r i (fun n => f n + g n)
  | scale (c : Int) {f : Seq} : Other X r i f → Other X r i (fun n => c*f n)

variable {i : ι}

theorem Other.change (a : Other X r i f) (e : ∀ n, f n = g n) : Other X r i g :=
  (funext e) ▸ a

variable [DecidableEq ι]

def unit (i k : ι) : Int := if k=i then 1 else 0

theorem otherTerms (u : Lin ι) (i : ι) :
    Other X r i (fun n => (choose n r : Int)*(u.val (X n) - u.val (unit i)*X n i)) := by
  induction u with
  | proj k =>
    by_cases z : k=i
    · apply (Other.low Low.zero).change
      intro n
      simp only [Lin.val, z, unit, ↓reduceIte, Int.one_mul, Int.sub_self, Int.mul_zero]
    · apply (Other.same k z).change
      intro n
      simp only [Lin.val, unit, z, ↓reduceIte, Int.zero_mul, Int.sub_zero]
  | plus u v l m =>
    apply (Other.plus l m).change
    intro n
    simp only [Lin.val]
    grind only
  | scale c u l =>
    apply (Other.scale c l).change
    intro n
    simp only [Lin.val]
    grind only

theorem replacement (T : ι → Poly ι d)
    (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (j : Nat) (i : ι) :
    Other X (d*j) i (fun n => X (n+j) i -
      ((fact (d*j) : Int)*(topPower T j i).val (unit i)) *
      ((choose n (d*j) : Int)*X n i)) := by
  have z := shifted T h j i
  have y := otherTerms (X:=X) (r:=d*j) (topPower T j i) i
  apply (Other.plus (Other.low z) (Other.scale (fact (d*j)) y)).change
  intro n
  simp only [mark]
  grind only

end Mirror59.Symbol

/- Multilinear -/
namespace Mirror59.Symbol

open Mirror59.Sample

abbrev Family (ι : Type) := Nat → ι → Seq
abbrev Form (ι : Type) := Family ι → Int

variable {ι : Type} [DecidableEq ι]

def raw (X : Data ι) : Family ι :=
  fun k i n => (choose n k : Int) * X n i

def put (C : Family ι) (k : Nat) (i : ι) (f : Seq) : Family ι :=
  fun j u => if j=k ∧ u=i then f else C j u

theorem put_self (C : Family ι) (k : Nat) (i : ι) :
    put C k i (C k i) = C := by
  funext j u
  unfold put
  by_cases h : j=k ∧ u=i
  · rw [if_pos h,h.1,h.2]
  · rw [if_neg h]

/-- Only the three column identities used in the argument. -/
structure Alternates (L : Nat) (F : Form ι) : Prop where
  add : ∀ (C : Family ι) k i f g, k ≤ L →
    F (put C k i (fun n => f n + g n)) = F (put C k i f) + F (put C k i g)
  scale : ∀ (C : Family ι) k i (c : Int) f, k ≤ L →
    F (put C k i (fun n => c*f n)) = c*F (put C k i f)
  repeatCol : ∀ (C : Family ι) k i b v, k ≤ L → b ≤ L → (b ≠ k ∨ v ≠ i) →
    F (put C k i (C b v)) = 0

variable {X : Data ι} {L r d : Nat} {F : Form ι} {C : Family ι}
variable {i : ι} {f : Seq}

theorem zeroAt (a : Alternates L F) (h : r ≤ L) (C : Family ι) (i : ι) :
    F (put C r i (fun _ => 0)) = 0 := by
  have z := a.scale C r i 0 (fun _ => 0) h
  simpa only [Int.mul_zero, Int.zero_mul] using z

theorem vanishLow (a : Alternates L F) (h : r ≤ L)
    (orig : ∀ k, k ≤ r → ∀ v, C k v = raw X k v)
    (i : ι) (u : Low X r f) : F (put C r i f) = 0 := by
  induction u with
  | zero => exact zeroAt a h C i
  | @gen k v hv =>
    have z := a.repeatCol C r i v k h (by omega) (.inl (by omega))
    rwa [orig v (by omega) k] at z
  | plus _ _ l m => rw [a.add _ _ _ _ _ h,l,m,Int.add_zero]
  | scale c _ l => rw [a.scale _ _ _ _ _ h,l,Int.mul_zero]

theorem vanishOther (a : Alternates L F) (h : r ≤ L)
    (orig : ∀ k, k ≤ r → ∀ v, C k v = raw X k v)
    (u : Other X r i f) : F (put C r i f) = 0 := by
  induction u with
  | low l => exact vanishLow a h orig i l
  | same k e =>
    have z := a.repeatCol C r i r k h h (.inr e)
    rwa [orig r (Nat.le_refl _) k] at z
  | plus _ _ l m => rw [a.add _ _ _ _ _ h,l,m,Int.add_zero]
  | scale c _ l => rw [a.scale _ _ _ _ _ h,l,Int.mul_zero]

theorem scaleOne (a : Alternates L F) (T : ι → Poly ι d)
    (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (j : Nat) (i : ι) (bound : d*j ≤ L)
    (orig : ∀ k, k ≤ d*j → ∀ v, C k v = raw X k v) :
    F (put C (d*j) i (fun n => X (n+j) i)) =
      (fact (d*j) : Int)*(topPower T j i).val (unit i)*F C := by
  let c : Int := (fact (d*j) : Int)*(topPower T j i).val (unit i)
  let u : Seq := fun n => X (n+j) i-c*(raw X (d*j) i n)
  have z : F (put C (d*j) i u)=0 := vanishOther a bound orig (replacement T h j i)
  have e : (fun n => X (n+j) i) = (fun n => u n + c*C (d*j) i n) := by
    funext n
    rw [orig _ (Nat.le_refl _) i]
    exact (Int.sub_add_cancel _ _).symm
  rw [e,a.add _ _ _ _ _ bound,z,Int.zero_add,a.scale _ _ _ _ _ bound,put_self]

def Altered (X : Data ι) (j : Nat) (C B : Family ι) : Prop :=
  ∀ k v, B k v = C k v ∨ ∃ t, t ≤ j ∧ B k v = (fun n => X (n+t) v)

theorem replaceDescending (a : Alternates L F) (T : ι → Poly ι d) (hd : 0 < d)
    (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (i : ι) (nz : ∀ j, 0 < j → (topPower T j i).val (unit i) ≠ 0)
    (j : Nat) (bound : d*j ≤ L)
    (orig : ∀ k, k ≤ d*j → ∀ v, C k v = raw X k v) :
    ∃ B, Altered X j C B ∧ mults d j * (F C).natAbs ≤ (F B).natAbs := by
  induction j generalizing C with
  | zero =>
    refine ⟨C,fun _ _ => .inl rfl,?_⟩
    rw [mults,Nat.one_mul] <;> exact Nat.le_refl _
  | succ j ih =>
    let A := put C (d*(j+1)) i (fun n => X (n+(j+1)) i)
    have z : F A = (fact (d*(j+1)) : Int)*(topPower T (j+1) i).val (unit i)*F C :=
      scaleOne a T h _ _ bound orig
    have bigger : d*j < d*(j+1) := by rw [Nat.mul_succ];omega
    have unchanged : ∀ k, k ≤ d*j → ∀ v, A k v = raw X k v := by
      intro k hk v
      have ne : ¬(k=d*(j+1) ∧ v=i) := fun e => by have := e.1;omega
      exact (if_neg ne).trans (orig k (by omega) v)
    obtain ⟨B,alt,le⟩ := ih (by omega) unchanged
    refine ⟨B,?_,?_⟩
    · intro k v
      rcases alt k v with e|⟨t,ht,eq⟩
      · by_cases y : k=d*(j+1) ∧ v=i
        · refine .inr ⟨j+1,Nat.le_refl _,?_⟩
          rw [e]
          unfold A put
          rw [if_pos y,y.2]
        · exact .inl (e.trans (if_neg y))
      · exact .inr ⟨t,by omega,eq⟩
    · rw [mults,Nat.mul_assoc]
      apply Nat.le_trans _ le
      apply Nat.mul_le_mul_left
      rw [z,Int.natAbs_mul,Int.natAbs_mul]
      have p := Int.natAbs_pos.mpr (nz (j+1) (by omega))
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p)

theorem chooseBound (n k : Nat) : choose n k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => exact Nat.pow_pos (by omega)
    | succ k =>
      rw [choose,Nat.pow_succ]
      have a := ih k
      have b := ih (k+1)
      omega

omit [DecidableEq ι] in
theorem cellBound {A : Nat} (ha : 0 < A)
    (growth : ∀ n i, (X n i).natAbs ≤ A^(n+1))
    {B : Family ι} {J : Nat} (z : Altered X J (raw X) B)
    (k : Nat) (i : ι) (n : Nat) :
    (B k i n).natAbs ≤ 2^n*A^(n+J+1) := by
  rcases z k i with e|⟨t,ht,e⟩
  · rw [e,raw,Int.natAbs_mul]
    exact Nat.mul_le_mul (chooseBound _ _) (Nat.le_trans (growth _ _) (Nat.pow_le_pow_right ha (by omega)))
  · rw [e]
    exact Nat.le_trans (growth _ _) (Nat.le_trans (Nat.pow_le_pow_right ha (by omega : n+t+1 ≤ n+J+1))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))

/-- A determinant of a square minor on the sample satisfies this
    absolute-value bound by its ordinary Leibniz formula. -/
def MinorBound (L d : Nat) (F : Form ι) : Prop :=
  ∀ (B : Family ι) (H : Nat),
    (∀ k, k ≤ L → ∀ i n, n ≤ count L d → (B k i n).natAbs ≤ H) →
    (F B).natAbs ≤ fact (cols L)*H^(cols L)

/-- Any alternating functional with the corresponding determinant size
    bound annihilates the original sample. No assumptions about full
    column rank, arithmetic divisibility, or the existence of a relation. -/
theorem vanish {A K : Nat} (ha : 0 < A) (hd : 0 < d)
    (eqK : K=(2*A)^(2000*d)) (eqL : L=4*d*K)
    (growth : ∀ n i, (X n i).natAbs ≤ A^(n+1))
    (T : ι → Poly ι d) (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (i : ι) (nz : ∀ j, 0 < j → (topPower T j i).val (unit i) ≠ 0)
    (a : Alternates L F) (b : MinorBound L d F) : F (raw X) = 0 := by
  obtain ⟨bound,small⟩ := finiteHeight ha hd eqK
  have degrees : d*(4*K) ≤ L := by
    rw [eqL,Nat.mul_left_comm d 4,Nat.mul_assoc] <;> exact Nat.le_refl _
  obtain ⟨C,alt,le⟩ := replaceDescending (C:=raw X) a T hd h i nz (4*K) degrees
    (fun _ _ _ => rfl)
  have upper := b C ((2*A)^(10*L)) (by
    intro k _ u n hn
    apply Nat.le_trans (cellBound ha growth alt k u n)
    rw [eqL] at hn ⊢
    exact bound n (4*K) hn (Nat.le_refl _))
  by_cases p : F (raw X) = 0
  · exact p
  have big := Nat.le_mul_of_pos_right (mults d (4*K)) (Int.natAbs_pos.mpr p)
  have z := Nat.le_trans big (Nat.le_trans le upper)
  rw [eqL] at z
  exact (Nat.not_lt_of_ge z small).elim

end Mirror59.Symbol

/- Minor -/
namespace Mirror59.Det

abbrev Col := Nat → Int
abbrev Row := Col → List Col → Int

/-- First-row expansion operator, signs + - + ... . -/
def lap : List Col → Row → Int
  | [], _ => 0
  | a::xs, f => f a xs - lap xs (fun b ys => f b (a::ys))

def sgn : List Col → Int
  | [] => 1
  | _::xs => -sgn xs

theorem split (f : Row) (a b : List Col) :
    lap (a++b) f =
      lap a (fun c l => f c (l++b)) +
      sgn a * lap b (fun c l => f c (a++l)) := by
  induction a generalizing f with
  | nil => simp only [List.nil_append, lap, sgn, Int.one_mul, Int.zero_add]
  | cons x xs ih =>
    rw [List.cons_append,lap,ih,lap,sgn]
    simp only [List.cons_append,Int.neg_mul]
    omega

theorem lapAdd (f g h : Row) (e : ∀ c l, f c l = g c l + h c l) (a : List Col) :
    lap a f = lap a g + lap a h := by
  induction a generalizing f g h with
  | nil => rfl
  | cons x xs ih =>
    rw [lap,lap,lap,e,ih _ _ _ (fun c l => e c (x::l))]
    omega

theorem lapScale (f g : Row) (t : Int) (e : ∀ c l, f c l = t*g c l) (a : List Col) :
    lap a f = t*lap a g := by
  induction a generalizing f g with
  | nil => simp only [lap, Int.mul_zero]
  | cons x xs ih =>
    rw [lap,lap,e,ih _ _ (fun c l => e c (x::l)),Int.mul_sub]

theorem lapNeg (f g : Row) (e : ∀ c l, f c l = -(g c l)) (a : List Col) :
    lap a f = -lap a g := by
  simpa only [Int.reduceNeg, Int.neg_one_mul] using lapScale f g (-1) (by simpa only [Int.reduceNeg, Int.neg_one_mul] using e) a

/-- The Leibniz determinant by recursive row expansion; use equal
    lengths for square minors. -/
def det : List Nat → List Col → Int
  | [], xs => if xs.length=0 then 1 else 0
  | n::ns, xs => lap xs (fun x ys => x n * det ns ys)

theorem atSlot (n : Nat) (ns : List Nat) (a b : List Col) (x : Col) :
    det (n::ns) (a++x::b) =
      lap a (fun c l => c n * det ns (l++x::b)) +
        sgn a * (x n * det ns (a++b) -
          lap b (fun c l => c n * det ns (a++x::l))) := by
  rw [det,split,lap]

theorem atPair (n : Nat) (ns : List Nat) (a b : List Col) (x y : Col) :
    det (n::ns) (a++x::y::b) =
      lap a (fun c l => c n * det ns (l++x::y::b)) +
        sgn a * (x n * det ns (a++y::b) -
          (y n * det ns (a++x::b) -
            lap b (fun c l => c n * det ns (a++x::y::l)))) := by
  rw [atSlot,lap]

theorem detAdd (ns : List Nat) (a b : List Col) (x y : Col) :
    det ns (a++(fun n => x n+y n)::b) =
    det ns (a++x::b) + det ns (a++y::b) := by
  induction ns generalizing a b with
  | nil => simp only [det, List.length_append, List.length_cons, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte, Int.add_zero]
  | cons n ns ih =>
    let v : Col := fun k => x k+y k
    have e₁ :
        lap a (fun c l => c n * det ns (l++v::b)) =
        lap a (fun c l => c n * det ns (l++x::b)) +
        lap a (fun c l => c n * det ns (l++y::b)) := by
      apply lapAdd
      intro c l
      rw [show det ns (l++v::b) = _ from ih l b,Int.mul_add]
    have e₂ :
        lap b (fun c l => c n * det ns (a++v::l)) =
        lap b (fun c l => c n * det ns (a++x::l)) +
        lap b (fun c l => c n * det ns (a++y::l)) := by
      apply lapAdd
      intro c l
      rw [show det ns (a++v::l) = _ from ih a l,Int.mul_add]
    unfold v at *
    rw [atSlot,atSlot,atSlot,e₁,e₂,Int.add_mul]
    grind only

theorem detScale (ns : List Nat) (a b : List Col) (x : Col) (t : Int) :
    det ns (a++(fun n => t*x n)::b) =
    t*det ns (a++x::b) := by
  induction ns generalizing a b with
  | nil => simp only [det, List.length_append, List.length_cons, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte, Int.mul_zero]
  | cons n ns ih =>
    let v : Col := fun k => t*x k
    have e₁ :
        lap a (fun c l => c n * det ns (l++v::b)) =
        t*lap a (fun c l => c n * det ns (l++x::b)) := by
      apply lapScale
      intro c l
      rw [show det ns (l++v::b) = _ from ih l b,Int.mul_left_comm]
    have e₂ :
        lap b (fun c l => c n * det ns (a++v::l)) =
        t*lap b (fun c l => c n * det ns (a++x::l)) := by
      apply lapScale
      intro c l
      rw [show det ns (a++v::l) = _ from ih a l,Int.mul_left_comm]
    unfold v at *
    rw [atSlot,atSlot,e₁,e₂]
    grind only

theorem detSwap (ns : List Nat) (a b : List Col) (x y : Col) :
    det ns (a++x::y::b) = -det ns (a++y::x::b) := by
  induction ns generalizing a b with
  | nil => simp only [det, List.length_append, List.length_cons, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff, Nat.succ_ne_self, and_false, and_self, ↓reduceIte, Int.neg_zero]
  | cons n ns ih =>
    have e₁ :
        lap a (fun c l => c n * det ns (l++x::y::b)) =
        -lap a (fun c l => c n * det ns (l++y::x::b)) := by
      apply lapNeg
      intro c l
      rw [ih l b,Int.mul_neg]
    have e₂ :
        lap b (fun c l => c n * det ns (a++x::y::l)) =
        -lap b (fun c l => c n * det ns (a++y::x::l)) := by
      apply lapNeg
      intro c l
      rw [ih a l,Int.mul_neg]
    rw [atPair,atPair,e₁,e₂]
    grind only

theorem duplicate (ns : List Nat) (a b c : List Col) (x : Col) :
    det ns (a++x::(b++x::c)) = 0 := by
  induction b generalizing a with
  | nil =>
    have h := detSwap ns a c x x
    rw [List.nil_append]
    omega
  | cons y b ih =>
    rw [List.cons_append,detSwap]
    have z := ih (a++[y])
    simpa only [Int.neg_eq_zero, List.append_assoc, List.cons_append, List.nil_append] using z

theorem dupL (ns : List Nat) (a b : List Col) (x : Col) (h : x ∈ a) :
    det ns (a++x::b) = 0 := by
  obtain ⟨j,k,rfl⟩ := List.append_of_mem h
  rw [List.append_assoc,List.cons_append]
  exact duplicate ns j k b x

theorem dupR (ns : List Nat) (a b : List Col) (x : Col) (h : x ∈ b) :
    det ns (a++x::b) = 0 := by
  obtain ⟨j,k,rfl⟩ := List.append_of_mem h
  exact duplicate ns a j k x

theorem lapBound (B : Nat) (a : List Col) (f : Row)
    (h : ∀ c ∈ a, ∀ l : List Col, l ⊆ a → l.length+1=a.length → (f c l).natAbs ≤ B) :
    (lap a f).natAbs ≤ a.length*B := by
  induction a generalizing f with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [lap,List.length_cons,Nat.succ_mul]
    have u := h x (by simp only [List.mem_cons, true_or]) xs (fun _ b => List.mem_cons_of_mem x b) rfl
    have v := ih (fun b l => f b (x::l)) (by
      intro c hc l hl el
      apply h c (List.mem_cons_of_mem x hc)
      · intro y hy
        rw [List.mem_cons] at hy ⊢
        exact hy.imp_right (fun b => hl b)
      · rw [List.length_cons,List.length_cons,el])
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (by omega)

theorem determinantBound (H : Nat) (ns : List Nat) (cs : List Col)
    (len : cs.length=ns.length)
    (h : ∀ c ∈ cs, ∀ n ∈ ns, (c n).natAbs ≤ H) :
    (det ns cs).natAbs ≤ fact ns.length * H^ns.length := by
  induction ns generalizing cs with
  | nil =>
    cases cs with
    | nil => exact Nat.le_refl _
    | cons x xs => simp only [List.length_cons, List.length_nil, Nat.add_eq_zero_iff,
        List.length_eq_zero_iff, Nat.succ_ne_self, and_false] at len
  | cons n ns ih =>
    let t := H*(fact ns.length*H^ns.length)
    rw [det]
    have z : (lap cs (fun x ys => x n * det ns ys)).natAbs ≤ cs.length*t := by
      apply lapBound
      intro x hx ys hy el
      have b := h x hx n (by simp only [List.mem_cons, true_or])
      have e := ih ys (by rw [len,List.length_cons] at el;omega) (by
        intro c hc i hi
        exact h c (hy hc) i (List.mem_cons_of_mem n hi))
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul b e
    apply Nat.le_trans z
    rw [len,List.length_cons,fact,Nat.pow_succ]
    unfold t
    exact Nat.le_of_eq (by ac_rfl)

end Mirror59.Det

namespace Mirror59.Symbol
open Mirror59.Det Mirror59.Sample

variable {ι : Type} [DecidableEq ι]

abbrev Axes (ι : Type) := List (Nat × ι)

def table (C : Family ι) (s : Axes ι) : List Col :=
  s.map (fun u => C u.1 u.2)

def minor (ns : List Nat) (s : Axes ι) (C : Family ι) : Int := det ns (table C s)

structure Grid (L : Nat) (s : Axes ι) : Prop where
  nd : s.Nodup
  len : s.length = cols L
  mem : ∀ k i, (k,i) ∈ s ↔ k ≤ L

variable {L : Nat} {s : Axes ι} {ns : List Nat}

omit [DecidableEq ι] in
theorem notTwo (a b : Axes ι) (w : Nat × ι) (h : (a++w::b).Nodup) :
    w ∉ a ∧ w ∉ b := by
  obtain ⟨_,x,y⟩ := List.nodup_append.mp h
  exact ⟨fun d => y w d w (by simp only [List.mem_cons, true_or]) rfl,(List.nodup_cons.mp x).1⟩

theorem skip (C : Family ι) (k : Nat) (i : ι) (f : Seq)
    (d : (k,i) ∉ s) : table (put C k i f) s = table C s := by
  apply List.map_congr_left
  intro v h
  exact if_neg (fun b => d (by
    have e : v=(k,i) := Prod.ext b.1 b.2
    exact e ▸ h))

theorem putColumn (C : Family ι) (k : Nat) (i : ι)
    (a b : Axes ι) (nd : (a++(k,i)::b).Nodup)
    (f : Seq) : table (put C k i f) (a++(k,i)::b) = table C a ++ f::table C b := by
  obtain ⟨x,y⟩ := notTwo _ _ _ nd
  unfold table
  rw [List.map_append,List.map_cons]
  change table (put C k i f) a ++ (put C k i f k i)::table (put C k i f) b = _
  rw [skip C _ _ f x,skip C _ _ f y]
  simp only [table, put, and_self, ↓reduceIte]

theorem alternatingMinor (g : Grid L s) (rows : List Nat) :
    Alternates L (minor rows s) := by
  constructor
  · intro C k i f h hk
    obtain ⟨a,b,rfl⟩ := List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd,putColumn _ _ _ _ _ g.nd,putColumn _ _ _ _ _ g.nd]
    exact detAdd _ _ _ _ _
  · intro C k i c f hk
    obtain ⟨a,b,rfl⟩ := List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd, putColumn _ _ _ _ _ g.nd]
    exact detScale _ _ _ _ _
  · intro C k i j v hk hj diff
    obtain ⟨a,b,rfl⟩ := List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd]
    have mem := (g.mem j v).mpr hj
    rw [List.mem_append,List.mem_cons] at mem
    rcases mem with h|e|h
    · exact dupL _ _ _ _ (List.mem_map.mpr ⟨(j,v),h,rfl⟩)
    · cases e
      exact (diff.elim (fun x => x rfl) (fun x => x rfl)).elim
    · exact dupR _ _ _ _ (List.mem_map.mpr ⟨(j,v),h,rfl⟩)

omit [DecidableEq ι] in
theorem boundMinor {d : Nat} (g : Grid L s) (len : ns.length=cols L)
    (rows : ∀ n ∈ ns, n ≤ count L d) :
    MinorBound L d (minor ns s) := by
  intro B H b
  rw [← len]
  apply determinantBound
  · rw [table,List.length_map,g.len,len]
  · intro c hc n hn
    obtain ⟨⟨k,i⟩,mem,rfl⟩ := List.mem_map.mp hc
    exact b k ((g.mem _ _).mp mem) i n (rows n hn)

theorem everyMinor {X : Data ι} {A K d : Nat} (ha : 0 < A) (hd : 0 < d)
    (eqK : K=(2*A)^(2000*d)) (eqL : L=4*d*K)
    (growth : ∀ n i, (X n i).natAbs ≤ A^(n+1))
    (T : ι → Poly ι d) (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (i : ι) (nz : ∀ j, 0 < j → (topPower T j i).val (unit i) ≠ 0)
    (g : Grid L s) (len : ns.length = cols L)
    (rows : ∀ n ∈ ns, n ≤ count L d) :
    det ns (table (raw X) s) = 0 :=
  vanish ha hd eqK eqL growth T h i nz (alternatingMinor g ns) (boundMinor g len rows)

end Mirror59.Symbol

/- Interpolation -/
namespace Mirror59.Symbol
open Mirror59.Det Mirror59.Sample

variable {ι : Type} {X : Data ι} {k N L : Nat} {i : ι}

/-- Relation with one explicit nonzero leading coefficient.
    Other admits only lower degree terms and same degree on
    other coordinates with integer coefficients. -/
def BinomialRelation (X : Data ι) (L N : Nat) : Prop :=
  ∃ (k : Nat) (i : ι) (c : Int) (z : Seq), k ≤ L ∧ c ≠ 0 ∧ Other X k i z ∧
    ∀ n : Nat, n ≤ N → c * raw X k i n = z n

def desc : Axes ι → Prop
  | [] => True
  | (k,_)::t => (∀ v ∈ t, v.1 ≤ k) ∧ desc t

theorem linearLap (a : List Col) (coef : Col → List Col → Int)
    (h : ∀ c ∈ a, Other X k i c) :
    Other X k i (fun n => lap a (fun c t => c n * coef c t)) := by
  induction a generalizing coef with
  | nil => exact .low .zero
  | cons c a ih =>
    have x := h c (by simp only [List.mem_cons, true_or])
    have y := ih (fun d s => coef d (c::s)) (fun d hd => h d (List.mem_cons_of_mem _ hd))
    apply (Other.plus (Other.scale (coef c a) x) (Other.scale (-1) y)).change
    intro n
    rw [lap, Int.mul_comm (coef c a),Int.neg_one_mul,Int.sub_eq_add_neg]

theorem extract (s : Axes ι) (descend : desc s) (nd : s.Nodup)
    (size : ∀ v ∈ s, v.1 ≤ L)
    (all : ∀ ns : List Nat, ns.length = s.length → (∀ n ∈ ns, n ≤ N) →
      det ns (table (raw X) s) = 0) : BinomialRelation X L N := by
  induction s with
  | nil =>
    have b := all [] rfl (by simp only [List.not_mem_nil, false_implies, implies_true])
    have z : (1 : Int) = 0 := b
    omega
  | cons v tail ih =>
    obtain ⟨k,i⟩ := v
    obtain ⟨nx,ndt⟩ := List.nodup_cons.mp nd
    obtain ⟨le,dt⟩ := descend
    by_cases z : ∃ ns : List Nat, ns.length=tail.length ∧
      (∀ n ∈ ns, n ≤ N) ∧ det ns (table (raw X) tail) ≠ 0
    · obtain ⟨ns,len,rows,nonzero⟩ := z
      let cs := table (raw X) tail
      let u := raw X k i
      let t : Seq := fun n => lap cs (fun c l => c n * det ns (u::l))
      refine ⟨k,i,det ns cs,t,size (k,i) (by simp only [List.mem_cons, true_or]),nonzero,?_,?_⟩
      · apply linearLap cs (fun _ l => det ns (u::l))
        intro c hc
        obtain ⟨⟨b,w⟩,hb,rfl⟩ := List.mem_map.mp hc
        have f : b ≤ k := le (b,w) hb
        by_cases g : b = k
        · subst b
          have ne : w ≠ i := by intro e;subst w;exact nx hb
          exact .same w ne
        · exact .low (.gen w (by omega))
      · intro n hn
        have e := all (n::ns) (by simp only [List.length_cons, len]) (by
          intro v hv
          rcases List.mem_cons.mp hv with j|j
          · exact j ▸ hn
          · exact rows v j)
        change u n * det ns cs - t n = 0 at e
        rw [Int.mul_comm]
        exact Int.sub_eq_zero.mp e
    · apply ih dt ndt (fun j hj => size j (List.mem_cons_of_mem _ hj))
      intro ns len rows
      by_cases f : det ns (table (raw X) tail) = 0
      · exact f
      exact (z ⟨ns,len,rows,f⟩).elim

def grid4 : Nat → Axes (Fin 4)
  | 0 => []
  | n+1 => (n,0)::(n,1)::(n,2)::(n,3)::grid4 n

theorem memGrid (n k : Nat) (i : Fin 4) : (k,i) ∈ grid4 n ↔ k < n := by
  induction n with
  | zero => simp only [grid4, List.not_mem_nil, Nat.not_lt_zero]
  | succ n ih =>
    simp only [grid4,List.mem_cons,Prod.mk.injEq,ih]
    omega

theorem ndGrid (n : Nat) : (grid4 n).Nodup := by
  induction n with
  | zero => simp only [grid4, List.nodup_nil]
  | succ n ih =>
    simp only [grid4, Fin.isValue, List.nodup_cons, List.mem_cons, Prod.mk.injEq, Fin.zero_eq_one_iff,
        Nat.reduceEqDiff, and_false, Fin.reduceEq, memGrid, Nat.lt_irrefl, or_self, not_false_eq_true, ih,
        and_self]

theorem descGrid (n : Nat) : desc (grid4 n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    have le (v : Nat × Fin 4) (hv : v ∈ grid4 n) : v.1 ≤ n :=
      Nat.le_of_lt ((memGrid n _ _).mp hv)
    simp only [grid4,desc,List.forall_mem_cons,Nat.le_refl,true_and]
    exact ⟨le,le,le,le,ih⟩

theorem width (n : Nat) : (grid4 n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid4,List.length_cons,ih]
    omega

theorem concreteGrid (L : Nat) : Grid L (grid4 (L+1)) := by
  exact ⟨ndGrid _,width _,fun k i => (memGrid _ _ _).trans (by omega)⟩

theorem interpolate {X : Data (Fin 4)} {A d : Nat} (ha : 0 < A) (hd : 0 < d)
    (growth : ∀ n i, (X n i).natAbs ≤ A^(n+1))
    (T : Fin 4 → Poly (Fin 4) d) (h : ∀ n i, X (n+1) i = (T i).val n (X n))
    (i : Fin 4) (nz : ∀ j, 0 < j → (topPower T j i).val (unit i) ≠ 0) :
    ∃ L, BinomialRelation X L (4*L+6*d+3) := by
  let K := (2*A)^(2000*d)
  let L := 4*d*K
  have g := concreteGrid L
  refine ⟨L,extract (grid4 (L+1)) (descGrid _) g.nd ?_ ?_⟩
  · intro v hv
    exact (g.mem _ _).mp hv
  · intro ns len rows
    exact everyMinor ha hd (K:=K) rfl rfl growth T h i nz g (len.trans g.len) rows

end Mirror59.Symbol

/- Top -/
namespace Mirror59.Pencil

abbrev Seq := Nat → Int

/-- Degree at most d, with stated coefficient at d, in Horner form. -/
inductive Deg : Seq → Nat → Int → Prop
  | const (a : Int) : Deg (fun _ => a) 0 a
  | step {f : Seq} {d : Nat} {a : Int} (b : Int) :
      Deg f d a → Deg (fun n => b + n * f n) (d+1) a

namespace Deg

variable {f g : Seq} {d m : Nat} {a b : Int}

theorem atZero (hf : Deg f 0 a) (n : Nat) : f n = a := by
  cases hf
  rfl

theorem extend (hf : Deg f d a) : Deg f (d+1) 0 := by
  induction hf with
  | const a =>
    have t := step a (const 0)
    simpa only [Int.mul_zero,Int.add_zero] using t
  | step b _ ih => exact step b ih

theorem add (hf : Deg f d a) (hg : Deg g d b) :
    Deg (fun n => f n + g n) d (a+b) := by
  induction hf generalizing g b with
  | const a =>
    cases hg
    exact const _
  | step c _ ih =>
    cases hg with
    | step e h =>
      apply Eq.mp _ (step (c+e) (ih h))
      congr 1
      funext n
      simp only [Int.mul_add]
      omega

theorem scale (c : Int) (hf : Deg f d a) :
    Deg (fun n => c * f n) d (c*a) := by
  induction hf with
  | const a => exact const _
  | step b _ ih =>
    apply Eq.mp _ (step (c*b) ih)
    congr 1
    funext n
    rw [Int.mul_add]
    ac_rfl

theorem shift (hf : Deg f d a) : Deg (fun n => f (n+1)) d a := by
  induction hf with
  | const a => exact const _
  | step b _ ih =>
    have aux := (step b ih).add ih.extend
    simp only [Int.add_zero] at aux
    simpa only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_assoc] using aux

theorem mul (hf : Deg f d a) (hg : Deg g m b) :
    Deg (fun n => f n * g n) (d+m) (a*b) := by
  induction hf with
  | const a =>
    rw [Nat.zero_add]
    exact hg.scale a
  | @step f d a c _ ih =>
    have force : ∀ r, Deg (fun n => c * g n) (r+m+1) 0 := by
      intro r
      induction r with
      | zero => rw [Nat.zero_add]; exact (hg.scale c).extend
      | succ r h =>
        rw [Nat.succ_add]
        exact h.extend
    have aux := (force d).add (step 0 ih)
    simp only [Int.zero_add] at aux
    rw [Nat.succ_add]
    simpa only [Int.add_mul, Int.mul_assoc] using aux

theorem sub (hf : Deg f d a) (hg : Deg g d b) :
    Deg (fun n => f n - g n) d (a-b) := by
  simpa only [Int.sub_eq_add_neg,Int.neg_one_mul] using hf.add (hg.scale (-1))

theorem bounded (hf : Deg f d a) (hd : 0 < d) (B : Nat)
    (ub : ∀ n, (f n).natAbs ≤ B) : a=0 := by
  suffices aux : ∀ {g : Seq} {k : Nat} {u : Int}, Deg g k u →
      ∀ N, (∀ n ≥ N, g n = 0) → u = 0 by
    cases hf with
    | const => omega
    | @step g k c e p =>
      apply aux p (B+e.natAbs+1)
      intro n hn
      have hb := ub n
      change (e+(n:Int)*g n).natAbs ≤ B at hb
      apply Classical.byContradiction
      intro h
      have h1 := Int.natAbs_pos.mpr h
      have h2 := Nat.mul_le_mul_left n h1
      rw [Nat.mul_one] at h2
      have h3 : ((n : Int)*g n).natAbs = n*(g n).natAbs := by
        rw [Int.natAbs_mul,Int.natAbs_natCast]
      omega
  intro g k u h
  induction h with
  | const a => intro N hg;exact hg N (Nat.le_refl N)
  | @step g k c e p ih =>
    intro N hg
    apply ih (N+e.natAbs+1)
    intro n hn
    have hb := hg n (by omega)
    change e+(n:Int)*g n=0 at hb
    apply Classical.byContradiction
    intro h
    have h1 := Int.natAbs_pos.mpr h
    have h2 := Nat.mul_le_mul_left n h1
    rw [Nat.mul_one] at h2
    have h3 : ((n : Int)*g n).natAbs = n*(g n).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
    omega

theorem same (hf : Deg f d a) (hg : Deg g d b) (eq : ∀ n, f n = g n) : a=b := by
  cases d with
  | zero => exact ((hf.atZero 0).symm.trans (eq 0)).trans (hg.atZero 0)
  | succ d =>
    have h := (hf.sub hg).bounded (by omega) 0 (fun n => by rw [eq,Int.sub_self];exact Nat.le_refl 0)
    omega

end Deg


end Mirror59.Pencil

namespace Mirror59.Pencil

structure M where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (X Y : M) : M :=
  ⟨X.a*Y.a + X.b*Y.c, X.a*Y.b+X.b*Y.d, X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def scale (u : Int) (X : M) : M := ⟨u*X.a,u*X.b,u*X.c,u*X.d⟩
def det (X : M) : Int := X.a*X.d-X.b*X.c
def tr (X : M) : Int := X.a+X.d
def diag (x y : Int) : M := ⟨x,0,0,y⟩
def nz (X : M) : Prop := X.a ≠ 0 ∨ X.b ≠ 0 ∨ X.c ≠ 0 ∨ X.d ≠ 0

theorem ext {X Y : M} (a : X.a=Y.a) (b : X.b=Y.b) (c : X.c=Y.c) (d : X.d=Y.d) :
    X=Y := by
  cases X;cases Y;simp_all only

theorem detMul (X Y : M) : det (mul X Y)=det X * det Y := by
  simp only [det,mul];grind only

theorem cancelScale {X Y : M} {u : Int} (hu : u ≠ 0)
    (h : scale u X = scale u Y) : X=Y := by
  have ha := congrArg M.a h
  have hb := congrArg M.b h
  have hc := congrArg M.c h
  have hd := congrArg M.d h
  simp only [scale] at ha hb hc hd
  exact ext (Int.eq_of_mul_eq_mul_left hu ha) (Int.eq_of_mul_eq_mul_left hu hb)
    (Int.eq_of_mul_eq_mul_left hu hc) (Int.eq_of_mul_eq_mul_left hu hd)

structure Lead (B : Nat → M) (d : Nat) (A : M) : Prop where
  a : Deg (fun n => (B n).a) d A.a
  b : Deg (fun n => (B n).b) d A.b
  c : Deg (fun n => (B n).c) d A.c
  dd : Deg (fun n => (B n).d) d A.d

namespace Lead

variable {B P : Nat → M} {d l : Nat} {A X : M}

theorem same (f : Lead B d A) (g : Lead P d X) (h : ∀ n, B n=P n) : A=X :=
  ext (f.a.same g.a (fun n => congrArg M.a (h n))) (f.b.same g.b (fun n => congrArg M.b (h n)))
    (f.c.same g.c (fun n => congrArg M.c (h n))) (f.dd.same g.dd (fun n => congrArg M.d (h n)))

theorem shift (f : Lead B d A) : Lead (fun n => B (n+1)) d A :=
  ⟨f.a.shift,f.b.shift,f.c.shift,f.dd.shift⟩

theorem prod (f : Lead B d A) (g : Lead P l X) :
    Lead (fun n => mul (B n) (P n)) (d+l) (mul A X) :=
  ⟨(f.a.mul g.a).add (f.b.mul g.c), (f.a.mul g.b).add (f.b.mul g.dd),
   (f.c.mul g.a).add (f.dd.mul g.c), (f.c.mul g.b).add (f.dd.mul g.dd)⟩

theorem scalar (u : Int) (f : Lead B d A) :
    Lead (fun n => scale u (B n)) d (scale u A) :=
  ⟨f.a.scale u,f.b.scale u,f.c.scale u,f.dd.scale u⟩

theorem degreeDet (f : Lead B d A) : Deg (fun n => det (B n)) (d+d) (det A) :=
  (f.a.mul f.dd).sub (f.b.mul f.c)

theorem zeroTrace (f : Lead B d A) (t : ∀ n, tr (B n) = 0) : tr A=0 := by
  have u := f.a.add f.dd
  cases d with
  | zero => exact (u.atZero 0).symm.trans (t 0)
  | succ d =>
    apply u.bounded (by omega) 0
    intro n
    change (tr (B n)).natAbs ≤ 0
    rw [t]; exact Nat.le_refl _

theorem atZero (f : Lead B 0 A) (n : Nat) : B n=A :=
  ext (f.a.atZero n) (f.b.atZero n) (f.c.atZero n) (f.dd.atZero n)

end Lead

end Mirror59.Pencil

namespace Mirror59.Pencil

theorem topComparison {X : M} {u v t : Int}
    (un : u ≠ 0) (vn : v ≠ 0) (tn : t ≠ 0) (xn : nz X) (zt : tr X = 0)
    (H : scale v (mul (diag t 0) X) = scale u (mul X (diag t 0))) :
    u=v ∧ ∃ x : Int, x ≠ 0 ∧ X = diag x (-x) := by
  have ha := congrArg M.a H
  have hb := congrArg M.b H
  have hc := congrArg M.c H
  simp only [scale,mul,diag,Int.mul_zero,Int.zero_mul,Int.add_zero] at ha hb hc
  have b0 : X.b = 0 := by
    apply Classical.byContradiction
    intro h
    exact Int.mul_ne_zero vn (Int.mul_ne_zero tn h) hb
  have c0 : X.c = 0 := by
    apply Classical.byContradiction
    intro h
    exact Int.mul_ne_zero un (Int.mul_ne_zero h tn) hc.symm
  have d0 : X.d = -X.a := by unfold tr at zt;omega
  have a0 : X.a ≠ 0 := by unfold nz at xn;omega
  rw [Int.mul_comm X.a t] at ha
  exact ⟨(Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero tn a0) ha).symm, X.a, a0, ext rfl b0 c0 d0⟩

theorem commuteDiag {A : M} {x : Int} (hx : x ≠ 0)
    (h : mul A (diag x (-x)) = mul (diag x (-x)) A) :
    A.b = 0 ∧ A.c = 0 := by
  have b := congrArg M.b h
  have c := congrArg M.c h
  simp only [mul,diag,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,
    Int.mul_neg, Int.neg_mul] at b c
  rw [Int.mul_comm x] at b c
  constructor
  · apply Classical.byContradiction
    intro a
    exact Int.mul_ne_zero a hx (by omega)
  · apply Classical.byContradiction
    intro a
    exact Int.mul_ne_zero a hx (by omega)

/-- A polynomial block of positive degree, with nonzero constant determinant
and leading matrix diag(t,0), cannot transport a nonzero traceless polynomial
matrix up to a fixed rational scalar. Here the fraction is u/v. -/
theorem noDiag {B P : Nat → M} {d l : Nat} {X : M} {t b u v : Int}
    (hd : 0 < d) (tn : t ≠ 0) (bn : b ≠ 0) (un : u ≠ 0) (vn : v ≠ 0)
    (f : Lead B d (diag t 0)) (g : Lead P l X) (xn : nz X)
    (db : ∀ n, det (B n) = b) (tp : ∀ n, tr (P n) = 0)
    (e : ∀ n, scale v (mul (B n) (P (n+1))) = scale u (mul (P n) (B n))) :
    False := by
  have s := (f.prod g.shift).scalar v
  have r := (g.prod f).scalar u
  rw [Nat.add_comm l d] at r
  obtain ⟨uv,x,hx,rfl⟩ := topComparison un vn tn xn (g.zeroTrace tp) (s.same r e)
  subst u
  have cc (n : Nat) : mul (B n) (P (n+1)) = mul (P n) (B n) := cancelScale vn (e n)
  have de (n : Nat) : det (P n) = det (P 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := congrArg det (cc n)
      rw [detMul,detMul,db,Int.mul_comm (det (P n))] at h
      exact (Int.eq_of_mul_eq_mul_left bn h).trans ih
  have zero : l = 0 := by
    by_cases hl : l = 0
    · exact hl
    have z := g.degreeDet.bounded (by omega) (det (P 0)).natAbs (fun n => by
      change (det (P n)).natAbs ≤ _
      rw [de] <;> exact Nat.le_refl _)
    simp only [det,diag,Int.zero_mul,Int.sub_zero] at z
    exact False.elim (Int.mul_ne_zero hx (by omega) z)
  subst l
  apply tn
  apply f.a.bounded hd b.natAbs
  intro n
  have h := cc n
  rw [g.atZero,g.atZero] at h
  obtain ⟨bo,co⟩ := commuteDiag hx h
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr bn)
  have dd := db n
  unfold det at dd
  rw [bo,Int.zero_mul,Int.sub_zero] at dd
  exact ⟨(B n).d.natAbs,by rw [← dd,Int.natAbs_mul]⟩

end Mirror59.Pencil

/- NoTransport -/
namespace Mirror59.Pencil

def adj (X : M) : M := ⟨X.d,-X.b,-X.c,X.a⟩

def wrap (U X : M) : M := mul (mul (adj U) X) U

theorem detAdj (X : M) : det (adj X) = det X := by
  simp only [det,adj];grind only

theorem wrapDet (U X : M) : det (wrap U X) = det U * det X * det U := by
  rw [wrap,detMul,detMul,detAdj]

theorem wrapTr (U X : M) : tr (wrap U X) = det U * tr X := by
  simp only [wrap,adj,tr,det,mul];grind only

theorem mulAssoc (X Y Z : M) : mul (mul X Y) Z = mul X (mul Y Z) := by
  apply ext <;> simp only [mul] <;> grind only

theorem mulAdj (U : M) : mul U (adj U) = diag (det U) (det U) := by
  apply ext <;> simp only [mul,adj,diag,det] <;> grind only

theorem adjAdj (U : M) : adj (adj U) = U := by simp only [adj, Int.neg_neg]

theorem mulScale (u : Int) (X Y : M) : mul X (scale u Y) = scale u (mul X Y) := by
  apply ext <;> simp only [mul,scale] <;> grind only

theorem scaleMul (u : Int) (X Y : M) : mul (scale u X) Y = scale u (mul X Y) := by
  apply ext <;> simp only [mul,scale] <;> grind only

theorem mulByDiag (u : Int) (X : M) : mul X (diag u u) = scale u X := by
  apply ext <;> simp only [mul,diag,scale] <;> grind only

theorem diagByMul (u : Int) (X : M) : mul (diag u u) X = scale u X := by
  apply ext <;> simp only [mul,diag,scale] <;> grind only

theorem wrapScale (u : Int) (U X : M) : wrap U (scale u X) = scale u (wrap U X) := by
  rw [wrap,mulScale,scaleMul,wrap]

theorem wrapMul (U X Y : M) :
    mul (wrap U X) (wrap U Y) = scale (det U) (wrap U (mul X Y)) := by
  simp only [wrap]
  rw [← mulAssoc,← mulAssoc,mulAssoc (mul (adj U) X) U (adj U),
    mulAdj,mulByDiag,scaleMul,scaleMul,mulAssoc (adj U) X Y]

theorem wrapAdj (U X : M) :
    wrap (adj U) (wrap U X) = scale (det U) (scale (det U) X) := by
  simp only [wrap,adjAdj]
  rw [← mulAssoc,← mulAssoc,mulAdj,diagByMul,mulAssoc,mulAdj,mulByDiag]

theorem wrapNZ (U X : M) (h : det U ≠ 0) (n : nz X) : nz (wrap U X) := by
  apply Classical.byContradiction
  intro ng
  have z : wrap U X = diag 0 0 := by
    unfold nz at ng
    apply ext <;> simp only [diag] <;> omega
  have hz := wrapAdj U X
  rw [z] at hz
  have hh : wrap (adj U) (diag 0 0) = diag 0 0 := by simp only [wrap, mul, diag, Int.mul_zero,
      Int.add_zero, Int.zero_mul]
  rw [hh] at hz
  have g : scale (det U) (scale (det U) (diag 0 0)) = scale (det U) (scale (det U) X) := by
    simpa only [scale,diag,Int.mul_zero] using hz
  have e := cancelScale h (cancelScale h g)
  rw [← e] at n
  simp only [nz, diag, ne_eq, not_true_eq_false, or_self] at n

theorem Lead.wrapped {D : Nat → M} {d : Nat} {A : M} (U : M) (f : Lead D d A) :
    Lead (fun n => wrap U (D n)) d (wrap U A) := by
  have c (V : M) : Lead (fun _ => V) 0 V :=
    ⟨Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  have p := ((c (adj U)).prod f).prod (c U)
  rw [Nat.zero_add,Nat.add_zero] at p
  exact p

end Mirror59.Pencil

namespace Mirror59.Pencil

/-- An integer eigenbasis for the leading 2 by 2 matrix when the upper
left coefficient and the trace are nonzero. -/
def basis (A : M) : M := ⟨A.a,-A.b,A.c,A.a⟩

theorem detBasis (A : M) (h : det A = 0) :
    det (basis A) = A.a * tr A := by
  simp only [det,tr,basis] at *
  grind only

theorem exposes (A : M) (h : det A = 0) :
    wrap (basis A) A = diag (det (basis A) * tr A) 0 := by
  unfold det at h
  apply ext <;> simp only [det,basis,wrap,adj,mul,tr,diag] <;> grind only

/-- Universal algebraic no-transport assertion. In the rational polynomial
case clear the fixed denominators of B and P separately; this has no effect
on the equation. The indices here are arbitrary natural evaluation points. -/
theorem noTransport {B P : Nat → M} {d l : Nat} {X A : M} {b u v : Int}
    (hd : 0 < d) (an : A.a ≠ 0) (tn : tr A ≠ 0) (bn : b ≠ 0) (un : u ≠ 0) (vn : v ≠ 0)
    (f : Lead B d A) (g : Lead P l X) (xn : nz X)
    (db : ∀ n, det (B n) = b) (tp : ∀ n, tr (P n) = 0)
    (e : ∀ n, scale v (mul (B n) (P (n+1))) = scale u (mul (P n) (B n))) :
    False := by
  have ad := f.degreeDet.bounded (by omega) b.natAbs (fun n => by
    change (det (B n)).natAbs ≤ _
    rw [db] <;> exact Nat.le_refl _)
  let U := basis A
  have du : det U ≠ 0 := by
    rw [show U=basis A from rfl,detBasis _ ad]
    exact Int.mul_ne_zero an tn
  have p := f.wrapped (basis A)
  rw [exposes _ ad] at p
  refine noDiag hd (Int.mul_ne_zero du tn)
    (Int.mul_ne_zero (Int.mul_ne_zero du bn) du) un vn p (g.wrapped U) (wrapNZ U X du xn) ?_ ?_ ?_
  · intro n
    change det (wrap U (B n)) = _
    rw [wrapDet,db]
  · intro n
    change tr (wrap U (P n)) = _
    rw [wrapTr,tp,Int.mul_zero]
  · intro n
    change scale v (mul (wrap U (B n)) (wrap U (P (n+1)))) =
      scale u (mul (wrap U (P n)) (wrap U (B n)))
    rw [wrapMul,wrapMul,← wrapScale,← wrapScale,← wrapScale,← wrapScale]
    have eq (r s : Int) (W : M) : scale r (scale s W) = scale s (scale r W) := by
      apply ext <;> simp only [scale] <;> ac_rfl
    rw [eq,eq u,e]


end Mirror59.Pencil

/- Alternating -/
namespace Mirror59.Pencil

def neg (X : M) : M := ⟨-X.a,-X.b,-X.c,-X.d⟩
def add (X Y : M) : M := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.d+Y.d⟩
def lin (a b : Int) (X Y : M) : M := add (scale a X) (scale b Y)
def leftU (X Y : M) : M := add (mul X (adj Y)) (neg (mul Y (adj X)))
def rightV (X Y : M) : M := add (mul (adj Y) X) (neg (mul (adj X) Y))
def indep (X Y : M) : Prop :=
  X.a*Y.b ≠ X.b*Y.a ∨ X.a*Y.c ≠ X.c*Y.a ∨ X.a*Y.d ≠ X.d*Y.a ∨
  X.b*Y.c ≠ X.c*Y.b ∨ X.b*Y.d ≠ X.d*Y.b ∨ X.c*Y.d ≠ X.d*Y.c

theorem traceless (X Y : M) : tr (leftU X Y)=0 ∧ tr (rightV X Y)=0 := by
  simp only [tr,leftU,rightV,add,neg,mul,adj]
  constructor <;> grind only

theorem detects {X Y : M} (h : indep X Y) : nz (leftU X Y) ∨ nz (rightV X Y) := by
  apply Classical.byContradiction
  intro e
  simp only [nz,leftU,rightV,add,neg,mul,adj] at e
  unfold indep at h
  grind only

theorem uAlternating (a b c d : Int) (X Y : M) :
    leftU (lin a b X Y) (lin c d X Y) = scale (a*d-b*c) (leftU X Y) := by
  apply ext <;> simp only [leftU,lin,scale,add,neg,mul,adj] <;> grind only

theorem vAlternating (a b c d : Int) (X Y : M) :
    rightV (lin a b X Y) (lin c d X Y) = scale (a*d-b*c) (rightV X Y) := by
  apply ext <;> simp only [rightV,lin,scale,add,neg,mul,adj] <;> grind only

theorem uLeft (B X Y : M) :
    mul (leftU (mul B X) (mul B Y)) B = scale (det B) (mul B (leftU X Y)) := by
  apply ext <;> simp only [leftU,det,scale,add,neg,mul,adj] <;> grind only

theorem uRight (C X Y : M) :
    leftU (mul X C) (mul Y C) = scale (det C) (leftU X Y) := by
  apply ext <;> simp only [leftU,det,scale,add,neg,mul,adj] <;> grind only

theorem vLeft (B X Y : M) :
    rightV (mul B X) (mul B Y) = scale (det B) (rightV X Y) := by
  apply ext <;> simp only [rightV,det,scale,add,neg,mul,adj] <;> grind only

theorem vRight (C X Y : M) :
    mul C (rightV (mul X C) (mul Y C)) = scale (det C) (mul (rightV X Y) C) := by
  apply ext <;> simp only [rightV,det,scale,add,neg,mul,adj] <;> grind only

end Mirror59.Pencil

namespace Mirror59.Pencil

theorem scaleScale (a b : Int) (X : M) :
    scale a (scale b X) = scale (a*b) X := by
  apply ext <;> simp only [scale,Int.mul_assoc]

theorem bothTransfers (B C X Y S T : M) (a b c d r : Int)
    (h : scale r (mul B S) = lin a b (mul X C) (mul Y C))
    (k : scale r (mul B T) = lin c d (mul X C) (mul Y C)) :
    scale ((r*r)*det B) (mul B (leftU S T)) =
      scale ((a*d-b*c)*det C) (mul (leftU X Y) B) ∧
    scale ((r*r)*det B) (mul C (rightV S T)) =
      scale ((a*d-b*c)*det C) (mul (rightV X Y) C) := by
  have lead : ∀ X Y, lin r 0 X Y = scale r X := by
    intro X Y
    simp only [lin, add, scale, Int.zero_mul, Int.add_zero]
  have tail : ∀ X Y, lin 0 r X Y = scale r Y := by
    intro X Y
    simp only [lin, add, scale, Int.zero_mul, Int.zero_add]
  have x := uAlternating r 0 0 r (mul B S) (mul B T)
  have y := vAlternating r 0 0 r (mul B S) (mul B T)
  rw [lead,tail,h,k,uAlternating,Int.zero_mul,Int.sub_zero] at x
  rw [lead,tail,h,k,vAlternating,Int.zero_mul,Int.sub_zero] at y
  constructor
  · have e := congrArg (fun z => mul z B) x.symm
    change mul (scale (r*r) (leftU (mul B S) (mul B T))) B =
      mul (scale (a*d-b*c) (leftU (mul X C) (mul Y C))) B at e
    rw [scaleMul,scaleMul,uLeft,uRight,scaleMul,scaleScale,scaleScale] at e
    exact e
  · have e := congrArg (fun z => mul C z) y.symm
    change mul C (scale (r*r) (rightV (mul B S) (mul B T))) =
      mul C (scale (a*d-b*c) (rightV (mul X C) (mul Y C))) at e
    rw [mulScale,mulScale,vLeft,mulScale,vRight,scaleScale,scaleScale] at e
    exact e


end Mirror59.Pencil

namespace Mirror59.Pencil

def nil (x y : Int) : M := ⟨-(x*y),x*x, -(y*y),y*x⟩

theorem nilTrace (x y : Int) : tr (nil x y) = 0 := by
  simp only [nil,tr,Int.mul_comm y x];omega

theorem nilNZ (x y : Int) (h : x ≠ 0 ∨ y ≠ 0) : nz (nil x y) := by
  unfold nz
  rcases h with h|h
  · exact Or.inr (Or.inl (Int.mul_ne_zero h h))
  · exact Or.inr (Or.inr (Or.inl (fun e => Int.mul_ne_zero h h (by
      change -(y*y)=0 at e;omega))))

theorem nilScale (r x y : Int) :
    nil (r*x) (r*y) = scale (r*r) (nil x y) := by
  apply ext <;> simp only [nil,scale] <;> grind only

theorem nilTransfer (B : M) (x y : Int) :
    mul (nil (B.a*x+B.b*y) (B.c*x+B.d*y)) B = scale (det B) (mul B (nil x y)) := by
  apply ext <;> simp only [nil,scale,mul,det] <;> grind only

theorem nilCleared (B : M) (x y s t r k : Int)
    (h : r*(B.a*s+B.b*t)=k*x) (g : r*(B.c*s+B.d*t)=k*y) :
    scale ((r*r)*det B) (mul B (nil s t)) = scale (k*k) (mul (nil x y) B) := by
  have w := nilScale r (B.a*s+B.b*t) (B.c*s+B.d*t)
  rw [h,g,nilScale] at w
  have z := congrArg (fun q => mul q B) w.symm
  change mul (scale (r*r) (nil (B.a*s+B.b*t) (B.c*s+B.d*t))) B =
    mul (scale (k*k) (nil x y)) B at z
  rw [scaleMul,scaleMul,nilTransfer,scaleScale] at z
  exact z


end Mirror59.Pencil

/- Gauge -/
namespace Mirror59.Pencil.Gauge

def digit (a q t : Nat) : M := ⟨↑((2*t+1)*a),(q : Int),(q : Int),0⟩

def chain (a q t : Nat) : Nat → M
  | 0 => diag 1 1
  | k+1 => mul (chain a q t k) (digit a q (t+k))

theorem join (a q t n k : Nat) :
    chain a q t (n+k) = mul (chain a q t n) (chain a q (t+n) k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,chain,mulByDiag]
    simp only [scale, Int.one_mul]
  | succ k ih =>
    rw [Nat.add_succ,chain,ih,chain,mulAssoc,Nat.add_assoc]

theorem sums (a q n : Nat) :
    (chain a q 0 n).a+(chain a q 0 n).c = ((row a q n).1 : Int) ∧
    (chain a q 0 n).b+(chain a q 0 n).d = ((row a q n).2 : Int) := by
  induction n with
  | zero => simp only [chain, diag, Int.add_zero, row, Int.cast_ofNat_Int, Int.zero_add, and_self]
  | succ n ih =>
    rw [chain,Nat.zero_add,row]
    simp only [mul,digit,advance,Int.natCast_add,Int.natCast_mul,Int.mul_zero,Int.add_zero]
    rw [← ih.1,← ih.2]
    constructor <;> grind only

/-- If B σX = ε X C after removing q^d from the d-digit block,
clear one fixed denominator in X and absorb the sign ε into W.
Only d > 0 and det(X 0) ≠ 0 are required for the transfer below. -/
def Exists (a q d : Nat) : Prop :=
  ∃ X W : Nat → M, det (X 0) ≠ 0 ∧ ∀ n,
    mul (X n) (chain a q (d*n) d) =
      scale ((q : Int)^d) (mul (W n) (X (n+1)))

theorem block {a q d : Nat} {X W : Nat → M}
    (e : ∀ n, mul (X n) (chain a q (d*n) d) =
      scale ((q : Int)^d) (mul (W n) (X (n+1)))) (n : Nat) :
    ∃ Y, mul (X 0) (chain a q 0 (d*n)) =
      scale ((q : Int)^(d*n)) (mul Y (X n)) := by
  induction n with
  | zero =>
    refine ⟨diag 1 1,?_⟩
    rw [Nat.mul_zero,chain,mulByDiag,diagByMul,Int.pow_zero]
    simp only [scale, Int.one_mul]
  | succ n ih =>
    obtain ⟨Y,t⟩ := ih
    refine ⟨mul Y (W n),?_⟩
    rw [Nat.mul_succ,join,Nat.zero_add,← mulAssoc,t,scaleMul,mulAssoc,e,
      mulScale,← mulAssoc,Int.pow_add]
    apply ext <;> simp only [scale,Int.mul_assoc]

theorem prefixBlock {a q d : Nat} {X W : Nat → M}
    (e : ∀ n, mul (X n) (chain a q (d*n) d) =
      scale ((q : Int)^d) (mul (W n) (X (n+1)))) (n k : Nat) :
    ∃ Z, scale (det (X 0)) (chain a q 0 (d*n+k)) =
      scale ((q : Int)^(d*n)) Z := by
  obtain ⟨Y,t⟩ := block e n
  refine ⟨mul (mul (adj (X 0)) (mul Y (X n))) (chain a q (d*n) k),?_⟩
  have h := congrArg (fun A => mul (adj (X 0)) A) t
  change mul (adj (X 0)) (mul (X 0) (chain a q 0 (d*n))) =
    mul (adj (X 0)) (scale ((q : Int)^(d*n)) (mul Y (X n))) at h
  have back := mulAdj (adj (X 0))
  rw [adjAdj,detAdj] at back
  rw [← mulAssoc,back,diagByMul,mulScale] at h
  rw [join,Nat.zero_add,← scaleMul,h,scaleMul]

theorem bounded {a q d : Nat} (hq : 0 < q) (hd : 0 < d) (g : Exists a q d) :
    ∃ D : Nat, 0 < D ∧ ∀ n, q^n ∣ D * (row a q n).1 := by
  obtain ⟨X,W,h,e⟩ := g
  refine ⟨q^d * (det (X 0)).natAbs,Nat.mul_pos (Nat.pow_pos hq) (Int.natAbs_pos.mpr h),?_⟩
  intro n
  let j := n/d
  let k := n%d
  have h0 : d*j+k=n := by
    rw [Nat.add_comm];exact Nat.mod_add_div _ _
  have hk : k < d := Nat.mod_lt _ hd
  obtain ⟨Z,z⟩ := prefixBlock e j k
  rw [h0] at z
  have t := congrArg (fun A => A.a+A.c) z
  simp only [scale] at t
  rw [← Int.mul_add,← Int.mul_add,(sums a q n).1] at t
  have r := congrArg Int.natAbs t
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Int.natCast_pow,Int.natAbs_natCast] at r
  apply Nat.dvd_trans (Nat.pow_dvd_pow q (show n ≤ d+d*j by omega))
  refine ⟨(Z.a+Z.c).natAbs,?_⟩
  rw [Nat.mul_assoc,r,Nat.pow_add,Nat.mul_assoc]

theorem integral {a q d : Nat} (hq : 0 < q) (ha : Nat.Coprime a q)
    (hd : 0 < d) (g : Exists a q d) : q=1 := by
  obtain ⟨D,hD,t⟩ := bounded hq hd g
  exact rigidity (B:=D) hq ha (fun n => ⟨D,hD,Nat.le_refl D,t n⟩)

end Mirror59.Pencil.Gauge

/- Polynomial -/
namespace Mirror59.Pencil

def Poly (f : Seq) := ∃ d a, Deg f d a
def Exact (f : Seq) (d : Nat) := ∃ a, a ≠ 0 ∧ Deg f d a
def NZ (f : Seq) := ∃ n, f n ≠ 0

variable {f g w : Seq} {d k : Nat}

theorem Deg.poly {a : Int} (p : Deg f d a) : Poly f := ⟨d,a,p⟩
theorem Exact.poly (p : Exact f d) : Poly f := by
  obtain ⟨_,_,p⟩ := p
  exact p.poly

theorem Deg.lower (p : Deg f (d+1) 0) : ∃ a, Deg f d a := by
  induction d generalizing f with
  | zero =>
    cases p with
    | step a h =>
      cases h
      simp only [Int.mul_zero,Int.add_zero]
      exact ⟨a,.const _⟩
  | succ d ih =>
    cases p with
    | step a h =>
      obtain ⟨b,g⟩ := ih h
      exact ⟨b,.step a g⟩

theorem Deg.exactOrZero {a : Int} (p : Deg f d a) :
    (∀ n, f n = 0) ∨ (∃ k ≤ d, Exact f k) := by
  induction d generalizing f a with
  | zero =>
    by_cases hn : a=0
    · exact Or.inl (fun n => (p.atZero n).trans hn)
    · exact Or.inr ⟨0,Nat.le_refl _,a,hn,p⟩
  | succ d ih =>
    by_cases hn : a=0
    · subst a
      obtain ⟨b,g⟩ := p.lower
      rcases ih g with h|⟨v,t,s⟩
      · exact Or.inl h
      · exact Or.inr ⟨v,by omega,s⟩
    · exact Or.inr ⟨_,Nat.le_refl _,a,hn,p⟩

theorem Deg.zeroCoeff {a : Int} (p : Deg f d a) (h : ∀ n, f n=0) : a=0 := by
  cases d with
  | zero => exact ((p.atZero 0).symm.trans (h 0))
  | succ d => exact p.bounded (by omega) 0 (fun n => by rw [h];exact Nat.le_refl _)

theorem Exact.nz (h : Exact f d) : NZ f := by
  obtain ⟨a,na,p⟩ := h
  apply Classical.byContradiction
  intro q
  exact na (p.zeroCoeff (fun n => Classical.byContradiction (fun x => q ⟨n,x⟩)))

theorem Exact.shift (h : Exact f d) : Exact (fun n => f (n+1)) d := by
  obtain ⟨a,t,p⟩ := h
  exact ⟨a,t,p.shift⟩

theorem Exact.mul (h : Exact f d) (e : Exact g k) : Exact (fun n => f n*g n) (d+k) := by
  obtain ⟨a,s,p⟩ := h
  obtain ⟨b,t,q⟩ := e
  exact ⟨a*b,Int.mul_ne_zero s t,p.mul q⟩

theorem Exact.unique (h : Exact f d) (e : Exact f k) : d=k := by
  have t : ∀ {m r : Nat}, Exact f m → Exact f r → m ≤ r := by
    intro m r hp hq
    obtain ⟨a,s,p⟩ := hp
    obtain ⟨b,_,q⟩ := hq
    apply Classical.byContradiction
    intro le
    have u : Deg f m 0 := by
      have y : ∀ i, r < i → Deg f i 0 := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          intro l
          by_cases eq : r=i
          · subst i;exact q.extend
          · exact (ih (by omega)).extend
      exact y m (by omega)
    exact s (p.same u (fun _ => rfl))
  exact Nat.le_antisymm (t h e) (t e h)

namespace Poly

theorem const (a : Int) : Poly (fun _ => a) := (Deg.const _).poly

theorem shift (h : Poly f) : Poly (fun n => f (n+1)) := by
  obtain ⟨_,_,p⟩ := h
  exact p.shift.poly

theorem liftDeg (h : Poly f) (e : Poly g) :
    ∃ d a b, Deg f d a ∧ Deg g d b := by
  obtain ⟨d,a,p⟩ := h
  obtain ⟨k,b,q⟩ := e
  have u : ∀ {v : Seq} {j : Nat} {x : Int}, Deg v j x → ∀ i, ∃ t, Deg v (j+i) t := by
    intro v j x r i
    induction i with
    | zero => exact ⟨_,r⟩
    | succ i ih =>
      obtain ⟨t,l⟩ := ih
      exact ⟨_,l.extend⟩
  obtain ⟨x,xx⟩ := u p k
  obtain ⟨y,yy⟩ := u q d
  rw [Nat.add_comm k d] at yy
  exact ⟨_,_,_,xx,yy⟩

theorem add (h : Poly f) (e : Poly g) : Poly (fun n => f n+g n) := by
  obtain ⟨_,_,_,p,q⟩ := h.liftDeg e
  exact (p.add q).poly

theorem sub (h : Poly f) (e : Poly g) : Poly (fun n => f n-g n) := by
  obtain ⟨_,_,_,p,q⟩ := h.liftDeg e
  exact (p.sub q).poly

theorem mul (h : Poly f) (e : Poly g) : Poly (fun n => f n*g n) := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨_,_,q⟩ := e
  exact (p.mul q).poly

theorem exactOfNZ (h : Poly f) (nz : NZ f) : ∃ d, Exact f d := by
  obtain ⟨_,_,p⟩ := h
  rcases p.exactOrZero with s|⟨k,_,t⟩
  · obtain ⟨n,u⟩ := nz
    exact False.elim (u (s n))
  · exact ⟨_,t⟩

theorem cancel0 (a : Poly f) (h : NZ f) (b : Poly g) (q : ∀ n, f n*g n=0) :
    ∀ n, g n=0 := by
  intro i
  apply Classical.byContradiction
  intro z
  obtain ⟨d,u⟩ := a.exactOfNZ h
  obtain ⟨k,v⟩ := b.exactOfNZ ⟨i,z⟩
  obtain ⟨j,e⟩ := (u.mul v).nz
  exact e (q j)

theorem cancel (a : Poly f) (h : NZ f) (b : Poly g) (c : Poly w)
    (q : ∀ n, f n*g n=f n*w n) : ∀ n, g n=w n := by
  have z := a.cancel0 h (b.sub c) (fun n => by rw [Int.mul_sub,q,Int.sub_self])
  intro n
  have t := z n
  change g n - w n = 0 at t
  omega

theorem unit (a : Poly f) (b : Poly g) {c : Int} (nc : c ≠ 0) (e : ∀ n, f n*g n=c) :
    ∃ u : Int, u≠0 ∧ ∀ n, f n = u := by
  have z : f 0 ≠ 0 := fun h => nc (by rw [← e 0,h,Int.zero_mul])
  have t : g 0 ≠ 0 := fun h => nc (by rw [← e 0,h,Int.mul_zero])
  obtain ⟨d,s⟩ := a.exactOfNZ ⟨0,z⟩
  obtain ⟨k,r⟩ := b.exactOfNZ ⟨0,t⟩
  have q : Exact (fun n => f n*g n) 0 := by
    rw [funext e]
    exact ⟨c,nc,.const _⟩
  have u := (s.mul r).unique q
  rw [show d=0 by omega] at s
  obtain ⟨x,y,p⟩ := s
  exact ⟨x,y,p.atZero⟩

end Poly

theorem NZ.mul (a : NZ f) (b : NZ g) (u : Poly f) (v : Poly g) :
    NZ (fun n => f n*g n) := by
  obtain ⟨_,h⟩ := u.exactOfNZ a
  obtain ⟨_,e⟩ := v.exactOfNZ b
  exact (h.mul e).nz

theorem NZ.shift (a : NZ f) (u : Poly f) : NZ (fun n => f (n+1)) := by
  obtain ⟨_,h⟩ := u.exactOfNZ a
  exact h.shift.nz


end Mirror59.Pencil

/- Division -/
namespace Mirror59.Pencil

variable {f g : Seq} {d k : Nat} {a : Int}

def Remainder (f : Seq) (k : Nat) : Prop :=
  (∀ n, f n = 0) ∨ ∃ i < k, Exact f i

theorem monomial (a : Int) (m : Nat) :
    Deg (fun n => (n : Int)^m*a) m a := by
  induction m with
  | zero =>
    simp only [Int.pow_zero,Int.one_mul]
    exact .const _
  | succ m ih =>
    have t := Deg.step 0 ih
    simp only [Int.zero_add] at t
    simpa only [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm] using t

theorem atMostRem (p : Deg f d a) (h : d < k) : Remainder f k := by
  rcases p.exactOrZero with u|⟨j,v,r⟩
  · exact Or.inl u
  · exact Or.inr ⟨j,by omega,r⟩

/-- Integer pseudo-division, allowing a fixed nonzero content multiplier. -/
theorem divide (h : Exact g k) (p : Poly f) :
    ∃ (m : Int) (Q : Seq), m ≠ 0 ∧ Poly Q ∧
      Remainder (fun n => m * f n - Q n * g n) k := by
  obtain ⟨b,bn,t⟩ := h
  obtain ⟨d,a,v⟩ := p
  induction d generalizing f a with
  | zero =>
    by_cases z : k=0
    · subst k
      refine ⟨b,fun _ => a,bn,Poly.const _,Or.inl ?_⟩
      intro n
      change b*f n-a*g n=0
      rw [v.atZero,t.atZero,Int.mul_comm b a,Int.sub_self]
    · refine ⟨1,fun _ => 0,by decide,Poly.const 0,?_⟩
      simpa only [Int.one_mul,Int.zero_mul,Int.sub_zero] using
        (atMostRem (k:=k) v (by omega))
  | succ d ih =>
    by_cases small : d+1 < k
    · refine ⟨1,fun _ => 0,by decide,Poly.const 0,?_⟩
      simpa only [Int.one_mul,Int.zero_mul,Int.sub_zero] using atMostRem v small
    let W : Seq := fun n => (n : Int)^(d+1-k)*a
    have w : Deg W (d+1-k) a := monomial _ _
    have z := w.mul t
    rw [show d+1-k+k=d+1 by omega] at z
    have u := (v.scale b).sub z
    rw [Int.mul_comm b a,Int.sub_self] at u
    obtain ⟨c,r⟩ := u.lower
    obtain ⟨m,Q,mn,qP,rem⟩ := ih c r
    refine ⟨m*b,fun n => m*W n+Q n,Int.mul_ne_zero mn bn,
      ((Poly.const m).mul w.poly).add qP,?_⟩
    have eq : (fun n => m*b*f n - (m*W n+Q n)*g n) =
        (fun n => m*(b*f n-W n*g n) - Q n*g n) := by
      funext n
      rw [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
      rw [Int.sub_sub]
    rw [eq]
    exact rem

/-- Pick the smallest natural number satisfying an inhabited predicate. -/
theorem least {p : Nat → Prop} (e : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i < n, ¬ p i := by
  obtain ⟨m,t⟩ := e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ i < m, p i
    · obtain ⟨i,a,b⟩ := h
      exact ih i a b
    · exact ⟨m,t,fun i a b => h ⟨i,a,b⟩⟩


end Mirror59.Pencil

namespace Mirror59.Pencil

abbrev MS := Nat → M

structure MP (X : MS) : Prop where
  a : Poly (fun n => (X n).a)
  b : Poly (fun n => (X n).b)
  c : Poly (fun n => (X n).c)
  d : Poly (fun n => (X n).d)

def dot (U V : M) : Int := U.a*V.a+U.b*V.b+U.c*V.c+U.d*V.d
def minus (U V : M) : M := ⟨U.a-V.a,U.b-V.b,U.c-V.c,U.d-V.d⟩

theorem dotScale (u : Int) (A B : M) : dot A (scale u B) = u*dot A B := by
  simp only [dot,scale]
  grind only

variable {X Y Z : MS} {h g : Seq}

namespace MP

theorem const (Q : M) : MP (fun _ => Q) :=
  ⟨Poly.const _,Poly.const _,Poly.const _,Poly.const _⟩

theorem shift (x : MP X) : MP (fun n => X (n+1)) :=
  ⟨x.a.shift,x.b.shift,x.c.shift,x.d.shift⟩

theorem sub (x : MP X) (y : MP Y) : MP (fun n => minus (X n) (Y n)) :=
  ⟨x.a.sub y.a,x.b.sub y.b,x.c.sub y.c,x.d.sub y.d⟩

theorem scalar (x : MP X) (f : Poly h) : MP (fun n => scale (h n) (X n)) :=
  ⟨f.mul x.a,f.mul x.b,f.mul x.c,f.mul x.d⟩

theorem pairing (x : MP X) (y : MP Y) : Poly (fun n => dot (X n) (Y n)) :=
  (((x.a.mul y.a).add (x.b.mul y.b)).add (x.c.mul y.c)).add (x.d.mul y.d)

theorem prod (x : MP X) (y : MP Y) : MP (fun n => mul (X n) (Y n)) :=
  ⟨(x.a.mul y.a).add (x.b.mul y.c),(x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c),(x.c.mul y.b).add (x.d.mul y.d)⟩

theorem adjugate (x : MP X) : MP (fun n => adj (X n)) := by
  refine ⟨x.d,?_,?_,x.a⟩
  · simpa only [Int.neg_one_mul,adj] using (Poly.const (-1)).mul x.b
  · simpa only [Int.neg_one_mul,adj] using (Poly.const (-1)).mul x.c

theorem trace (x : MP X) : Poly (fun n => tr (X n)) := x.a.add x.d

theorem cancel (ph : Poly h) (nh : NZ h) (x : MP X) (y : MP Y)
    (e : ∀ n, scale (h n) (X n) = scale (h n) (Y n)) : ∀ n, X n=Y n := by
  intro n
  exact ext (ph.cancel nh x.a y.a (fun i => congrArg M.a (e i)) n)
    (ph.cancel nh x.b y.b (fun i => congrArg M.b (e i)) n)
    (ph.cancel nh x.c y.c (fun i => congrArg M.c (e i)) n)
    (ph.cancel nh x.d y.d (fun i => congrArg M.d (e i)) n)

end MP

theorem Lead.mp {d : Nat} {A : M} (p : Lead X d A) : MP X :=
  ⟨p.a.poly,p.b.poly,p.c.poly,p.dd.poly⟩

end Mirror59.Pencil

namespace Mirror59.Pencil
variable {X : MS} {f : Seq}

theorem liftBound {d k : Nat} {a : Int} (t : Deg f d a) (h : d ≤ k) : ∃ v, Deg f k v := by
  induction k with
  | zero =>
    rw [show d=0 by omega] at t
    exact ⟨_,t⟩
  | succ k ih =>
    by_cases ds : d=k+1
    · subst d;exact ⟨_,t⟩
    obtain ⟨_,p⟩ := ih (by omega)
    exact ⟨_,p.extend⟩

theorem Lead.drop {d : Nat} {A : M} (t : Lead X (d+1) A) (h : ¬nz A) :
    ∃ L, Lead X d L := by
  unfold nz at h
  have a := t.a
  have b := t.b
  have c := t.c
  have e := t.dd
  rw [show A.a=0 by omega] at a
  rw [show A.b=0 by omega] at b
  rw [show A.c=0 by omega] at c
  rw [show A.d=0 by omega] at e
  obtain ⟨v,av⟩ := a.lower
  obtain ⟨w,bw⟩ := b.lower
  obtain ⟨u,cu⟩ := c.lower
  obtain ⟨z,dz⟩ := e.lower
  exact ⟨⟨v,w,u,z⟩,av,bw,cu,dz⟩

theorem MP.hasLead (p : MP X) (nzx : ∃ n, nz (X n)) :
    ∃ d A, Lead X d A ∧ nz A := by
  obtain ⟨da,a,aa⟩ := p.a
  obtain ⟨db,b,bb⟩ := p.b
  obtain ⟨dc,c,cc⟩ := p.c
  obtain ⟨dd,d,ee⟩ := p.d
  let k := da+db+dc+dd
  obtain ⟨v,av⟩ := liftBound (k:=k) aa (by omega)
  obtain ⟨w,bw⟩ := liftBound (k:=k) bb (by omega)
  obtain ⟨u,cu⟩ := liftBound (k:=k) cc (by omega)
  obtain ⟨z,dz⟩ := liftBound (k:=k) ee (by omega)
  suffices aux : ∀ j L, Lead X j L → ∃ d A, Lead X d A ∧ nz A from
    aux k ⟨v,w,u,z⟩ ⟨av,bw,cu,dz⟩
  intro j
  induction j with
  | zero =>
    intro L q
    obtain ⟨n,t⟩ := nzx
    rw [q.atZero] at t
    exact ⟨_,_,q,t⟩
  | succ j ih =>
    intro L q
    by_cases r : nz L
    · exact ⟨_,_,q,r⟩
    obtain ⟨R,bR⟩ := q.drop r
    exact ih R bR

end Mirror59.Pencil

/- Primitive -/
namespace Mirror59.Pencil
variable {X : MS} {f g : Seq} {d : Nat}

def Span (X : MS) (f : Seq) : Prop := ∃ U : MS, MP U ∧ ∀ n, dot (U n) (X n)=f n

theorem Span.polynomial (v : Span X f) (p : MP X) : Poly f := by
  obtain ⟨U,m,h⟩ := v
  rw [← funext h]
  exact m.pairing p

theorem generators (X : MS) :
    Span X (fun n => (X n).a) ∧ Span X (fun n => (X n).b) ∧
    Span X (fun n => (X n).c) ∧ Span X (fun n => (X n).d) := by
  refine ⟨⟨_,MP.const ⟨1,0,0,0⟩,?_⟩,⟨_,MP.const ⟨0,1,0,0⟩,?_⟩,
    ⟨_,MP.const ⟨0,0,1,0⟩,?_⟩,⟨_,MP.const ⟨0,0,0,1⟩,?_⟩⟩ <;> intro n <;> simp only [dot, Int.one_mul,
        Int.zero_mul, Int.add_zero, Int.zero_add]

theorem Span.subtract (v : Span X f) (w : Span X g) (m : Int)
    {Q : Seq} (u : Poly Q) : Span X (fun n => m*f n-Q n*g n) := by
  obtain ⟨A,s,a⟩ := v
  obtain ⟨B,t,b⟩ := w
  refine ⟨_,(s.scalar (Poly.const m)).sub (t.scalar u),?_⟩
  intro n
  change dot (minus (scale m (A n)) (scale (Q n) (B n))) (X n) = m*f n-Q n*g n
  rw [← a,← b]
  simp only [dot,minus,scale]
  grind only

theorem minimal (p : MP X) (nzx : ∃ n, nz (X n)) :
    ∃ d f, Span X f ∧ Exact f d ∧ ∀ i < d, ¬∃ g, Span X g ∧ Exact g i := by
  have e : ∃ i g, Span X g ∧ Exact g i := by
    have t : ∀ {g}, Span X g → NZ g → ∃ i g, Span X g ∧ Exact g i := by
      intro g s n
      obtain ⟨i,h⟩ := (s.polynomial p).exactOfNZ n
      exact ⟨i,g,s,h⟩
    obtain ⟨a,b,c,d⟩ := generators X
    obtain ⟨n,h⟩ := nzx
    rcases h with h|h|h|h
    · exact t a ⟨n,h⟩
    · exact t b ⟨n,h⟩
    · exact t c ⟨n,h⟩
    · exact t d ⟨n,h⟩
  obtain ⟨i,⟨g,v,q⟩,r⟩ := least e
  exact ⟨i,g,v,q,r⟩

theorem principal (p : MP X) (v : Span X f) (h : Exact f d)
    (small : ∀ i < d, ¬∃ g, Span X g ∧ Exact g i) (u : Span X g) :
    ∃ (m : Int) (Q : Seq), m ≠ 0 ∧ Poly Q ∧ ∀ n, m*g n=Q n*f n := by
  obtain ⟨m,Q,nz,t,r⟩ := divide h (u.polynomial p)
  rcases r with z|⟨i,j,e⟩
  · refine ⟨m,Q,nz,t,?_⟩
    intro n
    have a := z n
    change m*g n-Q n*f n=0 at a
    omega
  · exact False.elim (small i j ⟨_,u.subtract v m t,e⟩)


end Mirror59.Pencil

namespace Mirror59.Pencil

def Primitive (X : MS) (k : Int) : Prop :=
  k≠0 ∧ ∃ U : MS, MP U ∧ ∀ n, dot (U n) (X n)=k

variable {X : MS}

theorem Primitive.someNZ {k : Int} (p : Primitive X k) : ∃ n, nz (X n) := by
  obtain ⟨a,U,_,t⟩ := p
  refine ⟨0,?_⟩
  apply Classical.byContradiction
  intro h
  have z : X 0 = diag 0 0 := by
    unfold nz at h
    apply ext <;> simp only [diag] <;> omega
  apply a
  rw [← t 0,z]
  simp only [dot, diag, Int.mul_zero, Int.add_zero]

/-- Remove all common polynomial factors after clearing a fixed integer
content. The same k serves as a Bezout value and the scalar in fY=kX. -/
theorem primitive (p : MP X) (nzx : ∃ n, nz (X n)) :
    ∃ (Y : MS) (f : Seq) (k : Int), MP Y ∧ Poly f ∧ NZ f ∧ Primitive Y k ∧
       ∀ n, scale (f n) (Y n)=scale k (X n) := by
  obtain ⟨d,f,s,h,t⟩ := minimal p nzx
  obtain ⟨ea,eb,ec,ed⟩ := generators X
  obtain ⟨a,A,na,pA,x⟩ := principal p s h t ea
  obtain ⟨b,B,nb,pB,y⟩ := principal p s h t eb
  obtain ⟨c,C,nc,pC,z⟩ := principal p s h t ec
  obtain ⟨e,E,ne,pE,w⟩ := principal p s h t ed
  let k := a*b*c*e
  have kn : k≠0 := Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero na nb) nc) ne
  let Y : MS := fun n => ⟨b*c*e*A n,a*c*e*B n,a*b*e*C n,a*b*c*E n⟩
  have py : MP Y := ⟨(Poly.const _).mul pA,(Poly.const _).mul pB,
    (Poly.const _).mul pC,(Poly.const _).mul pE⟩
  have eq (n : Nat) : scale (f n) (Y n)=scale k (X n) := by
    apply ext <;> simp only [Y,k,scale]
    · have g := x n;grind only
    · have g := y n;grind only
    · have g := z n;grind only
    · have g := w n;grind only
  obtain ⟨U,pu,u⟩ := s
  refine ⟨Y,f,k,py,h.poly,h.nz,⟨kn,U,pu,?_⟩,eq⟩
  apply h.poly.cancel h.nz (pu.pairing py) (Poly.const k)
  intro n
  change f n*dot (U n) (Y n)=f n*k
  rw [← dotScale,eq,dotScale,u,Int.mul_comm]

end Mirror59.Pencil

/- Projective -/
namespace Mirror59.Pencil

variable {B C X Y : MS} {g f h : Seq} {k b c : Int}

theorem adjMul (B : M) : mul (adj B) B=diag (det B) (det B) := by
  have z := mulAdj (adj B)
  rw [adjAdj,detAdj] at z
  exact z

theorem prodRight (C X : M) :
    mul (mul X C) (adj C) = scale (det C) X := by
  rw [mulAssoc,mulAdj,mulByDiag]

theorem prodLeft (B X : M) :
    mul (adj B) (mul B X) = scale (det B) X := by
  rw [← mulAssoc,adjMul,diagByMul]

/-- If a polynomial transport of a primitive matrix has a rational
proportionality factor, that factor is constant. Both block matrices
may differ, provided their determinants are nonzero constants. -/
theorem fixedRatio (p : MP B) (q : MP C) (m : MP X) (e : Primitive X k)
    (bn : b ≠ 0) (cn : c ≠ 0) (db : ∀ n, det (B n) = b) (dc : ∀ n, det (C n) = c)
    (pg : Poly g) (ng : NZ g)
    (r : ∀ n, scale (g n) (mul (B n) (X (n+1))) = scale (f n) (mul (X n) (C n))) :
    ∃ u v : Int, u ≠ 0 ∧ v ≠ 0 ∧
       ∀ n, scale v (mul (B n) (X (n+1))) = scale u (mul (X n) (C n)) := by
  obtain ⟨kn,U,pu,t⟩ := e
  let y : Seq := fun n => dot (U n) (mul (mul (B n) (X (n+1))) (adj (C n)))
  let z : Seq := fun n => dot (U (n+1)) (mul (adj (B n)) (mul (X n) (C n)))
  have yp : Poly y := pu.pairing ((p.prod m.shift).prod q.adjugate)
  have zp : Poly z := pu.shift.pairing (p.adjugate.prod (m.prod q))
  have ey (n : Nat) : g n * y n = f n * (c*k) := by
    have e := congrArg (fun A => dot (U n) (mul A (adj (C n)))) (r n)
    simp only [scaleMul,prodRight,dotScale,dc,t] at e
    exact e
  have ez (n : Nat) : g n * (b*k) = f n * z n := by
    have e := congrArg (fun A => dot (U (n+1)) (mul (adj (B n)) A)) (r n)
    simp only [mulScale,prodLeft,dotScale,db,t] at e
    exact e
  have yz : ∀ n, y n*z n = b*k*(c*k) := by
    apply pg.cancel ng (yp.mul zp) (Poly.const (b*k*(c*k)))
    intro n
    change g n*(y n*z n) = g n*(b*k*(c*k))
    rw [← Int.mul_assoc,ey,Int.mul_assoc,Int.mul_comm (c*k),← Int.mul_assoc,
      ← ez,Int.mul_assoc]
  obtain ⟨u,un,uy⟩ := yp.unit zp (Int.mul_ne_zero (Int.mul_ne_zero bn kn)
    (Int.mul_ne_zero cn kn)) yz
  refine ⟨u,c*k,un,Int.mul_ne_zero cn kn,?_⟩
  apply MP.cancel pg ng ((p.prod m.shift).scalar (Poly.const (c*k))) ((m.prod q).scalar (Poly.const u))
  intro n
  change scale (g n) (scale (c*k) (mul (B n) (X (n+1)))) =
    scale (g n) (scale u (mul (X n) (C n)))
  rw [scaleScale,scaleScale,← uy n,ey,Int.mul_comm (g n),Int.mul_comm (f n),
    ← scaleScale (c*k) (g n),← scaleScale (c*k) (f n),r]

/-- Passing from X to the primitive representative Y satisfying hY=kX
introduces h(n+1) and h(n) on opposite sides. -/
theorem passPrimitive (e : ∀ n, scale (h n) (Y n) = scale k (X n))
    (r : ∀ n, scale (g n) (mul (B n) (X (n+1))) = scale (f n) (mul (X n) (C n)))
    (n : Nat) :
    scale (g n*h (n+1)) (mul (B n) (Y (n+1))) =
      scale (f n*h n) (mul (Y n) (C n)) := by
  rw [← scaleScale,← scaleScale,← mulScale,← scaleMul _ (Y n),e,e,
     mulScale,scaleMul,scaleScale,scaleScale,Int.mul_comm (g n),Int.mul_comm (f n),
     ← scaleScale,← scaleScale,r]

end Mirror59.Pencil

namespace Mirror59.Pencil

/-- Positive-degree polynomial block with nonzero constant determinant
and a leading matrix with upper-left entry and trace nonzero. -/
def Block (B : MS) (b : Int) : Prop :=
    b ≠ 0 ∧ (∀ n, det (B n) = b) ∧ ∃ d A, 0 < d ∧ Lead B d A ∧ A.a ≠ 0 ∧ tr A ≠ 0

variable {B C X Y : MS} {g f : Seq} {b c : Int}

theorem Block.mp (b : Block B b) : MP B := by
  obtain ⟨_,_,_,_,_,p,_,_⟩ := b
  exact p.mp

theorem noProjective (p : Block B b) (m : MP X) (w : ∃ n, nz (X n))
    (t : ∀ n, tr (X n)=0) (pg : Poly g) (ng : NZ g)
    (r : ∀ n, scale (g n) (mul (B n) (X (n+1))) = scale (f n) (mul (X n) (B n))) :
    False := by
  obtain ⟨Y,h,k,q,ph,nh,e,z⟩ := primitive m w
  have ty : ∀ n, tr (Y n)=0 := by
    apply ph.cancel0 nh q.trace
    intro n
    have a := congrArg tr (z n)
    change h n*tr (Y n)=0
    have ts (i : Int) (M : M) : tr (scale i M) = i*tr M := by simp only [tr, scale, Int.mul_add]
    rw [ts,ts,t,Int.mul_zero] at a
    exact a
  obtain ⟨bn,db,d,A,hd,l,an,tn⟩ := p
  obtain ⟨u,v,un,vn,law⟩ := fixedRatio (f:=fun n => f n*h n) l.mp l.mp q e bn bn db db
    (pg.mul ph.shift) (ng.mul (nh.shift ph) pg ph.shift) (passPrimitive z r)
  obtain ⟨_,L,gL,nzL⟩ := q.hasLead e.someNZ
  exact noTransport hd an tn bn un vn l gL nzL db ty law

theorem leftPoly (x : MP X) (y : MP Y) : MP (fun n => leftU (X n) (Y n)) := by
  simpa only [leftU,add,neg,minus,Int.sub_eq_add_neg] using
    (x.prod y.adjugate).sub (y.prod x.adjugate)

theorem rightPoly (x : MP X) (y : MP Y) : MP (fun n => rightV (X n) (Y n)) := by
  simpa only [rightV,add,neg,minus,Int.sub_eq_add_neg] using
    (y.adjugate.prod x).sub (x.adjugate.prod y)

/-- A polynomial pencil cannot return to itself by the shift action.
The common denominator g is a nonzero polynomial. No nonsingular member
of the pencil is required. The four coefficients may be arbitrary sequences. -/
theorem noPencil (p : Block B b) (q : Block C c) (x : MP X) (y : MP Y)
    (i : ∃ n, indep (X n) (Y n)) (pg : Poly g) (ng : NZ g)
    (u v w t : Seq)
    (r : ∀ n, scale (g n) (mul (B n) (X (n+1))) =
        lin (u n) (v n) (mul (X n) (C n)) (mul (Y n) (C n)))
    (s : ∀ n, scale (g n) (mul (B n) (Y (n+1))) =
        lin (w n) (t n) (mul (X n) (C n)) (mul (Y n) (C n))) :
    False := by
  obtain ⟨n,h⟩ := i
  have a (j : Nat) := bothTransfers _ _ _ _ _ _ _ _ _ _ _ (r j) (s j)
  let G : Seq := fun j => (g j*g j)*b
  let F : Seq := fun j => (u j*t j-v j*w j)*det (C j)
  have hG : Poly G := (pg.mul pg).mul (Poly.const _)
  have nG : NZ G := by
    obtain ⟨k,l⟩ := ng
    exact ⟨k,Int.mul_ne_zero (Int.mul_ne_zero l l) p.1⟩
  rcases detects h with e|e
  · apply noProjective (f:=F) p (leftPoly x y) ⟨n,e⟩ (fun j => (traceless _ _).1) hG nG
    intro j
    have z := (a j).1
    rw [p.2.1] at z
    exact z
  · apply noProjective (f:=F) q (rightPoly x y) ⟨n,e⟩ (fun j => (traceless _ _).2) hG nG
    intro j
    have z := (a j).2
    rw [p.2.1] at z
    exact z

end Mirror59.Pencil

/- Bridge -/
namespace Mirror59.Pencil

variable {X B C : MS} {b c u v : Int} {x y g f : Seq}

theorem noColumn (p : Block B b) (px : Poly x) (py : Poly y)
    (w : ∃ n, x n ≠ 0 ∨ y n ≠ 0) (pg : Poly g) (ng : NZ g)
    (r : ∀ n, g n*((B n).a*x (n+1)+(B n).b*y (n+1))=f n*x n)
    (s : ∀ n, g n*((B n).c*x (n+1)+(B n).d*y (n+1))=f n*y n) :
    False := by
  have poly : MP (fun n => nil (x n) (y n)) := by
    refine ⟨?_,px.mul px,?_,py.mul px⟩
    · simpa only [nil,Int.neg_one_mul] using (Poly.const (-1)).mul (px.mul py)
    · simpa only [nil,Int.neg_one_mul] using (Poly.const (-1)).mul (py.mul py)
  obtain ⟨i,t⟩ := w
  obtain ⟨k,l⟩ := ng
  apply noProjective (f:=fun n => f n*f n) p poly ⟨i,nilNZ _ _ t⟩ (fun n => nilTrace _ _)
    ((pg.mul pg).mul (Poly.const b)) ⟨k,Int.mul_ne_zero (Int.mul_ne_zero l l) p.1⟩
  intro n
  have z := nilCleared _ _ _ _ _ _ _ (r n) (s n)
  rw [p.2.1] at z
  exact z

/-- If an entire rank-one polynomial line of matrices were transported,
one nonzero column would give a projectively transported column line. -/
theorem columnConflict (p : Block B b) (px : Poly x) (py : Poly y)
    (w : ∃ n, x n ≠ 0 ∨ y n ≠ 0) (vn : v ≠ 0)
    (e : ∀ n, (v*((B n).a*x (n+1)+(B n).b*y (n+1)))*y n =
        (v*((B n).c*x (n+1)+(B n).d*y (n+1)))*x n) : False := by
  obtain ⟨i,t⟩ := w
  rcases t with h|h
  · apply noColumn (f:=fun n => v*((B n).a*x (n+1)+(B n).b*y (n+1))) p px py
      ⟨i,Or.inl h⟩ ((Poly.const v).mul px) ⟨i,Int.mul_ne_zero vn h⟩
    · intro n;ac_rfl
    · intro n
      rw [e]
      ac_rfl
  · apply noColumn (f:=fun n => v*((B n).c*x (n+1)+(B n).d*y (n+1))) p px py
      ⟨i,Or.inr h⟩ ((Poly.const v).mul py) ⟨i,Int.mul_ne_zero vn h⟩
    · intro n
      rw [← e]
      ac_rfl
    · intro n;ac_rfl

theorem rankOneConflict (p : Block B b) (x : MP X) (w : ∃ n, nz (X n)) (vn : v ≠ 0)
    (e : ∀ n, scale v (mul (B n) (X (n+1))) = scale u (mul (X n) (C n)))
    (z : ∀ n, det (X n)=0) : False := by
  obtain ⟨i,h⟩ := w
  by_cases g : (X i).a ≠ 0 ∨ (X i).c ≠ 0
  · apply columnConflict p x.a x.c ⟨i,g⟩ vn
    intro n
    have a := congrArg M.a (e n)
    have c := congrArg M.c (e n)
    have d := z n
    simp only [det,scale,mul] at a c d
    rw [a,c]
    grind only
  · have g' : (X i).b ≠ 0 ∨ (X i).d ≠ 0 := by unfold nz at h;omega
    apply columnConflict p x.b x.d ⟨i,g'⟩ vn
    intro n
    have a := congrArg M.b (e n)
    have c := congrArg M.d (e n)
    have d := z n
    simp only [det,scale,mul] at a c d
    rw [a,c]
    grind only

theorem scaleDet (t : Int) (A : M) : det (scale t A) = t*t*det A := by
  simp only [scale,det]
  grind only

theorem lineDet (p : Block B b) (dc : ∀ n, det (C n)=c)
    (x : MP X) (w : ∃ n, nz (X n)) (vn : v ≠ 0)
    (e : ∀ n, scale v (mul (B n) (X (n+1))) = scale u (mul (X n) (C n))) :
    det (X 0)≠0 ∧ v*v*b=u*u*c := by
  have h : NZ (fun n => det (X n)) := by
    apply Classical.byContradiction
    intro t
    exact rankOneConflict p x w vn e (fun n => Classical.byContradiction (fun a => t ⟨n,a⟩))
  have R (n : Nat) : v*v*b*det (X (n+1)) = u*u*c*det (X n) := by
    have a := congrArg det (e n)
    rw [scaleDet,scaleDet,detMul,detMul,p.2.1,dc,Int.mul_comm (det (X n)) c,
      ← Int.mul_assoc,← Int.mul_assoc] at a
    exact a
  have D : Poly (fun n => det (X n)) := (x.a.mul x.d).sub (x.b.mul x.c)
  obtain ⟨_,a,ha,z⟩ := D.exactOfNZ h
  have S := (z.shift.scale (v*v*b)).same (z.scale (u*u*c)) R
  have L := Int.eq_of_mul_eq_mul_right ha S
  have bn := Int.mul_ne_zero (Int.mul_ne_zero vn vn) p.1
  have d0 (n : Nat) : det (X n) = det (X 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have q := R n
      rw [← L] at q
      exact (Int.eq_of_mul_eq_mul_left bn q).trans ih
  obtain ⟨j,y⟩ := h
  exact ⟨fun eq => y ((d0 j).trans eq),L⟩

end Mirror59.Pencil

namespace Mirror59.Pencil.Gauge

def unitTerm (a d : Nat) := ((2*d*a : Nat) : Int)

theorem leadDigit (a q d t : Nat) :
    Lead (fun n => digit a q (d*n+t)) 1 (diag (unitTerm a d) 0) := by
  constructor
  · have e : (fun n => (digit a q (d*n+t)).a) =
        (fun n : Nat => ((2*t+1)*a : Nat) + (n : Int) * unitTerm a d) := by
      funext n
      simp only [digit,unitTerm,Int.natCast_add,Int.natCast_mul]
      grind only
    rw [e];exact .step _ (.const _)
  · exact (Deg.const (q:Int)).extend
  · exact (Deg.const (q:Int)).extend
  · exact (Deg.const 0).extend

theorem leadChain (a q d k : Nat) :
    Lead (fun n => chain a q (d*n) (k+1)) (k+1) (diag ((unitTerm a d)^(k+1)) 0) := by
  induction k with
  | zero =>
    simp only [chain,Nat.add_zero,Nat.zero_add,diagByMul,Int.pow_one]
    have z (X : M) : scale 1 X=X := by simp only [scale, Int.one_mul]
    simp only [z]
    simpa only [Nat.add_zero] using leadDigit a q d 0
  | succ k ih =>
    have j := ih.prod (leadDigit a q d (k+1))
    have e (u v : Int) : mul (diag u 0) (diag v 0) = diag (u*v) 0 := by simp only [mul, diag, Int.mul_zero,
        Int.add_zero, Int.zero_mul]
    rw [e] at j
    rw [Int.pow_succ]
    exact j

def detStep (q : Nat) : Int := -((q : Int)*(q : Int))

theorem detChain (a q t k : Nat) : det (chain a q t k) = (detStep q)^k := by
  induction k with
  | zero => simp only [det, chain, diag, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.pow_zero]
  | succ k ih =>
    rw [chain,detMul,ih,Int.pow_succ]
    simp only [digit,det,detStep,Int.mul_zero,Int.zero_sub]

def atBlock (a q d : Nat) : MS := fun n => chain a q (d*n) d

theorem lambertBlock {a q d : Nat} (ha : 0<a) (hq : 0<q) (hd : 0<d) :
    Block (atBlock a q d) ((detStep q)^d) := by
  have ua : unitTerm a d ≠ 0 := by
    unfold unitTerm
    have h := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hd) ha
    omega
  have z : detStep q ≠ 0 := by
    have u : (q : Int) ≠ 0 := by omega
    have t := Int.mul_ne_zero u u
    unfold detStep
    omega
  refine ⟨Int.pow_ne_zero z,fun n => detChain _ _ _ _,d,
    diag ((unitTerm a d)^d) 0,hd,?_,Int.pow_ne_zero ua,?_⟩
  · cases d with
    | zero => omega
    | succ d => exact leadChain _ _ _ _
  · simp only [tr,diag,Int.add_zero]
    exact Int.pow_ne_zero ua

theorem changeScale {u v b : Int} {q d : Nat}
    (hb : b.natAbs = 1) (e : v*v*b=u*u*(detStep q)^d) :
    v=u*(q:Int)^d ∨ v = -(u*(q:Int)^d) := by
  have j := congrArg Int.natAbs e
  rw [Int.natAbs_mul,hb,Nat.mul_one,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_pow] at j
  have h : (detStep q).natAbs=q*q := by
    rw [detStep,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
  rw [h,Nat.mul_pow] at j
  apply Int.natAbs_eq_natAbs_iff.mp
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.pow_left_inj (n:=2) (by decide)).mp
  rw [Nat.pow_two,Nat.pow_two,j]
  ac_rfl

end Mirror59.Pencil.Gauge

namespace Mirror59.Pencil

def Line (B C : MS) : Prop :=
  ∃ X : MS, MP X ∧ (∃ n, nz (X n)) ∧ ∃ g f : Seq, Poly g ∧ NZ g ∧
    ∀ n, scale (g n) (mul (B n) (X (n+1))) = scale (f n) (mul (X n) (C n))

def Plane (B C : MS) : Prop :=
  ∃ X Y : MS, MP X ∧ MP Y ∧ (∃ n, indep (X n) (Y n)) ∧
    ∃ g u v w t : Seq, Poly g ∧ NZ g ∧
    (∀ n, scale (g n) (mul (B n) (X (n+1))) =
      lin (u n) (v n) (mul (X n) (C n)) (mul (Y n) (C n))) ∧
    (∀ n, scale (g n) (mul (B n) (Y (n+1))) =
      lin (w n) (t n) (mul (X n) (C n)) (mul (Y n) (C n)))

namespace Gauge

variable {a q d : Nat} {B : MS} {b : Int}

theorem lineGauge (ha : 0 < a) (hq : 0 < q) (hd : 0 < d)
    (p : Block B b) (hb : b.natAbs=1) (h : Line B (atBlock a q d)) :
    Exists a q d := by
  let C := atBlock a q d
  have s : Block C ((detStep q)^d) := lambertBlock ha hq hd
  obtain ⟨X,x,w,g,f,pg,ng,e⟩ := h
  obtain ⟨Y,j,k,y,pj,nj,t,l⟩ := primitive x w
  obtain ⟨u,v,un,vn,r⟩ := fixedRatio (f:=fun n => f n*j n) p.mp s.mp y t
    p.1 s.1 p.2.1 s.2.1 (pg.mul pj.shift) (ng.mul (nj.shift pj) pg pj.shift)
    (passPrimitive l e)
  obtain ⟨dy,eq⟩ := lineDet p s.2.1 y t.someNZ vn r
  rcases changeScale hb eq with z|z
  · refine ⟨Y,B,dy,?_⟩
    intro n
    apply cancelScale un
    rw [scaleScale,← z]
    exact (r n).symm
  · refine ⟨Y,fun n => scale (-1) (B n),dy,?_⟩
    intro n
    apply cancelScale un
    change scale u (mul (Y n) (C n)) =
      scale u (scale ((q:Int)^d) (mul (scale (-1) (B n)) (Y (n+1))))
    rw [scaleMul,scaleScale,scaleScale,Int.mul_neg_one,← z]
    exact (r n).symm

/-- Either kind of rational-function invariant line or plane gives
the uniform arithmetic consequence. All polynomial denominators
of putative bases have already been cleared in Line and Plane. -/
theorem bridge (ha : 0 < a) (hq : 0 < q) (hd : 0 < d)
    (p : Block B b) (hb : b.natAbs=1)
    (h : Line B (atBlock a q d) ∨ Plane B (atBlock a q d)) :
    ∃ D : Nat, 0 < D ∧ ∀ n, q^n ∣ D * (row a q n).1 := by
  rcases h with l|⟨X,Y,x,y,i,g,u,v,w,t,j,k,r,s⟩
  · exact bounded hq hd (lineGauge ha hq hd p hb l)
  · exact False.elim (noPencil p (lambertBlock ha hq hd) x y i j k u v w t r s)

theorem rigidityFromSpace (ha : 0 < a) (hq : 0 < q) (hd : 0 < d)
    (cop : Nat.Coprime a q) (p : Block B b) (hb : b.natAbs=1)
    (h : Line B (atBlock a q d) ∨ Plane B (atBlock a q d)) : q=1 := by
  obtain ⟨D,pos,valid⟩ := bridge ha hq hd p hb h
  exact rigidity (B:=D) hq cop (fun n => ⟨D,pos,Nat.le_refl _,valid n⟩)

end Gauge
end Mirror59.Pencil

/- Wedge -/
namespace Mirror59.Pencil

def polar (A V : M) : Int := A.a*V.d-A.b*V.c-A.c*V.b+A.d*V.a

theorem polarScale (u : Int) (A V : M) :
    polar (scale u A) V=u*polar A V := by simp only [polar,scale];grind only

theorem polarRight (u : Int) (A V : M) :
    polar A (scale u V)=u*polar A V := by simp only [polar,scale];grind only

theorem polarLin (u v : Int) (A B V : M) :
    polar (lin u v A B) V=u*polar A V+v*polar B V := by
  simp only [polar,lin,scale,add];grind only

theorem polarSub (A B V : M) :
    polar (minus A B) V=polar A V-polar B V := by
  simp only [polar,minus];grind only

theorem polarTransfer (B C X V : M) :
    polar (mul (mul B X) (adj C)) V=polar X (mul (mul (adj B) V) C) := by
  simp only [polar,adj,mul]
  grind only

inductive Coord where
  | a | b | c | d

def get : Coord → M → Int
  | .a, X => X.a
  | .b, X => X.b
  | .c, X => X.c
  | .d, X => X.d

theorem coordNZ {X : M} (h : nz X) : ∃ i, get i X ≠ 0 := by
  rcases h with h|h|h|h
  · exact ⟨.a,h⟩
  · exact ⟨.b,h⟩
  · exact ⟨.c,h⟩
  · exact ⟨.d,h⟩

theorem coordPoly {X : MS} (p : MP X) (i : Coord) : Poly (fun n => get i (X n)) := by
  cases i
  · exact p.a
  · exact p.b
  · exact p.c
  · exact p.d

theorem align {X Y : M} (h : ¬indep X Y) (i : Coord) :
    scale (get i X) Y=scale (get i Y) X := by
  have e : X.a*Y.b=X.b*Y.a ∧ X.a*Y.c=X.c*Y.a ∧ X.a*Y.d=X.d*Y.a ∧
      X.b*Y.c=X.c*Y.b ∧ X.b*Y.d=X.d*Y.b ∧ X.c*Y.d=X.d*Y.c := by
    unfold indep at h
    omega
  cases i <;> apply ext <;> simp only [scale,get] <;>
    first | exact Int.mul_comm _ _ | (rw [Int.mul_comm Y.a];omega) | (rw [Int.mul_comm Y.b];omega) |
      (rw [Int.mul_comm Y.c];omega) | (rw [Int.mul_comm Y.d];omega)

inductive Pair where
  | ab | ac | ad | bc | bd | cd

def fst : Pair → Coord
  | .ab | .ac | .ad => .a
  | .bc | .bd => .b
  | .cd => .c

def snd : Pair → Coord
  | .ab => .b
  | .ac | .bc => .c
  | .ad | .bd | .cd => .d

def pivot (i : Pair) (A B : M) :=
  get (fst i) A * get (snd i) B - get (snd i) A * get (fst i) B

theorem pivotNZ {X Y : M} (h : indep X Y) : ∃ i, pivot i X Y ≠ 0 := by
  rcases h with h|h|h|h|h|h
  · exact ⟨.ab,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.ac,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.ad,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.bc,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.bd,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.cd,by simp only [pivot,get,fst,snd];omega⟩

theorem pivotPoly {X Y : MS} (p : MP X) (q : MP Y) (i : Pair) :
    Poly (fun n => pivot i (X n) (Y n)) :=
  ((coordPoly p _).mul (coordPoly q _)).sub ((coordPoly p _).mul (coordPoly q _))

def tri (i : Pair) (j : Coord) (A B C : M) : Int :=
  pivot i A B * get j C - pivot i A C * get j B + pivot i B C * get j A

def cross (A B C : M) : M :=
  ⟨tri .ab .c A B C, tri .ab .d A B C, -(tri .ac .d A B C), -(tri .bc .d A B C)⟩

def contraction (i : Pair) (A B C : M) : M :=
  minus (scale (pivot i A B) C) (lin (-(pivot i B C)) (pivot i A C) A B)

def support : Pair → M → M
  | .ab, X => ⟨0,0,X.a,X.b⟩
  | .ac, X => ⟨0,-X.a,0,-X.c⟩
  | .ad, X => ⟨0,-X.b,X.c,0⟩
  | .bc, X => ⟨X.a,0,0,-X.d⟩
  | .bd, X => ⟨X.b,0,X.d,0⟩
  | .cd, X => ⟨-X.c,-X.d,0,0⟩

theorem support_ab (A B C : M) :
    contraction .ab A B C = support .ab (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem support_ac (A B C : M) :
    contraction .ac A B C = support .ac (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem support_ad (A B C : M) :
    contraction .ad A B C = support .ad (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem support_bc (A B C : M) :
    contraction .bc A B C = support .bc (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem support_bd (A B C : M) :
    contraction .bd A B C = support .bd (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem support_cd (A B C : M) :
    contraction .cd A B C = support .cd (cross A B C) := by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only

theorem expand (i : Pair) (A B C : M) :
    contraction i A B C = support i (cross A B C) := by
  cases i
  · exact support_ab _ _ _
  · exact support_ac _ _ _
  · exact support_ad _ _ _
  · exact support_bc _ _ _
  · exact support_bd _ _ _
  · exact support_cd _ _ _

theorem annihilateA (A B C : M) : polar A (cross A B C)=0 := by
  simp only [polar,cross,tri,pivot,fst,snd,get]
  grind only

theorem annihilateB (A B C : M) : polar B (cross A B C)=0 := by
  simp only [polar,cross,tri,pivot,fst,snd,get]
  grind only

theorem annihilateC (A B C : M) : polar C (cross A B C)=0 := by
  simp only [polar,cross,tri,pivot,fst,snd,get]
  grind only

end Mirror59.Pencil

namespace Mirror59.Pencil

theorem crossParallel {A B C V : M}
    (a : polar A V=0) (b : polar B V=0) (c : polar C V=0) :
    ¬ indep V (cross A B C) := by
  have v (i : Pair) : polar (support i (cross A B C)) V=0 := by
    rw [← expand,contraction,polarSub,polarScale,polarLin,c,b,a]
    simp only [Int.mul_zero, Int.add_zero, Int.sub_self]
  generalize cross A B C = X at v ⊢
  have m := v .ab
  have n := v .ac
  have o := v .ad
  have p := v .bc
  have q := v .bd
  have r := v .cd
  simp only [support,polar] at m n o p q r
  unfold indep
  grind only

theorem commonKernel {A B C D V : M} (nzv : nz V)
    (a : polar A V=0) (b : polar B V=0) (c : polar C V=0) (d : polar D V=0) :
    polar D (cross A B C)=0 := by
  obtain ⟨i,t⟩ := coordNZ nzv
  have e := congrArg (polar D) (align (crossParallel a b c) i)
  rw [polarRight,polarRight,d,Int.mul_zero] at e
  exact Int.eq_of_mul_eq_mul_left t (e.trans (Int.mul_zero _).symm)

theorem singularRelation (i : Pair) {A B C : M} (z : ¬nz (cross A B C)) :
    scale (pivot i A B) C = lin (-(pivot i B C)) (pivot i A C) A B := by
  have w : cross A B C = diag 0 0 := by
    unfold nz at z
    apply ext <;> simp only [diag] <;> omega
  have h := expand i A B C
  rw [w] at h
  have d : support i (diag 0 0) = diag 0 0 := by
    cases i <;> simp only [support, diag, Int.neg_zero]
  rw [d] at h
  have zz : ∀ X Y, minus X Y = diag 0 0 → X=Y := by
    intro X Y r
    have a := congrArg M.a r
    have b := congrArg M.b r
    have c := congrArg M.c r
    have t := congrArg M.d r
    simp only [minus,diag] at a b c t
    apply ext <;> omega
  exact zz _ _ h

end Mirror59.Pencil

/- Degree -/
namespace Mirror59.Pencil

variable {f g : Seq} {k d e r : Nat} {X Y Z B C : MS}

def Cap (f : Seq) (d : Nat) := ∃ a, Deg f d a
def Bound (X : MS) (d : Nat) := ∃ A, Lead X d A

theorem Cap.add (p : Cap f d) (q : Cap g d) : Cap (fun n => f n+g n) d := by
  obtain ⟨_,s⟩ := p
  obtain ⟨_,t⟩ := q
  exact ⟨_,s.add t⟩

theorem Cap.sub (p : Cap f d) (q : Cap g d) : Cap (fun n => f n-g n) d := by
  obtain ⟨_,s⟩ := p
  obtain ⟨_,t⟩ := q
  exact ⟨_,s.sub t⟩

theorem Cap.mul (p : Cap f d) (q : Cap g e) : Cap (fun n => f n*g n) (d+e) := by
  obtain ⟨_,s⟩ := p
  obtain ⟨_,t⟩ := q
  exact ⟨_,s.mul t⟩

theorem Cap.neg (p : Cap f d) : Cap (fun n => -f n) d := by
  obtain ⟨a,s⟩ := p
  exact ⟨(-1)*a,by simpa only [Int.neg_one_mul] using s.scale (-1)⟩

theorem Cap.grow (p : Cap f d) (h : d≤e) : Cap f e := by
  obtain ⟨_,s⟩ := p
  exact liftBound s h

theorem Cap.initial (p : Cap f d) (h : ∀ n ≤ d, f n=0) :
    ∀ n, f n=0 := by
  induction d generalizing f with
  | zero =>
    obtain ⟨v,s⟩ := p
    intro n
    exact (s.atZero n).trans ((s.atZero 0).symm.trans (h 0 (Nat.le_refl _)))
  | succ d ih =>
    obtain ⟨a,t⟩ := p
    cases t with
    | @step f d a v s =>
      have z := h 0 (by omega)
      simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at z
      subst v
      have w : ∀ n, f (n+1)=0 := by
        apply ih (f:=fun n => f (n+1)) ⟨_,s.shift⟩
        intro n hn
        have u := h (n+1) (by omega)
        change 0+((n+1:Nat) : Int)*f (n+1)=0 at u
        rw [Int.zero_add] at u
        apply Int.eq_of_mul_eq_mul_left (show ((n+1:Nat) : Int)≠0 by omega)
        rw [u,Int.mul_zero]
      intro n
      cases n with
      | zero => simp only [Int.cast_ofNat_Int, Int.zero_mul, Int.add_zero]
      | succ n => simp only [Int.natCast_add, Int.cast_ofNat_Int, w, Int.mul_zero, Int.add_zero]

theorem boundOfCols (a : Cap (fun n => (X n).a) d) (b : Cap (fun n => (X n).b) d)
    (c : Cap (fun n => (X n).c) d) (e : Cap (fun n => (X n).d) d) : Bound X d := by
  obtain ⟨v,h⟩ := a
  obtain ⟨w,g⟩ := b
  obtain ⟨y,j⟩ := c
  obtain ⟨z,l⟩ := e
  exact ⟨⟨v,w,y,z⟩,h,g,j,l⟩

theorem Bound.get (p : Bound X d) (i : Coord) : Cap (fun n => get i (X n)) d := by
  obtain ⟨_,f⟩ := p
  cases i
  · exact ⟨_,f.a⟩
  · exact ⟨_,f.b⟩
  · exact ⟨_,f.c⟩
  · exact ⟨_,f.dd⟩

theorem Bound.mp (p : Bound X d) : MP X := by
  obtain ⟨_,f⟩ := p
  exact f.mp

theorem Bound.grow (p : Bound X d) (h : d ≤ e) : Bound X e :=
  boundOfCols ((p.get .a).grow h) ((p.get .b).grow h) ((p.get .c).grow h) ((p.get .d).grow h)

theorem Bound.prod (p : Bound X d) (q : Bound Y e) :
    Bound (fun n => mul (X n) (Y n)) (d+e) := by
  obtain ⟨_,s⟩ := p
  obtain ⟨_,t⟩ := q
  exact ⟨_,s.prod t⟩

theorem Bound.shift (p : Bound X d) : Bound (fun n => X (n+1)) d := by
  obtain ⟨_,s⟩ := p
  exact ⟨_,s.shift⟩

theorem Bound.adjugate (p : Bound X d) : Bound (fun n => adj (X n)) d :=
  boundOfCols (p.get .d) (p.get .b).neg (p.get .c).neg (p.get .a)

theorem capPivot (i : Pair) (p : Bound X d) (q : Bound Y e) :
    Cap (fun n => pivot i (X n) (Y n)) (d+e) :=
  ((p.get (fst i)).mul (q.get (snd i))).sub ((p.get (snd i)).mul (q.get (fst i)))

theorem capTri (i : Pair) (j : Coord) (p : Bound X d) (q : Bound Y e) (u : Bound Z k) :
    Cap (fun n => tri i j (X n) (Y n) (Z n)) (d+e+k) :=
  (((capPivot i p q).mul (u.get j)).sub
    (((capPivot i p u).mul (q.get j)).grow (by omega))).add
    (((capPivot i q u).mul (p.get j)).grow (by omega))

def wedge (X Y Z : MS) : MS := fun n => cross (X n) (Y n) (Z n)

theorem boundWedge (p : Bound X d) (q : Bound Y e) (u : Bound Z k) :
    Bound (wedge X Y Z) (d+e+k) :=
  boundOfCols (capTri .ab .c p q u) (capTri .ab .d p q u)
    (capTri .ac .d p q u).neg (capTri .bc .d p q u).neg

theorem capPolar (p : Bound X d) (q : Bound Y e) :
    Cap (fun n => polar (X n) (Y n)) (d+e) :=
  ((((p.get .a).mul (q.get .d)).sub ((p.get .b).mul (q.get .c))).sub
    ((p.get .c).mul (q.get .b))).add ((p.get .d).mul (q.get .a))

def roll (B C X : MS) : MS := fun n => mul (mul (B n) (X (n+1))) (adj (C n))

theorem boundRoll (p : Bound B d) (q : Bound C d) (x : Bound X k) :
    Bound (roll B C X) (k+2*d) :=
  ((p.prod x.shift).prod q.adjugate).grow (by omega)

end Mirror59.Pencil

/- Extract -/
namespace Mirror59.Pencil
variable {B C X : MS} {b c : Int}

theorem mulLin (u v : Int) (X Y Z : M) :
    mul (lin u v X Y) Z = lin u v (mul X Z) (mul Y Z) := by
  apply ext <;> simp only [lin,add,scale,mul] <;> grind only

theorem unroll (c : Int) (dc : ∀ n, det (C n)=c) (B X : MS) (n : Nat) :
    mul (roll B C X n) (C n) = scale c (mul (B n) (X (n+1))) := by
  rw [roll,mulAssoc,adjMul,dc,mulByDiag]

theorem lineOne (q : Block C c) (x : MP X) (w : ∃ n, nz (X n))
    (r : ¬∃ n, indep (X n) (roll B C X n)) : Line B C := by
  obtain ⟨n,t⟩ := w
  obtain ⟨i,e⟩ := coordNZ t
  let Y := roll B C X
  refine ⟨X,x,⟨n,t⟩,fun j => get i (X j)*c,fun j => get i (Y j),
    (coordPoly x i).mul (Poly.const c),⟨n,Int.mul_ne_zero e q.1⟩,?_⟩
  intro j
  have a := align (X:=X j) (Y:=Y j) (fun g => r ⟨j,g⟩) i
  have z := congrArg (fun U => mul U (C j)) a
  change mul (scale (get i (X j)) (roll B C X j)) (C j) =
    mul (scale (get i (Y j)) (X j)) (C j) at z
  rw [scaleMul,scaleMul,unroll _ q.2.1,scaleScale] at z
  exact z

theorem rollMP (b : MP B) (c : MP C) (x : MP X) : MP (roll B C X) :=
  (b.prod x.shift).prod c.adjugate

theorem planeTwo (p : Block B b) (q : Block C c) (x : MP X)
    (r : ∃ n, indep (X n) (roll B C X n))
    (z : ¬∃ n, nz (wedge X (roll B C X) (roll B C (roll B C X)) n)) : Plane B C := by
  let Y := roll B C X
  let Z := roll B C Y
  have y : MP Y := rollMP p.mp q.mp x
  obtain ⟨n,a⟩ := r
  obtain ⟨i,t⟩ := pivotNZ a
  let f : Seq := fun j => pivot i (X j) (Y j)
  refine ⟨X,Y,x,y,⟨n,a⟩,fun j => f j*c,fun _ => 0,f,fun j => -(pivot i (Y j) (Z j)),
    fun j => pivot i (X j) (Z j),(pivotPoly x y i).mul (Poly.const c),
    ⟨n,Int.mul_ne_zero t q.1⟩,?_,?_⟩
  · intro j
    change scale (f j*c) (mul (B j) (X (j+1))) =
      lin 0 (f j) (mul (X j) (C j)) (mul (roll B C X j) (C j))
    rw [unroll _ q.2.1,← scaleScale]
    simp only [scale, lin, add, Int.zero_mul, Int.zero_add]
  · intro j
    have a := singularRelation i (A:=X j) (B:=Y j) (C:=Z j) (fun h => z ⟨j,h⟩)
    have g := congrArg (fun U => mul U (C j)) a
    change mul (scale (f j) (roll B C Y j)) (C j) =
      mul (lin (-(pivot i (Y j) (Z j))) (pivot i (X j) (Z j)) (X j) (Y j)) (C j) at g
    rw [scaleMul,unroll _ q.2.1,scaleScale,mulLin] at g
    exact g

def pull (B C X : MS) : MS := fun n => mul (mul (adj (B n)) (X n)) (C n)

theorem pullNZ (p : Block B b) (q : Block C c) {n : Nat} (w : nz (X n)) :
    nz (pull B C X n) := by
  apply Classical.byContradiction
  intro h
  have z : pull B C X n = diag 0 0 := by
    unfold nz at h
    apply ext <;> simp only [diag] <;> omega
  have t := congrArg (fun U => mul (B n) (mul U (adj (C n)))) z
  change mul (B n) (mul (mul (mul (adj (B n)) (X n)) (C n)) (adj (C n))) =
    mul (B n) (mul (diag 0 0) (adj (C n))) at t
  rw [prodRight,mulScale,← mulAssoc,mulAdj,diagByMul,p.2.1,q.2.1] at t
  have g : scale c (scale b (X n)) = scale c (scale b (diag 0 0)) := by
    simpa only [diag,mul,scale,Int.zero_mul,Int.mul_zero,Int.add_zero] using t
  have u := cancelScale p.1 (cancelScale q.1 g)
  rw [u] at w
  simp only [nz, diag, ne_eq, not_true_eq_false, or_self] at w

theorem lineThree (p : Block B b) (q : Block C c)
    (v : MP (wedge X (roll B C X) (roll B C (roll B C X))))
    (r : ∃ n, nz (wedge X (roll B C X) (roll B C (roll B C X)) n))
    (z : ∀ n, polar (roll B C (roll B C (roll B C X)) n)
        (wedge X (roll B C X) (roll B C (roll B C X)) n)=0) : Line B C := by
  let Y := roll B C X
  let Z := roll B C Y
  let U := wedge X Y Z
  let V := pull B C U
  have y : MP V := (p.mp.adjugate.prod v).prod q.mp
  obtain ⟨n,u⟩ := r
  obtain ⟨i,t⟩ := coordNZ (pullNZ (X:=U) p q u)
  refine ⟨U,v,⟨n,u⟩,fun j => get i (V j),fun j => get i (U (j+1))*b,
    coordPoly y _,⟨n,t⟩,?_⟩
  intro j
  have a : polar (X (j+1)) (V j) = 0 :=
    (polarTransfer (B j) (C j) (X (j+1)) (U j)).symm.trans
      (annihilateB (X j) (Y j) (Z j))
  have e : polar (Y (j+1)) (V j) = 0 :=
    (polarTransfer (B j) (C j) (Y (j+1)) (U j)).symm.trans
      (annihilateC (X j) (Y j) (Z j))
  have g : polar (Z (j+1)) (V j) = 0 :=
    (polarTransfer (B j) (C j) (Z (j+1)) (U j)).symm.trans (z j)
  have h := align (crossParallel a e g) i
  have d := congrArg (fun W => mul (B j) W) h
  change mul (B j) (scale (get i (V j)) (U (j+1))) =
    mul (B j) (scale (get i (U (j+1))) (mul (mul (adj (B j)) (U j)) (C j))) at d
  rw [mulScale,mulScale,← mulAssoc,← mulAssoc,mulAdj,diagByMul,scaleMul,p.2.1,scaleScale] at d
  exact d

end Mirror59.Pencil

namespace Mirror59.Pencil
variable {B C X T : MS} {b c : Int} {d k N : Nat}

def Vanishes (T X : MS) (N : Nat) : Prop := ∀ n ≤ N, polar (X n) (T n)=0
def Transit (B C T : MS) : Prop := ∀ n, mul (B n) (T (n+1)) = mul (T n) (C n)

theorem Vanishes.next (r : Transit B C T) (e : Vanishes T X (N+1)) :
    Vanishes T (roll B C X) N := by
  intro n hn
  rw [roll,polarTransfer,mulAssoc,← r n,prodLeft,polarRight,e (n+1) (by omega),Int.mul_zero]

/-- From a polynomial row relation on a long enough finite interval
extract an actual polynomial line or plane transported projectively.
The interval has exactly one extra point over the determinant degree. -/
theorem extractSpace (p : Block B b) (q : Block C c) (bb : Bound B d) (bc : Bound C d)
    (t : ∀ n, nz (T n)) (r : Transit B C T)
    (x : Bound X k) (w : ∃ n, nz (X n)) (u : Vanishes T X (4*k+6*(2*d)+3)) :
    Line B C ∨ Plane B C := by
  let Y := roll B C X
  let Z := roll B C Y
  let W := roll B C Z
  let U := wedge X Y Z
  have y : Bound Y (k+2*d) := boundRoll bb bc x
  have z : Bound Z (k+2*d+2*d) := boundRoll bb bc y
  have rW := boundRoll bb bc z
  have s := boundWedge x y z
  have v : Cap (fun n => polar (W n) (U n)) (4*k+6*(2*d)) :=
    (capPolar rW s).grow (by omega)
  have l : Vanishes T Y (4*k+6*(2*d)+2) := Vanishes.next r u
  have m : Vanishes T Z (4*k+6*(2*d)+1) := Vanishes.next r l
  have o : Vanishes T W (4*k+6*(2*d)) := Vanishes.next r m
  have all : ∀ n, polar (W n) (U n)=0 := by
    apply v.initial
    intro n hn
    exact commonKernel (t n) (u n (by omega)) (l n (by omega)) (m n (by omega)) (o n hn)
  by_cases j : ∃ n, nz (U n)
  · exact Or.inl (lineThree p q s.mp j all)
  by_cases h : ∃ n, indep (X n) (Y n)
  · exact Or.inr (planeTwo p q x.mp h j)
  exact Or.inl (lineOne q x.mp w h)

end Mirror59.Pencil

/- Comparison -/
namespace Mirror59.Pencil
abbrev Axis := Fin 4

def value (X : M) (i : Axis) : Int :=
  if i=0 then X.a else if i=1 then X.b else if i=2 then X.c else X.d
def vector (T : MS) : Symbol.Data Axis := fun n => value (T n)
def elem (i : Axis) : M :=
  ⟨Symbol.unit i 0,Symbol.unit i 1,Symbol.unit i 2,Symbol.unit i 3⟩
def dual (i : Axis) : M :=
  ⟨Symbol.unit i 3,-Symbol.unit i 2,-Symbol.unit i 1,Symbol.unit i 0⟩

theorem axisCases (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
  (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i

theorem valueElem (i j : Axis) : value (elem i) j = Symbol.unit i j := by
  rcases axisCases j with rfl|rfl|rfl|rfl <;> simp only [value, Fin.isValue, ↓reduceIte, elem,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.reduceEq]

theorem polarDual (i : Axis) (X : M) : polar (dual i) X = value X i := by
  rcases axisCases i with rfl|rfl|rfl|rfl <;> simp only [polar, dual, Symbol.unit, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Int.neg_zero, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Int.zero_mul,
      Int.sub_self, Int.one_mul, Int.zero_add, value, Int.reduceNeg, Fin.zero_eq_one_iff, Int.neg_one_mul,
      Int.sub_neg, Int.add_zero, Int.sub_zero]

def falling (k n : Nat) : Int := (fact k : Int) * (choose n k : Int)

theorem fallingStep (k n : Nat) :
    falling (k+1) n = falling k n * ((n : Int)-k) := by
  have j : ((k : Int)+1) * (choose n (k+1) : Int) =
      (choose n k : Int)*((n : Int)-k) := by
    rw [Int.mul_comm (choose n k : Int),Int.sub_mul]
    have t := Symbol.chooseMul n k
    omega
  simp only [falling,fact,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  rw [Int.mul_assoc,j,Int.mul_assoc]

theorem fallingDeg (k : Nat) : Deg (falling k) k 1 := by
  induction k with
  | zero =>
    have e : falling 0 = fun _ => 1 := by funext n;simp only [falling, fact, Int.cast_ofNat_Int, choose,
        Int.mul_one]
    rw [e]
    exact .const _
  | succ k ih =>
    have u : Deg (fun n => (n : Int) - k) 1 1 := by
      have x := Deg.step (-(k : Int)) (Deg.const 1)
      simpa only [Int.mul_one,Int.sub_eq_add_neg,Int.add_comm] using x
    have g := ih.mul u
    rw [Int.mul_one] at g
    rw [funext (fallingStep k)]
    exact g

variable {Y X T : MS} {k j r : Nat} {A R : M} {i : Axis} {f g : Seq}

theorem Lead.sub (h : Lead X k A) (q : Lead Y k R) :
    Lead (fun n => minus (X n) (Y n)) k (minus A R) :=
  ⟨h.a.sub q.a,h.b.sub q.b,h.c.sub q.c,h.dd.sub q.dd⟩

theorem scaling (a : Int) (f : Seq) (h : Deg f k a) (Z : M) :
    Lead (fun n => scale (f n) Z) k (scale a Z) := by
  have l (b : Int) : Deg (fun n => f n*b) k (a*b) := h.mul (Deg.const b)
  exact ⟨l _,l _,l _,l _⟩

theorem zeroLead (k : Nat) : Lead (fun _ => diag 0 0) k (diag 0 0) := by
  have z : Deg (fun _ => 0) k 0 := by
    induction k with
    | zero => exact .const _
    | succ k ih => exact ih.extend
  exact ⟨z,z,z,z⟩

def liftCol (j : Nat) (i : Axis) : MS := fun n => scale (falling j n) (dual i)

theorem liftTop (j : Nat) (i : Axis) : Lead (liftCol j i) j (dual i) := by
  have t := scaling 1 (falling j) (fallingDeg j) (dual i)
  have e : scale 1 (dual i) = dual i := by simp only [scale, Int.one_mul]
  rw [e] at t
  exact t

theorem liftLow (h : j < k) (i : Axis) : Lead (liftCol j i) k (diag 0 0) := by
  have t := fallingDeg j
  have u : Deg (falling j) k 0 := by
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨_,p⟩ := liftBound t (show j≤k by omega)
      exact p.extend
  have v := scaling 0 (falling j) u (dual i)
  have z : scale 0 (dual i) = diag 0 0 := by simp only [scale, Int.zero_mul, diag]
  rw [z] at v
  exact v

theorem liftEval (T : MS) (j : Nat) (i : Axis) (n : Nat) :
    polar (liftCol j i n) (T n) =
      (fact j : Int) * ((choose n j : Int)*vector T n i) := by
  rw [liftCol,polarScale,polarDual,falling,Int.mul_assoc]
  rfl

def Representation (T : MS) (k : Nat) (i : Axis) (f : Seq) : Prop :=
  ∃ (X : MS) (A : M), Lead X k A ∧ polar A (elem i)=0 ∧
    ∀ n, polar (X n) (T n)=(fact k : Int)*f n

theorem Representation.scaleBy (s : Int) (a : Representation T k i f) :
    Representation T k i (fun n => s*f n) := by
  obtain ⟨X,A,p,u,v⟩ := a
  refine ⟨_,_,p.scalar s,?_,?_⟩
  · rw [polarScale,u,Int.mul_zero]
  · intro n
    change polar (scale s (X n)) (T n) = (fact k : Int)*(s*f n)
    rw [polarScale,v];ac_rfl

theorem Representation.plus (a : Representation T k i f) (b : Representation T k i g) :
    Representation T k i (fun n => f n+g n) := by
  obtain ⟨X,A,p,u,v⟩ := a
  obtain ⟨Y,R,q,w,z⟩ := b
  refine ⟨_,_,p.sub (q.scalar (-1)),?_,?_⟩
  · rw [polarSub,polarScale,u,w,Int.mul_zero,Int.sub_self]
  · intro n
    change polar (minus (X n) (scale (-1) (Y n))) (T n) = _
    rw [polarSub,polarScale,v,z,Int.neg_one_mul,Int.mul_add];omega

theorem repLow (a : Symbol.Low (vector T) k f) : Representation T k i f := by
  induction a with
  | zero =>
    refine ⟨_,_,zeroLead k,?_,?_⟩
    · simp only [polar, diag, Int.zero_mul, Int.sub_self, Int.add_zero]
    · intro n;simp only [polar, diag, Int.zero_mul, Int.sub_self, Int.add_zero, Int.mul_zero]
  | @gen v j lt =>
    let s := (seg j (k-j) : Int)
    have o : (fact k : Int) = (fact j : Int)*s := by
      have d := splitSeg j (k-j)
      rw [show j+(k-j)=k by omega] at d
      rw [d,Int.natCast_mul]
    refine ⟨_,_,(liftLow lt v).scalar s,?_,?_⟩
    · simp only [polar, scale, diag, Int.mul_zero, Int.zero_mul, Int.sub_self, Int.add_zero]
    · intro n
      change polar (scale s (liftCol j v n)) (T n)=(fact k : Int)*((choose n j : Int)*vector T n v)
      rw [polarScale,liftEval,o]
      ac_rfl
  | plus _ _ h g => exact h.plus g
  | scale c _ h => exact h.scaleBy c

theorem repOther (a : Symbol.Other (vector T) k i f) : Representation T k i f := by
  induction a with
  | low h => exact repLow h
  | same j ne =>
    refine ⟨_,_,liftTop k j,?_,liftEval T k j⟩
    rw [polarDual,valueElem]
    exact if_neg ne
  | plus _ _ h g => exact h.plus g
  | scale c _ h => exact h.scaleBy c

theorem Lead.nonzero (p : Lead X k A) (ne : polar A (elem i) ≠ 0) :
    ∃ n, nz (X n) := by
  apply Classical.byContradiction
  intro zero
  have h (n : Nat) : X n = diag 0 0 := by
    have t : ¬ nz (X n) := fun g => zero ⟨n,g⟩
    unfold nz at t
    apply ext <;> simp only [diag] <;> omega
  have e := p.same (zeroLead k) h
  rw [e] at ne
  simp only [polar, diag, Int.zero_mul, Int.sub_self, Int.add_zero, ne_eq, not_true_eq_false] at ne

theorem binomialToPolynomial {L N : Nat} (a : Symbol.BinomialRelation (vector T) L N) :
    ∃ X : MS, Bound X L ∧ (∃ n, nz (X n)) ∧ Vanishes T X N := by
  obtain ⟨k,i,c,z,kl,nc,oth,e⟩ := a
  obtain ⟨Y,A,q,u,v⟩ := repOther oth
  have l := ((liftTop k i).scalar c).sub q
  have m : polar (minus (scale c (dual i)) A) (elem i) ≠ 0 := by
    rw [polarSub,polarScale,polarDual,valueElem,u]
    simpa only [Symbol.unit, ↓reduceIte, Int.mul_one, Int.sub_zero, ne_eq] using nc
  refine ⟨_,Bound.grow ⟨_,l⟩ kl,l.nonzero m,?_⟩
  intro n hn
  change polar (minus (scale c (liftCol k i n)) (Y n)) (T n) = 0
  rw [polarSub,polarScale,liftEval,v,← e n hn,Symbol.raw]
  rw [Int.mul_left_comm c (fact k : Int),Int.sub_self]

end Mirror59.Pencil

namespace Mirror59.Pencil
variable {a q d L : Nat} {B T : MS} {b : Int}

theorem lambertBound (a q d : Nat) (hd : 0<d) :
    Bound (Gauge.atBlock a q d) d := by
  cases d with
  | zero => omega
  | succ d => exact ⟨_,Gauge.leadChain a q _ d⟩

/-- Full denominator bridge, using the genuine binomial relation
on exactly the finite interval needed for the four-row degree bound. -/
theorem finiteBridge
    (ha : 0<a) (hq : 0<q) (hd : 0<d) (pb : Block B b) (hb : b.natAbs=1)
    (bb : Bound B d) (nzT : ∀ n, nz (T n)) (move : Transit B (Gauge.atBlock a q d) T)
    (rel : Symbol.BinomialRelation (vector T) L (4*L+6*(2*d)+3)) :
    ∃ D : Nat, 0 < D ∧ ∀ n, q^n ∣ D * (row a q n).1 := by
  obtain ⟨X,x,w,u⟩ := binomialToPolynomial rel
  have space := extractSpace pb (Gauge.lambertBlock ha hq hd) bb
    (lambertBound a q d hd) nzT move x w u
  exact Gauge.bridge ha hq hd pb hb space

/-- Application of interpolation to an exponentially controlled matrix
transport. Every arithmetic, determinant and polynomial step below
is internal to the theorem; the analytic construction of the witnesses
from an affine continued fraction is a separate question. -/
theorem integralOfComparison {A : Nat}
    (ha : 0<a) (hq : 0<q) (hd : 0<d) (cop : Nat.Coprime a q)
    (pb : Block B b) (hb : b.natAbs=1) (bb : Bound B d) (nzT : ∀ n, nz (T n))
    (move : Transit B (Gauge.atBlock a q d) T)
    (hA : 0<A) (growth : ∀ n i, (vector T n i).natAbs ≤ A^(n+1))
    (U : Axis → Symbol.Poly Axis (2*d))
    (recurrence : ∀ n i, vector T (n+1) i = (U i).val n (vector T n))
    (i : Axis) (leading : ∀ j, 0 < j →
      (Symbol.topPower U j i).val (Symbol.unit i) ≠ 0) :
    q=1 := by
  obtain ⟨L,obs⟩ := Symbol.interpolate hA (show 0 < 2*d by omega) growth U recurrence i leading
  obtain ⟨D,pos,bd⟩ := finiteBridge ha hq hd pb hb bb nzT move obs
  exact rigidity (B:=D) hq cop (fun n => ⟨D,pos,Nat.le_refl _,bd n⟩)

end Mirror59.Pencil

/- Horner -/
namespace Mirror59.Pencil

abbrev Input := Axis → Int
abbrev Horner := Symbol.Poly Axis
variable {k d : Nat} {f : Seq} {a : Int}

theorem termForm (h : Deg f k a) (j : Axis) :
    ∃ P : Horner k, (∀ n x, P.val n x = f n*x j) ∧ (∀ x, P.top.val x = a*x j) := by
  induction h with
  | const b => exact ⟨.base (.scale b (.proj j)),fun _ _ => rfl,fun _ => rfl⟩
  | step b _ ih =>
    obtain ⟨P,p,q⟩ := ih
    refine ⟨.step P (.scale b (.proj j)),?_,q⟩
    intro n x
    simp only [Symbol.Poly.val,Symbol.Lin.val,p,Int.add_mul,Int.mul_assoc]
    rw [Int.add_comm]

theorem sumForm (P Q : Horner k) :
    ∃ R : Horner k, (∀ n x, R.val n x=P.val n x + Q.val n x) ∧
      (∀ x, R.top.val x=P.top.val x + Q.top.val x) := by
  induction P with
  | base u =>
    cases Q with
    | base v => exact ⟨.base (.plus u v),fun _ _ => rfl,fun _ => rfl⟩
  | step P u ih =>
    cases Q with
    | step Q v =>
      obtain ⟨R,w,t⟩ := ih Q
      refine ⟨.step R (.plus u v),?_,t⟩
      intro n x
      simp only [Symbol.Poly.val,Symbol.Lin.val,w,Int.mul_add]
      omega

def act (b : Int) (D C X : M) : M := scale b (mul (mul D X) C)

theorem actComponents (b : Int) (D C X : M) (i : Axis) :
    value (act b D C (elem 0)) i * value X 0 +
    value (act b D C (elem 1)) i * value X 1 +
    value (act b D C (elem 2)) i * value X 2 +
    value (act b D C (elem 3)) i * value X 3 =
    value (act b D C X) i := by
  rcases axisCases i with rfl|rfl|rfl|rfl <;>
    simp only [value, Fin.isValue, ↓reduceIte, act, scale, mul, elem, Symbol.unit, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, Fin.reduceEq, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_mul,
        Fin.zero_eq_one_iff, Int.zero_add] <;> grind only

theorem Lead.coord {X : MS} {A : M} (p : Lead X d A) (i : Axis) :
    Deg (fun n => value (X n) i) d (value A i) := by
  rcases axisCases i with rfl|rfl|rfl|rfl
  · exact p.a
  · exact p.b
  · exact p.c
  · exact p.dd

theorem hornerWitness {B C : MS} {D F : M} (b : Int)
    (p : Lead B d D) (q : Lead C d F) :
    ∃ U : Axis → Horner (2*d),
      (∀ i n X, (U i).val n (value X) = value (act b (B n) (C n) X) i) ∧
      (∀ i X, (U i).top.val (value X) = value (act b D F X) i) := by
  have witness (i j : Axis) :
      ∃ P : Horner (2*d),
        (∀ n x, P.val n x = value (act b (B n) (C n) (elem j)) i*x j) ∧
        (∀ x, P.top.val x = value (act b D F (elem j)) i*x j) := by
    have c : Lead (fun _ => elem j) 0 (elem j) :=
      ⟨Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
    have u := ((p.prod c).prod q).scalar b
    rw [Nat.add_zero,show d+d=2*d by omega] at u
    exact termForm (u.coord i) j
  have row (i : Axis) :
      ∃ P : Horner (2*d),
        (∀ n X, P.val n (value X) = value (act b (B n) (C n) X) i) ∧
        (∀ X, P.top.val (value X) = value (act b D F X) i) := by
    obtain ⟨a0,h0,g0⟩ := witness i 0
    obtain ⟨a1,h1,g1⟩ := witness i 1
    obtain ⟨a2,h2,g2⟩ := witness i 2
    obtain ⟨a3,h3,g3⟩ := witness i 3
    obtain ⟨A,u,v⟩ := sumForm a0 a1
    obtain ⟨E,w,t⟩ := sumForm A a2
    obtain ⟨R,z,o⟩ := sumForm E a3
    refine ⟨R,?_,?_⟩
    · intro n X
      rw [z,w,u,h0,h1,h2,h3,actComponents]
    · intro X
      rw [o,t,v,g0,g1,g2,g3,actComponents]
  exact ⟨fun i => Classical.choose (row i),
    fun i => (Classical.choose_spec (row i)).1,fun i => (Classical.choose_spec (row i)).2⟩

end Mirror59.Pencil

/- Controller -/
namespace Mirror59.Pencil

variable {a q d : Nat} {b w : Int} {B C T : MS} {A : M}

theorem Lead.adjugate (p : Lead B d A) : Lead (fun n => adj (B n)) d (adj A) := by
  refine ⟨p.dd,?_,?_,p.a⟩
  · simpa only [Int.neg_one_mul,adj] using p.b.scale (-1)
  · simpa only [Int.neg_one_mul,adj] using p.c.scale (-1)

theorem actScaled (c b : Int) (D F X : M) :
    act b D F (scale c X) = scale c (act b D F X) := by
  rw [act,act,mulScale,scaleMul,scaleScale,scaleScale,Int.mul_comm b c]

theorem actTwice (ad : det A = 0) (X : M) :
    act b (adj A) (diag w 0) (act b (adj A) (diag w 0) X) =
    scale (b*tr A*w) (act b (adj A) (diag w 0) X) := by
  have left : mul (adj A) (adj A) = scale (tr A) (adj A) := by
    unfold det at ad
    apply ext <;> simp only [mul,adj,scale,tr] <;> grind only
  have right : mul (diag w 0) (diag w 0) = scale w (diag w 0) := by simp only [mul, diag, Int.mul_zero,
      Int.add_zero, Int.zero_mul, scale]
  rw [act,act,mulScale,scaleMul,← mulAssoc (adj A) (mul (adj A) X),← mulAssoc,left,
    scaleMul,scaleMul,scaleMul,mulAssoc _ (diag w 0) (diag w 0),right,mulScale]
  simp only [scaleScale,Int.mul_left_comm,Int.mul_comm]

theorem repeatTop {U : Axis → Horner d}
    (h : ∀ i X, (U i).top.val (value X) = value (act b (adj A) (diag w 0) X) i)
    (ad : det A = 0) (an : A.a ≠ 0) (tn : tr A ≠ 0) (bn : b ≠ 0) (wn : w ≠ 0) :
    ∀ j, 0 < j → (Symbol.topPower U j 2).val (Symbol.unit 2) ≠ 0 := by
  let m := b*tr A*w
  let Y := act b (adj A) (diag w 0) (elem 2)
  have p (j : Nat) (i : Axis) :
      (Symbol.topPower U (j+1) i).val (Symbol.unit 2) = value (scale (m^j) Y) i := by
    induction j generalizing i with
    | zero =>
      rw [Symbol.topPower,Symbol.Lin.val_subst,Int.pow_zero]
      have v : scale 1 Y = Y := by simp only [scale, Int.one_mul]
      change (U i).top.val (Symbol.unit 2) = _
      rw [v,← funext (valueElem 2)]
      exact h i _
    | succ j ih =>
      rw [Symbol.topPower,Symbol.Lin.val_subst,funext ih]
      change (U i).top.val (value _) = _
      rw [h,actScaled]
      unfold Y
      rw [actTwice ad,scaleScale,Int.pow_succ]
  have mn : m ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero bn tn) wn
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    rw [p]
    have eq : value (scale (m^j) Y) 2 = m^j * (b * (A.a * w)) := by
      simp only [value, Fin.isValue, Fin.reduceEq, ↓reduceIte, scale, act, mul, adj, elem, Symbol.unit,
          Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero, diag, Y]
    rw [eq]
    exact Int.mul_ne_zero (Int.pow_ne_zero mn) (Int.mul_ne_zero bn (Int.mul_ne_zero an wn))

theorem transitPower (hb : b.natAbs=1) (db : ∀ n, det (B n)=b)
    (move : Transit B C T) (n : Nat) :
    T (n+1) = act b (adj (B n)) (C n) (T n) := by
  have unit : b*b=1 := by
    rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl <;> decide
  rw [act,mulAssoc,←move n,prodLeft,db,scaleScale,unit]
  simp only [scale, Int.one_mul]

theorem transitNZ {c : Int} (cc : Block C c) (move : Transit B C T) (seed : det (T 0) ≠ 0)
    (n : Nat) : nz (T n) := by
  have inv (k : Nat) : det (T k) ≠ 0 := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      have e := congrArg det (move k)
      rw [detMul,detMul,cc.2.1 k] at e
      intro h
      rw [h,Int.mul_zero] at e
      exact Int.mul_ne_zero ih cc.1 e.symm
  have h := inv n
  unfold det at h
  unfold nz
  grind only

/-- Integer rigidity of every exponentially controlled unimodular transfer.
Neither polynomial recurrences nor interpolation identities are assumptions. -/
theorem integralOfTransport {K : Nat}
    (ha : 0<a) (hq : 0<q) (hd : 0<d) (cop : Nat.Coprime a q)
    (pb : Lead B d A) (an : A.a ≠ 0) (tn : tr A ≠ 0)
    (hb : b.natAbs=1) (db : ∀n, det (B n)=b)
    (seed : det (T 0) ≠ 0) (move : Transit B (Gauge.atBlock a q d) T)
    (hK : 0<K) (growth : ∀ n i, (vector T n i).natAbs ≤ K^(n+1)) :
    q=1 := by
  have ad : det A=0 := pb.degreeDet.bounded (by omega) b.natAbs (fun n => by
    change (det (B n)).natAbs ≤ _
    rw [db] <;> exact Nat.le_refl _)
  have bn : b ≠ 0 := by omega
  have block : Block B b := ⟨bn,db,d,A,hd,pb,an,tn⟩
  have nzT := transitNZ (Gauge.lambertBlock ha hq hd) move seed
  let w := (Gauge.unitTerm a d)^d
  have wn : w ≠ 0 := by
    apply Int.pow_ne_zero
    unfold Gauge.unitTerm
    have pos := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hd) ha
    omega
  have lead : Lead (Gauge.atBlock a q d) d (diag w 0) := by
    cases d with
    | zero => omega
    | succ d => exact Gauge.leadChain _ _ _ _
  obtain ⟨U,e,h⟩ := hornerWitness b pb.adjugate lead
  refine integralOfComparison ha hq hd cop block hb ⟨_,pb⟩ nzT move hK growth U ?_ 2
    (repeatTop h ad an tn bn wn)
  intro n i
  unfold vector
  rw [e,←transitPower hb db move n]

end Mirror59.Pencil

/- Words -/
namespace Mirror59.Pencil.CF

/-- A pair (u,v) means the positive affine digit (u+1)+nv. -/
abbrev Letter := Nat × Nat
abbrev Word := List Letter
def moving (l : Letter) := if l.2 = 0 then 0 else 1
def cap (l : Letter) := l.1+2+l.2
def digit (l : Letter) (n : Nat) := l.1+1+n*l.2
def step (l : Letter) (n : Nat) : M := ⟨↑(digit l n),1,1,0⟩
def degree : Word → Nat
  | [] => 0
  | l::p => moving l + degree p
def norm : Word → Nat
  | [] => 1
  | l::p => cap l * norm p
def block : Word → MS
  | [],_ => diag 1 1
  | l::p,n => mul (step l n) (block p n)

def Bright (A : M) := 0<A.a ∧ 0≤A.b ∧ 0≤A.c ∧ 0≤A.d

theorem brightMul {A B : M} (h : Bright A) (k : Bright B) : Bright (mul A B) := by
  rcases h with ⟨ha,hb,hc,hd⟩
  rcases k with ⟨ka,kb,kc,kd⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos ha ka) (Int.mul_nonneg hb kc)
  · exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt ha) kb) (Int.mul_nonneg hb kd)
  · exact Int.add_nonneg (Int.mul_nonneg hc (Int.le_of_lt ka)) (Int.mul_nonneg hd kc)
  · exact Int.add_nonneg (Int.mul_nonneg hc kb) (Int.mul_nonneg hd kd)

theorem stepLead (l : Letter) : ∃ A, Bright A ∧ Lead (step l) (moving l) A := by
  by_cases h : l.2=0
  · have e : step l = fun _ : Nat => (⟨↑(l.1+1),1,1,0⟩ : M) := by
      funext n
      simp only [step, digit, h, Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.cast_ofNat_Int]
    rw [e, moving, if_pos h]
    exact ⟨_,by simp only [Bright, Int.natCast_add, Int.cast_ofNat_Int, Int.succ_ofNat_pos,
        Int.zero_le_ofNat, Std.le_refl, and_self],Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  · rw [moving, if_neg h]
    refine ⟨diag l.2 0,by simp only [Bright, diag, Int.natCast_pos, Std.le_refl, and_self, and_true];omega,?_,(Deg.const _).extend,
      (Deg.const _).extend,(Deg.const _).extend⟩
    have e : (fun n => (step l n).a) =
        fun n : Nat => ((l.1+1 : Nat):Int) + (n:Int)*l.2 := by
      funext n
      simp only [step, digit, Int.natCast_add, Int.cast_ofNat_Int, Int.natCast_mul]
    rw [e];exact .step _ (.const _)

theorem blockLead (p : Word) : ∃ A, Bright A ∧ Lead (block p) (degree p) A := by
  induction p with
  | nil => exact ⟨diag 1 1,by simp only [Bright, diag, Int.reduceLT, Std.le_refl, Int.zero_le_ofNat,
      and_self],Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  | cons l p ih =>
    obtain ⟨A,x,f⟩ := stepLead l
    obtain ⟨B,y,g⟩ := ih
    exact ⟨_,brightMul x y,f.prod g⟩

theorem blockDet (p : Word) : ∃ b : Int, b.natAbs=1 ∧ ∀ n, det (block p n)=b := by
  induction p with
  | nil => exact ⟨1,rfl,fun n => by simp only [det, block, diag, Int.mul_one, Int.mul_zero, Int.sub_zero]⟩
  | cons l p ih =>
    obtain ⟨b,h,j⟩ := ih
    refine ⟨-b,by omega,fun n => ?_⟩
    rw [block,detMul,j]
    simp only [det, step, Int.mul_zero, Int.mul_one, Int.zero_sub, Int.reduceNeg, Int.neg_one_mul]

theorem digitBounds (l : Letter) (n : Nat) :
    (n+1)^(moving l) ≤ digit l n ∧ digit l n+1 ≤ cap l * (n+1)^(moving l) := by
  by_cases h : l.2=0
  · simp only [moving, h, ↓reduceIte, Nat.pow_zero, digit, Nat.mul_zero, Nat.add_zero, Nat.le_add_left,
      cap, Nat.mul_one, Std.le_refl, and_self]
  · have k := Nat.mul_le_mul_left n (show 1≤l.2 by omega)
    have b := Nat.mul_le_mul_left n (show l.2≤cap l by unfold cap;omega)
    simp only [moving,if_neg h,Nat.pow_one,digit,Nat.mul_add,Nat.mul_one,Nat.mul_comm (cap l) n]
    unfold cap at *
    omega

def Ordered (A : M) := 0<A.c ∧ 0≤A.d ∧ A.d≤A.c

theorem stepBounds {A : M} (h : Ordered A) (l : Letter) (n : Nat) :
    Ordered (mul A (step l n)) ∧ A.c.natAbs * (n+1)^moving l ≤ (mul A (step l n)).c.natAbs ∧
    (mul A (step l n)).c.natAbs ≤ A.c.natAbs * (cap l * (n+1)^moving l) := by
  obtain ⟨lo,hi⟩ := digitBounds l n
  rcases h with ⟨hc,hd,dc⟩
  have h1 : 1 ≤ digit l n := by unfold digit;omega
  have sl := Int.mul_le_mul_of_nonneg_left
    (show (1:Int)≤(digit l n:Int) by omega) (Int.le_of_lt hc)
  have u := Nat.mul_le_mul_left A.c.natAbs lo
  have v := Nat.mul_le_mul_left A.c.natAbs hi
  rw [Nat.mul_add,Nat.mul_one] at v
  have eq := Int.natAbs_mul A.c (digit l n : Int)
  simp only [Int.natAbs_natCast] at eq
  simp only [Ordered,mul,step,Int.mul_one,Int.mul_zero,Int.add_zero] at *
  omega

theorem blockBounds {A : M} (h : Ordered A) (p : Word) (n : Nat) :
    Ordered (mul A (block p n)) ∧ A.c.natAbs * (n+1)^degree p ≤ (mul A (block p n)).c.natAbs ∧
    (mul A (block p n)).c.natAbs ≤ A.c.natAbs * (norm p * (n+1)^degree p) := by
  induction p generalizing A with
  | nil =>
    have e : mul A (diag 1 1) = A := by simp only [mul, diag, Int.mul_one, Int.mul_zero, Int.add_zero,
        Int.zero_add]
    simpa only [block, e, degree, Nat.pow_zero, Nat.mul_one, Std.le_refl, norm, and_self, and_true] using h
  | cons l p ih =>
    rw [block,←mulAssoc,degree,norm,Nat.pow_add]
    obtain ⟨f,g,k⟩ := stepBounds h l n
    obtain ⟨s,t,u⟩ := ih f
    refine ⟨s,?_,?_⟩
    · rw [←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ g) t
    · refine Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_right _ k) ?_)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])

end Mirror59.Pencil.CF

/- Denominator -/
namespace Mirror59.Pencil.CF

/-- The first denominator dominates the second, and the entire pair
is advanced by the actual positive affine word in forward order. -/
structure Prefix (p : Word) (W : MS) : Prop where
  start : Ordered (W 0)
  unit : (det (W 0)).natAbs=1
  advance : ∀ n, W (n+1) = mul (W n) (block p n)

variable {d k : Nat} {p : Word} {W : MS}

theorem group (hd : 0<d) (hk : k≤d) (n : Nat) :
    (n+1)^k ≤ seg (d*n) k ∧ seg (d*n) k ≤ (d*(n+1))^k := by
  induction k with
  | zero => simp only [Nat.pow_zero, seg, Std.le_refl, and_self]
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    rw [seg,Nat.pow_succ,Nat.pow_succ]
    have b := Nat.mul_le_mul_right n hd
    have c : 1*n ≤ d*n := b
    rw [Nat.one_mul] at c
    exact ⟨Nat.mul_le_mul x (by omega),Nat.mul_le_mul y (by rw [Nat.mul_succ];omega)⟩

theorem Prefix.range (h : Prefix p W) (hp : 0<degree p) (n : Nat) :
    Ordered (W n) ∧ fact (degree p*n) ≤ (W n).c.natAbs * ((degree p)^degree p)^n ∧
    (W n).c.natAbs ≤ (W 0).c.natAbs * (norm p)^n * fact (degree p*n) := by
  induction n with
  | zero =>
    have first := h.start
    have one := first.1
    simp only [Nat.mul_zero,fact,Nat.pow_zero,Nat.mul_one]
    exact ⟨first,by omega,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨o,lo,hi⟩ := ih
    obtain ⟨s,u,v⟩ := blockBounds o p n
    obtain ⟨j,k⟩ := group hp (Nat.le_refl _) n
    rw [Nat.mul_pow] at k
    rw [h.advance,Nat.mul_succ,splitSeg,Nat.pow_succ _ n,Nat.pow_succ (norm p) n]
    refine ⟨s,?_,?_⟩
    · refine Nat.le_trans (Nat.mul_le_mul lo k) ?_
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ u)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · refine Nat.le_trans v (Nat.le_trans (Nat.mul_le_mul hi (Nat.mul_le_mul_left _ j)) ?_)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

theorem Prefix.unimodular (h : Prefix p W) (n : Nat) : (det (W n)).natAbs=1 := by
  obtain ⟨b,u,e⟩ := blockDet p
  induction n with
  | zero => exact h.unit
  | succ n ih => rw [h.advance,detMul,e,Int.natAbs_mul,u,ih]

def H : M := ⟨1,1,1,-1⟩
def pad (a q m : Nat) : M := mul H (Gauge.chain a q 0 m)
def comp (X Y : M) : M := scale (det X) (mul (adj X) Y)
def matchAt (W : MS) (a q d : Nat) : MS :=
  fun n => comp (W n) (pad a q (d*n))

theorem compRight (X Y : M) (u : (det X).natAbs=1) : mul X (comp X Y) = Y := by
  have unit : det X * det X=1 := by
    rcases (show det X=1 ∨ det X= -1 by omega) with e|e <;> rw [e] <;> decide
  rw [comp,mulScale,←mulAssoc,mulAdj,diagByMul,scaleScale,unit]
  simp only [scale, Int.one_mul]

theorem Prefix.transfer (h : Prefix p W) (a q : Nat) :
    Transit (block p) (Gauge.atBlock a q (degree p)) (matchAt W a q (degree p)) := by
  intro n
  have x : ∀ k, mul (W k) (matchAt W a q (degree p) k) = pad a q (degree p*k) :=
    fun k => compRight _ _ (h.unimodular k)
  have y : mul (W n) (mul (block p n) (matchAt W a q (degree p) (n+1))) =
      mul (W n) (mul (matchAt W a q (degree p) n) (Gauge.atBlock a q (degree p) n)) := by
    rw [←mulAssoc,←h.advance,x,←mulAssoc,x]
    unfold pad Gauge.atBlock
    rw [Nat.mul_succ,Gauge.join,Nat.zero_add,mulAssoc]
  have g := congrArg (mul (adj (W n))) y
  rw [prodLeft,prodLeft] at g
  have un := h.unimodular n
  exact cancelScale (by omega) g

theorem Prefix.seed (h : Prefix p W) (a q d : Nat) : det (matchAt W a q d 0) ≠ 0 := by
  have e := congrArg det (compRight (W 0) (pad a q (d*0)) h.unit)
  rw [detMul,Nat.mul_zero] at e
  have f : det (pad a q 0) = -2 := rfl
  intro z
  unfold matchAt at z
  rw [Nat.mul_zero] at z
  rw [f,z,Int.mul_zero] at e
  contradiction

end Mirror59.Pencil.CF

/- Crossed -/
namespace Mirror59.Pencil.CF
variable {a q d K n v : Nat} {u : Int}

/-- Both regular and scaled Lambert columns will be estimated around
one and the same rational center, chosen anew for each comparison. -/
def Close (X : M) (u : Int) (v R F : Nat) : Prop :=
    (X.a*v-X.c*u).natAbs*F ≤ R*v ∧ (X.b*v-X.d*u).natAbs*F ≤ R*v

theorem determinantError {P Q U V : Int} {F N L D E J : Nat}
    (hv : 0<v) (hF : 0<F) (hN : 0<N)
    (hL : F≤N*L) (hJ : N≤J*F) (hQ : Q.natAbs ≤ N) (hV : V.natAbs ≤ D*F)
    (first : (P*v-Q*u).natAbs*N ≤ 2*v) (second : (U*v-V*u).natAbs*F ≤ E*v) :
    (P*V-Q*U).natAbs ≤ 2*D*L+E*J := by
  have x : (P*v-Q*u).natAbs*V.natAbs ≤ (2*D*L)*v := by
    apply Nat.le_of_mul_le_mul_right _ hN
    rw [Nat.mul_right_comm]
    refine Nat.le_trans (Nat.mul_le_mul first hV)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hL)) ?_)
    exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
  have y : (U*v-V*u).natAbs*Q.natAbs ≤ (E*J)*v := by
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_right_comm]
    refine Nat.le_trans (Nat.mul_le_mul second (Nat.le_trans hQ hJ)) ?_
    exact Nat.le_of_eq (by simp only [Nat.mul_comm,Nat.mul_left_comm])
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.add_mul]
  have e : (P*V-Q*U)*(v:Int) = (P*v-Q*u)*V - (U*v-V*u)*Q := by grind only
  have h := Int.natAbs_sub_le ((P*v-Q*u)*V) ((U*v-V*u)*Q)
  rw [←e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul] at h
  exact Nat.le_trans h (Nat.add_le_add x y)

theorem padBound (a q m : Nat) :
    (pad a q m).c.natAbs ≤ (2*a+q)^m * fact m ∧
    (pad a q m).d.natAbs ≤ (2*a+q)^m * fact m := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ m ih =>
    have e : pad a q (m+1)=mul (pad a q m) (Gauge.digit a q m) := by
      rw [pad,pad,Gauge.chain,mulAssoc,Nat.zero_add]
    rw [e,Nat.pow_succ,fact,Nat.mul_mul_mul_comm]
    have lb : (2*m+1)*a+q ≤ (2*a+q)*(m+1) := by
      rw [Nat.mul_add,Nat.add_mul _ _ m,Nat.mul_one,Nat.add_mul, Nat.one_mul,
        Nat.mul_assoc 2 m,Nat.mul_assoc 2 a,Nat.mul_comm m a]
      omega
    let X := pad a q m
    let T := (2*a+q)^m * fact m
    constructor
    · change (X.c*(((2*m+1)*a:Nat):Int)+X.d*(q:Int)).natAbs ≤ _
      have s := Int.natAbs_add_le (X.c*(((2*m+1)*a:Nat):Int)) (X.d*(q:Int))
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at s
      apply Nat.le_trans s
      apply Nat.le_trans _ (Nat.mul_le_mul_left T lb)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ih.1) (Nat.mul_le_mul_right _ ih.2)
    · change (X.c*(q:Int)+X.d*0).natAbs ≤ _
      rw [Int.mul_zero,Int.add_zero,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul ih.1 (by omega)

theorem crossed {X Y : M} {F L D E J : Nat}
    (o : Ordered X) (h : (det X).natAbs=1) (hv : 0<v) (hF : 0<F)
    (hL : F≤X.c.natAbs*L) (hJ : X.c.natAbs≤J*F)
    (hc : Y.c.natAbs≤D*F) (hd : Y.d.natAbs≤D*F)
    (first : Close X u v 2 X.c.natAbs) (second : Close Y u v E F) (i : Axis) :
    (value (comp X Y) i).natAbs ≤ 2*D*L+E*J := by
  rcases o with ⟨xc,xd,xd'⟩
  have p : 0 < X.c.natAbs := by omega
  have j : X.d.natAbs ≤ X.c.natAbs := by omega
  have l := Nat.le_refl X.c.natAbs
  have inv (p q : Int) : (p-q).natAbs = (q-p).natAbs := by omega
  rcases axisCases i with rfl|rfl|rfl|rfl <;>
    simp only [value, Fin.isValue, ↓reduceIte, comp, scale, mul, adj, Int.natAbs_mul, h, Nat.one_mul,
        ge_iff_le, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.reduceEq]
  · rw [Int.neg_mul,←Int.sub_eq_add_neg,inv]
    exact determinantError hv hF p hL hJ j hc first.2 second.1
  · rw [Int.neg_mul,←Int.sub_eq_add_neg,inv]
    exact determinantError hv hF p hL hJ j hd first.2 second.2
  · rw [Int.neg_mul,Int.add_comm,←Int.sub_eq_add_neg]
    exact determinantError hv hF p hL hJ l hc first.1 second.1
  · rw [Int.neg_mul,Int.add_comm,←Int.sub_eq_add_neg]
    exact determinantError hv hF p hL hJ l hd first.1 second.2

end Mirror59.Pencil.CF

/- Regular -/
namespace Mirror59.Pencil.CF

variable {a q d K : Nat} {W : MS} {p : Word}

/-- Simultaneous regular and Lambert approximation inequalities at
m=dn. The rational centers may vary with n, so one global real
point satisfying stricter inequalities is sufficient by density. -/
def Approx (a q d K : Nat) (W : MS) : Prop :=
   ∀ n, ∃ u : Int, ∃ v : Nat, 0<v ∧ Close (W n) u v 2 (W n).c.natAbs ∧
     Close (pad a q (d*n)) u v (K^(d*n+1)) (fact (d*n))

theorem posFact (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem combineRates (S D J K d n : Nat) (M : Nat)
    (x : D^d * d^d ≤ M) (y : K^d * S ≤ M) (z : 2 + K*J ≤ M) :
    2*D^(d*n)*(d^d)^n + K^(d*n+1)*(J*S^n) ≤ M^(n+1) := by
  have u := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left x n)
  have v := Nat.mul_le_mul_left (K*J) (Nat.pow_le_pow_left y n)
  rw [Nat.mul_pow] at u v
  rw [Nat.pow_mul D,Nat.pow_succ K,Nat.pow_mul K,Nat.pow_succ M]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ z)
  rw [Nat.mul_comm _ (2+_),Nat.add_mul]
  exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))
    (Nat.add_le_add u v)

theorem growth (hp : 0<degree p) (h : Prefix p W) (f : Approx a q (degree p) K W) :
    ∃ R : Nat, 0<R ∧ ∀ n i, (vector (matchAt W a q (degree p)) n i).natAbs ≤ R^(n+1) := by
  let d := degree p
  let R := (2*a+q)^d * d^d + K^d * norm p + (2 + K*(W 0).c.natAbs)
  refine ⟨R,by unfold R;omega,?_⟩
  intro n i
  obtain ⟨l,u,v⟩ := h.range hp n
  obtain ⟨b,t,x,y,z⟩ := f n
  obtain ⟨j,k⟩ := padBound a q (degree p*n)
  have s := crossed l (h.unimodular n) x (posFact _) u v j k y z i
  apply Nat.le_trans s
  exact combineRates (norm p) (2*a+q) (W 0).c.natAbs K d n R (by unfold R;omega)
    (by unfold R;omega) (by unfold R;omega)

/-- If a regular affine word (with at least one moving digit) and a
scaled Lambert chain satisfy the elementary common-point error
bounds, then the Lambert spacing a/q is integral. -/
theorem integralOfRegular (ha : 0<a) (hq : 0<q) (cop : Nat.Coprime a q)
    (hp : 0<degree p) (h : Prefix p W) (f : Approx a q (degree p) K W) :
    q=1 := by
  obtain ⟨A,b,g⟩ := blockLead p
  obtain ⟨e,u,m⟩ := blockDet p
  obtain ⟨R,r,j⟩ := growth hp h f
  have an : A.a ≠ 0 := Int.ne_of_gt b.1
  have tn : tr A ≠ 0 := Int.ne_of_gt (Int.add_pos_of_pos_of_nonneg b.1 b.2.2.2)
  exact integralOfTransport ha hq hp cop g an tn u m (h.seed a q (degree p))
    (h.transfer a q) r j

end Mirror59.Pencil.CF

/- Taylor -/
namespace Mirror59.Pencil.Taylor

/-- Ratio num a b n / den a n is the Taylor sum of exp(b/a) to order n. -/
def num (a b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => a*(n+1)*num a b n + b^(n+1)
def den (a n : Nat) := a^n * fact n
theorem denStep (a n : Nat) : den a (n+1)=a*(n+1)*den a n := by
  simp only [den,Nat.pow_succ,fact,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem posDen {a : Nat} (ha : 0<a) (n : Nat) : 0<den a n :=
  Nat.mul_pos (Nat.pow_pos ha) (CF.posFact n)

theorem numInc {a : Nat} (ha : 0<a) (b : Nat) {m n : Nat} (h : m≤n) :
    num a b m ≤ num a b n := by
  induction n with
  | zero => rw [show m=0 by omega] <;> exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e] <;> exact Nat.le_refl _
    rw [num]
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha (by omega))) (Nat.le_add_right _ _))

def ceiling (a b : Nat) := num a b (2*b) + b^(2*b)
theorem numBound {a : Nat} (ha : 0<a) (b n : Nat) : num a b n ≤ ceiling a b * den a n := by
  have atStart : ceiling a b ≤ ceiling a b * den a (2*b) :=
    Nat.le_mul_of_pos_right _ (posDen ha _)
  by_cases hn : n ≤ 2*b
  · apply Nat.le_trans (numInc ha b hn)
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (posDen ha _))
    exact Nat.le_add_right _ _
  have claim (j : Nat) :
      num a b (2*b+j) + b^(2*b+j) ≤ ceiling a b * den a (2*b+j) := by
    induction j with
    | zero => exact atStart
    | succ j ih =>
      rw [Nat.add_succ,num,denStep,Nat.pow_succ]
      have u : 2*b ≤ a*(2*b+j+1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ ha)
      have s := Nat.mul_le_mul_left (b^(2*b+j)) u
      rw [Nat.mul_left_comm, Nat.two_mul, Nat.mul_comm _ (a*_)] at s
      rw [Nat.mul_left_comm (ceiling a b)]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ ih)
      rw [Nat.mul_add (a*_),Nat.add_assoc]
      exact Nat.add_le_add_left s _
  have l := claim (n-2*b)
  rw [Nat.add_sub_of_le (by omega)] at l
  exact Nat.le_trans (Nat.le_add_right _ _) l

theorem segStep (n m : Nat) : (n+1)*seg (n+1) m = (n+m+1)*seg n m := by
  induction m with
  | zero => simp only [seg, Nat.mul_one, Nat.add_zero]
  | succ m ih =>
    rw [seg,←Nat.mul_assoc,ih,seg,show n+1+(m+1)=n+(m+1)+1 by omega]
    simp only [Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem segMono {n k : Nat} (h : n≤k) (m : Nat) : seg n m ≤ seg k m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [seg,seg]
    exact Nat.mul_le_mul ih (by omega)

theorem segJoin (n m k : Nat) : seg n (m+k) = seg n m * seg (n+m) k := by
  induction k with
  | zero => simp only [Nat.add_zero, seg, Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ,seg,ih,seg,Nat.add_assoc,Nat.mul_assoc,Nat.add_assoc]

/-- The numerator of the signed beta-integral coefficient, with
the first 2m+1 terms deleted exactly and the sign not yet applied. -/
def coeff (m n : Nat) := if n≤2*m then 0 else seg (n-(2*m+1)) m

theorem coeffBound (m k : Nat) : fact m * coeff m (2*m+k) ≤ seg k (2*m) := by
  unfold coeff
  split
  · simp only [Nat.mul_zero, Nat.zero_le]
  · rw [Nat.mul_comm,show 2*m=m+m by omega,segJoin]
    have z := splitSeg 0 m
    rw [Nat.zero_add,fact,Nat.one_mul] at z
    rw [z]
    exact Nat.mul_le_mul (segMono (by omega) m) (segMono (Nat.zero_le _) m)

def remSum (a b m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a*(n+1)*remSum a b m n + coeff m (n+1)*b^(n+1)

theorem remZero (a b m n : Nat) (h : n ≤ 2*m) : remSum a b m n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [remSum, ih (by omega), Nat.mul_zero, coeff, h, ↓reduceIte, Nat.zero_mul,
      Nat.add_zero]

theorem remBound (a b m k : Nat) :
    fact m * remSum a b m (2*m+k) ≤ b^(2*m) * seg k (2*m) * num a b k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,remZero _ _ _ _ (Nat.le_refl _),Nat.mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.add_succ,remSum,num,Nat.mul_add (fact m),Nat.mul_add (_ * seg _ _)]
    apply Nat.add_le_add
    · rw [Nat.mul_left_comm]
      refine Nat.le_trans (Nat.mul_le_mul_left _ ih) ?_
      have h := segStep k (2*m)
      rw [Nat.add_comm k (2*m)] at h
      exact Nat.le_of_eq (by
        calc
          _ = a * b^(2*m) * ((2*m+k+1)*seg k (2*m)) * num a b k := by
            simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _ = _ := by rw [←h];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · rw [←Nat.mul_assoc,Nat.add_assoc (2*m) k,Nat.pow_add]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (coeffBound m (k+1))) ?_
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm])

theorem uniform {a : Nat} (ha : 0<a) (b m n : Nat) :
    fact m * remSum a b m n ≤ b^(2*m) * ceiling a b * den a n := by
  by_cases h : n≤2*m
  · simp only [remZero _ _ _ _ h, Nat.mul_zero, Nat.zero_le]
  let k := n-2*m
  have e : n=2*m+k := by unfold k;omega
  rw [e]
  have w := Nat.le_trans (remBound a b m k) (Nat.mul_le_mul_left _ (numBound ha b k))
  refine Nat.le_trans w ?_
  have t := Nat.pow_le_pow_right ha (show k≤2*m+k by omega)
  unfold den
  rw [Nat.add_comm (2*m) k,splitSeg]
  rw [Nat.add_comm (2*m) k] at t
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)))
    (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))

end Mirror59.Pencil.Taylor

/- Beta -/
namespace Mirror59.Pencil.Taylor

theorem coeffStep (m n : Nat) :
    coeff (m+2) (n+2) + (4*m+6)*coeff (m+1) (n+2) = (n+1)*(n+2)*coeff m n := by
  by_cases h : n≤2*m
  · have h1 : n+2 ≤ 2*(m+1) := by omega
    have h2 : n+2 ≤ 2*(m+2) := by omega
    simp only [coeff, h2, ↓reduceIte, h1, Nat.mul_zero, Nat.add_zero, h]
  let k := n-(2*m+1)
  have e : n=2*m+1+k := by unfold k;omega
  have e0 : coeff m n=seg k m := by rw [coeff,if_neg h]
  have e1 : coeff (m+1) (n+2)=seg k (m+1) := by
    rw [coeff,if_neg (by omega),show n+2-(2*(m+1)+1)=k by omega]
  have e2 : coeff (m+2) (n+2) = k*(k-1)*seg k m := by
    by_cases hk : k ≤ 1
    · rw [coeff,if_pos (by omega),show k-1=0 by omega,Nat.mul_zero,Nat.zero_mul]
    · rw [coeff,if_neg (by omega),show n+2-(2*(m+2)+1)=k-2 by omega,
        Nat.add_comm m 2,segJoin,show k-2+2=k by omega]
      rw [seg,seg,seg,Nat.one_mul,show k-2+1=k-1 by omega,show k-2+2=k by omega,Nat.mul_comm k]
  rw [e0,e1,e2,seg]
  have j : k*(k-1)+(4*m+6)*(k+(m+1))=(n+1)*(n+2) := by
    rw [e]
    cases k <;> simp only [Nat.zero_mul,Nat.add_sub_cancel] <;> grind only
  rw [←j];grind only

theorem combine (p r x y u v t : Nat) :
    p*x + u*t + r*(p*y+v*t) = p*(x+r*y)+(u+r*v)*t := by grind only

theorem unroll (a b m n : Nat) :
    remSum a b m (n+1) = a*(n+1)*remSum a b m n + coeff m (n+1)*b^(n+1) := rfl

theorem remStep (a b m n : Nat) :
    remSum a b (m+2) (n+2)+(4*m+6)*remSum a b (m+1) (n+2) =
    b^2*(n+1)*(n+2)*remSum a b m n := by
  induction n with
  | zero =>
    rw [remZero a b (m+2) _ (by omega),remZero a b (m+1) _ (by omega),remSum]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  | succ n ih =>
    rw [Nat.succ_add,unroll a b (m+2) (n+2),unroll a b (m+1) (n+2),combine,ih]
    rw [show n+2+1=n+1+2 by omega,coeffStep,unroll a b m n,Nat.pow_add b (n+1)]
    rw [Nat.mul_add (b^2*(n+1+1)*_),show (n+2).succ=n+1+2 by rfl,show n+1+1=n+2 by rfl]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem segTop (n k : Nat) : seg n k ≤ (n+k)^k := by
  induction k with
  | zero => simp only [seg, Nat.add_zero, Nat.pow_zero, Std.le_refl]
  | succ k ih =>
    rw [seg,Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) _)) (Nat.le_refl _)

theorem coeffSmall (m n : Nat) : coeff m n ≤ (2^m)^n := by
  unfold coeff
  split
  · exact Nat.zero_le _
  · apply Nat.le_trans (segTop _ _)
    rw [←Nat.pow_mul,Nat.mul_comm m n,Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have z : n < 2^n := Nat.lt_two_pow_self
    omega

end Mirror59.Pencil.Taylor

/- Tail -/
namespace Mirror59.Pencil.Taylor

def Small (f : Seq) := ∃ A : Nat, ∀ n, 2≤n → (f n).natAbs ≤ A^n

theorem natBase {x n : Nat} (hn : 0<n) : x≤x^n := by
  by_cases e : x=0
  · rw [e];exact Nat.zero_le _
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<x by omega) hn

theorem addEstimate {a b n : Nat} (hn : 0<n) :
    a^n+b^n ≤ (2*(a+b))^n := by
  have u := Nat.pow_le_pow_left (Nat.le_add_right a b) n
  have v := Nat.pow_le_pow_left (Nat.le_add_left b a) n
  rw [Nat.mul_pow]
  refine Nat.le_trans (Nat.add_le_add u v) ?_
  rw [←Nat.two_mul]
  exact Nat.mul_le_mul_right _ (natBase hn)

variable {f g : Seq}
theorem Small.plus (s : Small f) (t : Small g) : Small (fun n => f n + g n) := by
  obtain ⟨A,u⟩ := s
  obtain ⟨B,v⟩ := t
  refine ⟨2*(A+B),fun n h => ?_⟩
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans
    (Nat.add_le_add (u n h) (v n h)) (addEstimate (by omega)))

theorem Small.times (s : Small f) (c : Int) : Small (fun n => c * f n) := by
  obtain ⟨A,u⟩ := s
  refine ⟨c.natAbs*A,fun n h => ?_⟩
  change (c * f n).natAbs ≤ _
  rw [Nat.mul_pow,Int.natAbs_mul]
  exact Nat.mul_le_mul (natBase (by omega)) (u n h)

def correction (a b m n : Nat) :=
  a*n*(coeff m (n-1)*b^(n-1)) + coeff m n * b^n

theorem twoStep (a b m n : Nat) :
    remSum a b m (n+2) = a^2*(n+1)*(n+2)*remSum a b m n + correction a b m (n+2) := by
  unfold correction
  rw [remSum,remSum,show n+2-1=n+1 by omega,show n+1+1=n+2 by rfl]
  grind only

theorem tailSmall (a b m : Nat) : Small (fun n => (correction a b m n:Int)) := by
  let D := 2^m*(b+1)
  refine ⟨2*(a*2*D+D), fun n h => ?_⟩
  have v (j : Nat) (hj : j≤n) : coeff m j * b^j ≤ D^n := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (show 0<D by
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) hj)
    unfold D
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (coeffSmall _ _) (Nat.pow_le_pow_left (by omega) _)
  change ((correction a b m n : Nat) : Int).natAbs ≤ _
  rw [Int.natAbs_natCast,correction]
  refine Nat.le_trans ?_ (addEstimate (by omega))
  rw [Nat.mul_pow,Nat.mul_pow a]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (natBase (by omega))
    (Nat.le_of_lt Nat.lt_two_pow_self)) (v _ (by omega))) (v _ (by omega))

def F (a q m n : Nat) :=
  (CF.pad a q m).c * num a (2*q) n - (CF.pad a q m).a * den a n
def G (a q m n : Nat) :=
  (2:Int)^m * F a q m n
def beta (a q m n : Nat) := (-(a:Int))^m * remSum a (2*q) m n
def remainder (a q m n : Nat) := G a q m n - beta a q m n

theorem padStep (a q m : Nat) :
    CF.pad a q (m+1) = mul (CF.pad a q m) (Gauge.digit a q m) := by
  rw [CF.pad,CF.pad,Gauge.chain,mulAssoc,Nat.zero_add]

theorem linearG (a q m n : Nat) :
    G a q (m+2) n = (4*(m:Int)+6)*a * G a q (m+1) n + (2*(q:Int))^2 * G a q m n := by
  unfold G F
  rw [padStep a q (m+1),padStep a q m,Int.pow_succ,Int.pow_succ]
  simp only [mul,Gauge.digit,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind only

theorem linearBeta (a q m n : Nat) :
    beta a q (m+2) (n+2) = (4*(m:Int)+6)*a * beta a q (m+1) (n+2)
      + (2*(q:Int))^2 * (beta a q m (n+2) - (-(a:Int))^m*correction a (2*q) m (n+2)) := by
  have h := congrArg Int.ofNat (remStep a (2*q) m n)
  have j := congrArg Int.ofNat (twoStep a (2*q) m n)
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_add,Int.natCast_one,
    Int.natCast_pow] at h j
  unfold beta
  rw [Int.pow_succ,Int.pow_succ]
  grind only

theorem remainderStep (a q m n : Nat) (hn : 2≤n) :
    remainder a q (m+2) n = (4*(m:Int)+6)*a * remainder a q (m+1) n
      + (2*(q:Int))^2 * remainder a q m n +
      (2*(q:Int))^2 * (-(a:Int))^m * correction a (2*q) m n := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
  rw [h,Nat.add_comm 2 k]
  unfold remainder
  rw [linearG,linearBeta];grind only

end Mirror59.Pencil.Taylor

/- Small -/
namespace Mirror59.Pencil.Taylor

theorem startRemainder (a q n : Nat) : remainder a q 0 n = 0 := by
  have eq : num a (2*q) n = den a n + remSum a (2*q) 0 n := by
    induction n with
    | zero => simp only [num, den, Nat.pow_zero, fact, Nat.mul_one, remSum, Nat.add_zero]
    | succ n ih =>
      rw [num,ih,denStep,remSum,Nat.mul_add (a*_)]
      simp only [Nat.add_assoc, coeff, Nat.mul_zero, Nat.le_zero_eq, Nat.add_eq_zero_iff, Nat.succ_ne_self,
          and_false, ↓reduceIte, seg, Nat.one_mul]
  have h : CF.pad a q 0 = CF.H := by simp only [CF.pad, mul, Gauge.chain, diag, Int.mul_one, Int.mul_zero,
      Int.add_zero, Int.zero_add]
  simp only [remainder, G, Int.pow_zero, F, h, CF.H, Int.reduceNeg, eq, Int.natCast_add, Int.one_mul, beta]
  omega

theorem coeffOne (k : Nat) : coeff 1 (k+2) = k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [coeff,if_neg (by omega),show k+1+2-(2*1+1)=k by omega]
    simp only [seg, Nat.zero_add, Nat.one_mul]

theorem secondRemainder (a q n : Nat) (hn : 0<n) :
    remainder a q 1 n = -(2*(q:Int))^(n+1) := by
  have h : CF.pad a q 1 = ⟨(a:Int)+q,q,(a:Int)-q,q⟩ := by
    simp only [CF.pad, mul, CF.H, Int.reduceNeg, Gauge.chain, diag, Gauge.digit, Nat.add_zero,
        Nat.mul_zero, Nat.zero_add, Nat.one_mul, Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_zero,
        Int.zero_add, Int.neg_one_mul, Int.sub_eq_add_neg]
  cases n with
  | zero => omega
  | succ n =>
    unfold remainder G F beta
    simp only [h,Int.pow_one]
    induction n with
    | zero =>
      rw [num,num,denStep,remZero _ _ _ _ (by omega)]
      have d : den a 0=1 := by simp only [den, Nat.pow_zero, fact, Nat.mul_one]
      rw [d]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.natCast_one]
      grind only
    | succ n ih =>
      rw [num,denStep,remSum,coeffOne]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
        Int.natCast_pow]
      rw [Int.pow_succ _ (n+1+1)]
      have t := ih (by omega)
      grind only

theorem smallRemainder (a q m : Nat) : Small (remainder a q m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  match m with
  | 0 => exact ⟨0,fun n _ => by rw [startRemainder];exact Nat.zero_le _⟩
  | 1 =>
    refine ⟨(2*q)*(2*q), fun n h => ?_⟩
    rw [secondRemainder _ _ _ (by omega),Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.pow_succ,Nat.mul_pow (2*q) (2*q)]
    exact Nat.mul_le_mul (Nat.le_refl _) (natBase (x:=2*q) (n:=n) (by omega))
  | m+2 =>
    have s := ih m (by omega)
    have t := ih (m+1) (by omega)
    have k := ((t.times ((4*(m:Int)+6)*a)).plus (s.times ((2*(q:Int))^2))).plus
      ((tailSmall a (2*q) m).times ((2*(q:Int))^2 * (-(a:Int))^m))
    obtain ⟨D,r⟩ := k
    refine ⟨D,fun n hn => ?_⟩
    rw [remainderStep _ _ _ _ hn]
    exact r n hn

end Mirror59.Pencil.Taylor

/- Estimates -/
namespace Mirror59.Pencil.Taylor

theorem factorialWins (A T : Nat) :
    ∃ N : Nat, 2≤N ∧ ∀ n, N≤n → A^n*T ≤ fact n := by
  let B := A*T+1
  have p : 0<B := by unfold B;omega
  have q : 0<B^2 := Nat.pow_pos p
  let N := B^2 + B^2
  have h : 2 ≤ N := by unfold N;omega
  have s : B^N ≤ fact N := by
    have f := Sample.fpower (B^2) (B^2)
    rw [←Nat.pow_mul,Nat.two_mul] at f
    exact f
  have d (k : Nat) : B^(N+k) ≤ fact (N+k) := by
    induction k with
    | zero => exact s
    | succ k ih =>
      rw [Nat.add_succ,Nat.pow_succ,fact]
      have z : B ≤ B^2 := natBase (by decide)
      exact Nat.mul_le_mul ih (by unfold N;omega)
  refine ⟨N,h,fun n hn => ?_⟩
  have v := d (n-N)
  rw [Nat.add_sub_of_le hn] at v
  refine Nat.le_trans ?_ v
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left (show A*T ≤ B by unfold B;omega) n)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (natBase (by omega))

theorem betaEstimate {a : Nat} (ha : 0<a) (q m n : Nat) :
    (beta a q m n).natAbs * fact m ≤
      ((a*(2*q)^2)^m * ceiling a (2*q))*den a n := by
  rw [beta,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,
    Int.natAbs_natCast,Nat.mul_pow,←Nat.pow_mul]
  have u := Nat.mul_le_mul_left (a^m) (uniform ha (2*q) m n)
  rw [Nat.mul_assoc,Nat.mul_comm _ (fact m)]
  simpa only [Nat.mul_assoc] using u

def rate (a q : Nat) := a*(2*q)^2+ceiling a (2*q)+2

theorem ratePos (a q : Nat) : 0<rate a q := by unfold rate;omega

theorem firstBound {a : Nat} (ha : 0<a) (q m : Nat) :
    ∃ N, ∀ n, N ≤ n →
      (F a q m n).natAbs*fact m ≤ rate a q ^(m+1)*den a n := by
  obtain ⟨A,u⟩ := smallRemainder a q m
  obtain ⟨N,t,b⟩ := factorialWins A (fact m)
  refine ⟨N,fun n hn => ?_⟩
  have small := Nat.le_trans (Nat.mul_le_mul_right (fact m) (u n (by omega))) (b n hn)
  have sm : (remainder a q m n).natAbs * fact m ≤ den a n :=
    Nat.le_trans small (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha))
  have lower : (F a q m n).natAbs ≤ (G a q m n).natAbs := by
    rw [G,Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have eq : G a q m n = remainder a q m n + beta a q m n := by
    rw [remainder,Int.sub_add_cancel]
  refine Nat.le_trans (Nat.mul_le_mul_right _ lower) ?_
  rw [eq]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)) ?_
  rw [Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add sm (betaEstimate ha q m n)) ?_
  have e (x y : Nat) : x + y*x = (1+y)*x := by rw [Nat.add_mul,Nat.one_mul]
  rw [e,Nat.pow_succ (rate a q) m]
  apply Nat.mul_le_mul_right
  have x := Nat.pow_le_pow_left (show a*(2*q)^2 ≤ rate a q by unfold rate;omega) m
  have y := Nat.mul_le_mul_right (ceiling a (2*q)) x
  have z : 0 < rate a q ^ m := Nat.pow_pos (ratePos _ _)
  have r : ceiling a (2*q)+1 ≤ rate a q := by unfold rate;omega
  have s := Nat.mul_le_mul_left (rate a q ^ m) r
  rw [Nat.mul_add,Nat.mul_one] at s
  omega

end Mirror59.Pencil.Taylor

/- Track -/
namespace Mirror59.Pencil.Taylor

def capacity (a q : Nat) := 2*(q+1)*rate a q

theorem dominated (a q : Nat) : rate a q ≤ capacity a q :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))

theorem rateSecond (a q m : Nat) :
    q*(m+1)*rate a q^(m+1) ≤ capacity a q^(m+1+1) := by
  have t : m+1≤2^(m+1) := Nat.le_trans (show m+1≤2^m from Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h : q ≤ (q+1)^(m+1) := Nat.le_trans (Nat.le_succ q) (natBase (by omega))
  have pos := Nat.lt_of_lt_of_le (ratePos a q) (dominated a q)
  apply Nat.le_trans _ (Nat.pow_le_pow_right pos (Nat.le_succ (m+1)))
  rw [capacity,Nat.mul_pow,Nat.mul_pow 2,Nat.mul_comm q]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul t h)

theorem secondError (a q m n : Nat) :
    ((CF.pad a q (m+1)).b*(den a n:Int) -
      (CF.pad a q (m+1)).d*(num a (2*q) n:Int)).natAbs =
    q * (F a q m n).natAbs := by
  have e : ((CF.pad a q (m+1)).b*(den a n:Int) -
      (CF.pad a q (m+1)).d*(num a (2*q) n:Int)) = -(q:Int) * F a q m n := by
    rw [padStep,F]
    simp only [mul,Gauge.digit]
    grind only
  rw [e,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]

theorem secondBound {a : Nat} (ha : 0<a) (q m : Nat) :
    ∃ N, ∀ n, N ≤ n →
      ((CF.pad a q m).b*(den a n:Int) -
        (CF.pad a q m).d*(num a (2*q) n:Int)).natAbs*fact m ≤ capacity a q ^(m+1)*den a n := by
  cases m with
  | zero =>
    refine ⟨0,fun n _ => ?_⟩
    have g : CF.pad a q 0 = CF.H := by simp only [CF.pad, mul, Gauge.chain, diag, Int.mul_one,
        Int.mul_zero, Int.add_zero, Int.zero_add]
    rw [g,fact,Nat.mul_one,Nat.pow_one]
    have s := numBound ha (2*q) n
    have d : 1+ceiling a (2*q) ≤ rate a q := by unfold rate;omega
    have e := Nat.mul_le_mul_right (den a n) (Nat.le_trans d (dominated a q))
    rw [Nat.add_mul,Nat.one_mul] at e
    simp only [CF.H,Int.one_mul,Int.neg_one_mul]
    omega
  | succ m =>
    obtain ⟨N,u⟩ := firstBound ha q m
    refine ⟨N,fun n hn => ?_⟩
    rw [secondError,fact]
    have e := Nat.mul_le_mul_left (q*(m+1)) (u n hn)
    rw [←Nat.mul_assoc (q*(m+1)) (rate a q^(m+1))] at e
    exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))
      (Nat.le_trans e (Nat.mul_le_mul_right _ (rateSecond a q m)))

theorem pade {a : Nat} (ha : 0<a) (q m : Nat) :
    ∃ N, ∀ n, N≤n → CF.Close (CF.pad a q m) (num a (2*q) n) (den a n)
      (capacity a q^(m+1)) (fact m) := by
  obtain ⟨J,u⟩ := firstBound ha q m
  obtain ⟨K,v⟩ := secondBound ha q m
  refine ⟨J+K,fun n h => ⟨?_,v n (by omega)⟩⟩
  have e (x y : Int) : (x-y).natAbs=(y-x).natAbs := by omega
  rw [e]
  exact Nat.le_trans (u n (by omega)) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dominated a q) _))

/-- Only regular-prefix approximation by arbitrarily late Taylor
sums is postulated. No Padé estimate, matrix growth, top-symbol
criterion or finite relation is assumed. -/
def Tracks (a q : Nat) (W : MS) : Prop :=
  ∀ k N, ∃ n, N≤n ∧ CF.Close (W k) (num a (2*q) n) (den a n) 2 (W k).c.natAbs

theorem integralOfTracks {a q : Nat} {p : CF.Word} {W : MS}
    (ha : 0<a) (hq : 0<q) (cop : Nat.Coprime a q)
    (hp : 0<CF.degree p) (h : CF.Prefix p W) (w : Tracks a q W) :
    q=1 := by
  refine CF.integralOfRegular (K:=capacity a q) ha hq cop hp h ?_
  intro k
  obtain ⟨N,g⟩ := pade ha q (CF.degree p*k)
  obtain ⟨n,f,t⟩ := w k N
  exact ⟨_,_,posDen ha n,t,g n f⟩

end Mirror59.Pencil.Taylor

/- Moment -/
namespace Mirror59.Pencil.Hermite
open Taylor

def diff (x : Int) (f : Seq) : Seq := fun k => f (k+1)-x*f k
def rep (x : Int) : Nat → Seq → Seq
  | 0,f => f
  | n+1,f => diff x (rep x n f)

theorem swap (x y : Int) (f : Seq) : diff x (diff y f) = diff y (diff x f) := by
  funext k
  simp only [diff];grind only

theorem swapRep (x y : Int) (n : Nat) (f : Seq) :
    rep x n (diff y f) = diff y (rep x n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,rep,ih,swap]

theorem commute (x y : Int) (m n : Nat) (f : Seq) :
    rep x m (rep y n f) = rep y n (rep x m f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,rep,swapRep,ih]

theorem repLinear (x v w : Int) (m : Nat) (f g : Seq) :
    rep x m (fun i => v*f i - w*g i) = fun i => v*rep x m f i - w*rep x m g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rep,ih]
    funext k
    simp only [diff]
    grind only

theorem repDiv {d : Int} {f : Seq} (x : Int) (m : Nat) (h : ∀ k,d ∣ f k) :
    ∀ k, d ∣ rep x m f k := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro k
    exact Int.dvd_sub (ih _) (Int.dvd_mul_of_dvd_right (ih _))

def moment (a j : Nat) : Seq := fun k => (num a j k : Int)
def R (a j r : Nat) := rep j r (moment a j)

theorem raw (a j k : Nat) : moment a j (k+1) =
    (a:Int)*(k+1)*moment a j k + (j:Int)^(k+1) := by
  simp only [moment,num,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_one]

theorem Rstep (a j r k : Nat) :
    R a j (r+1) k = R a j r (k+1) - j * R a j r k := rfl

/-- Discrete integration by parts for the integer Taylor moments,
without an appeal to differentiation or division by a factorial. -/
theorem discrete (a j r : Nat) :
    R a j (r+1) 0 = (a:Int)*(r+1)*R a j r 0 ∧
    ∀ k : Nat, R a j (r+1) (k+1) =
      (a:Int)*(r+1)*R a j r (k+1) + a*(k+1)*R a j (r+1) k := by
  induction r with
  | zero =>
    have base (k : Nat) : R a j 0 k = moment a j k := rfl
    constructor
    · rw [Rstep,base,base,raw]
      have x : moment a j 0=1 := rfl
      simp only [Int.cast_ofNat_Int, Int.zero_add, Int.mul_one, x, Nat.zero_add, Int.pow_one,
          Int.add_sub_cancel]
    · intro k
      rw [Rstep,Rstep,base,base,base,raw]
      have e := raw a j k
      rw [Int.pow_succ (j:Int) (k+1)]
      simp only [Int.natCast_add,Int.natCast_zero,Int.natCast_one]
      grind only
  | succ r ih =>
    constructor
    · have h := ih.1
      have s := ih.2 0
      have j0 := Rstep a j r 0
      rw [Rstep]
      simp only [Int.natCast_add,Int.natCast_zero,Int.natCast_one] at *
      grind only
    · intro k
      have x := ih.2 k
      have y := ih.2 (k+1)
      have t := Rstep a j r (k+1)
      rw [Rstep,Rstep a j (r+1) k]
      simp only [Int.natCast_add,Int.natCast_one] at *
      grind only

theorem divMoment (a j r : Nat) : ∀ k, (fact r : Int) ∣ R a j r k := by
  induction r with
  | zero => intro n; simp only [fact, Int.cast_ofNat_Int, Int.one_dvd]
  | succ r ih =>
    have part (k : Nat) : (fact (r+1) : Int) ∣ (a:Int)*(r+1)*R a j r k := by
      obtain ⟨u,t⟩ := ih k
      refine ⟨(a:Int)*u,?_⟩
      rw [t,fact,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
      grind only
    intro k
    induction k with
    | zero => rw [(discrete a j r).1]; exact part _
    | succ k h =>
      rw [(discrete a j r).2]
      exact Int.dvd_add (part _) (Int.dvd_mul_of_dvd_right h)

end Mirror59.Pencil.Hermite

/- Weight -/
namespace Mirror59.Pencil.Hermite
open Taylor

def applyAt (b n : Nat) (f : Seq) :=
  rep ((2*b : Nat):Int) (n+1) (rep b (n+1) (rep 0 n f)) 0

def weight (a b n j : Nat) := applyAt b n (moment a j)
def marker (a b n : Nat) :=
  (-((2*b : Nat):Int))^(n+1) * (-(b:Int))^(n+1) * (a:Int)^n

theorem weightOne (a b n : Nat) : (fact (n+1) : Int) ∣ weight a b n b := by
  unfold weight applyAt
  rw [commute (b:Int) 0]
  exact repDiv _ _ (repDiv _ _ (divMoment a b (n+1))) 0

theorem weightTwo (a b n : Nat) : (fact (n+1) : Int) ∣ weight a b n (2*b) := by
  unfold weight applyAt
  rw [commute _ (b:Int),commute _ 0]
  exact repDiv _ _ (repDiv _ _ (divMoment a (2*b) (n+1))) 0

theorem repZero (n : Nat) (f : Seq) (k : Nat) : rep 0 n f k=f (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [rep,diff,Int.zero_mul,Int.sub_zero,ih,show k+1+n=k+(n+1) by omega]

theorem atZero (a n : Nat) : moment a 0 n=den a n := by
  induction n with
  | zero => simp only [moment, num, Int.cast_ofNat_Int, den, Nat.pow_zero, fact, Nat.mul_one]
  | succ n ih =>
    rw [raw,ih,denStep,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
    simp only [Int.cast_ofNat_Int, Int.pow_succ, Int.mul_zero, Int.add_zero]

theorem shiftResidue {z : Int} {f : Seq} (h : ∀ k, z ∣ f (k+1)) (x : Int) (m : Nat) :
    (∀ k, z ∣ rep x m f (k+1)) ∧ z ∣ rep x m f 0 - (-x)^m*f 0 := by
  induction m with
  | zero =>
    refine ⟨h,?_⟩
    simp only [rep, Int.pow_zero, Int.one_mul, Int.sub_self, Int.dvd_zero]
  | succ m ih =>
    constructor
    · intro k
      exact Int.dvd_sub (ih.1 (k+1)) (Int.dvd_mul_of_dvd_right (ih.1 _))
    have j : rep x (m+1) f 0 - (-x)^(m+1)*f 0 =
        rep x m f 1 - x*(rep x m f 0 - (-x)^m*f 0) := by
      rw [rep,diff,Int.pow_succ]
      grind only
    rw [j]
    exact Int.dvd_sub (ih.1 0) (Int.dvd_mul_of_dvd_right ih.2)

theorem residue (a b n : Nat) :
    (fact (n+1) : Int) ∣ weight a b n 0 - fact n * marker a b n := by
  let f := rep 0 n (moment a 0)
  have hi (k : Nat) : (fact (n+1) : Int) ∣ f (k+1) := by
    unfold f
    rw [repZero,atZero,show k+1+n=n+1+k by omega,den,splitSeg (n+1) k,Int.natCast_mul,Int.natCast_mul]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _)
  have f0 : f 0 = (a:Int)^n * (fact n:Int) := by
    unfold f
    rw [repZero,Nat.zero_add,atZero,den,Int.natCast_mul,Int.natCast_pow]
  obtain ⟨v,g⟩ := shiftResidue hi b (n+1)
  have e := (shiftResidue v ((2*b : Nat):Int) (n+1)).2
  let t := (-((2*b : Nat):Int))^(n+1)
  rw [f0] at g
  have u : (fact (n+1) : Int) ∣ t * (rep b (n+1) f 0 - (-(b:Int))^(n+1) * ((a:Int)^n*fact n)) :=
    Int.dvd_mul_of_dvd_right g
  have j := Int.dvd_add e u
  change (fact (n+1) : Int) ∣ weight a b n 0 - t*rep b (n+1) f 0 +
    t * (rep b (n+1) f 0 - (-(b:Int))^(n+1) * ((a:Int)^n*fact n)) at j
  have eq (s y A B c : Int) : s - t*y + t*(y - A*(B*c)) = s - c*(t*A*B) := by grind only
  rw [eq] at j
  exact j

def combo (a b n : Nat) (A B C : Int) :=
    A*weight a b n 0 + B*weight a b n b + C*weight a b n (2*b)

theorem congruence (a b n : Nat) (A B C : Int) :
    (fact (n+1) : Int) ∣ combo a b n A B C - (fact n:Int)*(A*marker a b n) := by
  have e : combo a b n A B C - (fact n:Int)*(A*marker a b n) =
      A*(weight a b n 0 - (fact n:Int)*marker a b n) +
      B*weight a b n b + C*weight a b n (2*b) := by unfold combo;grind only
  rw [e]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right (residue a b n))
    (Int.dvd_mul_of_dvd_right (weightOne a b n))) (Int.dvd_mul_of_dvd_right (weightTwo a b n))

end Mirror59.Pencil.Hermite

/- Lower -/
namespace Mirror59.Pencil.Hermite

def base (a b : Nat) (A : Int) := A.natAbs * ((2*b)*b*a)

theorem avoid {a b n : Nat} {A : Int} (hn : 0<n) (p : base a b A ∣ n) :
    ¬ ((n+1:Nat) : Int) ∣ A * marker a b n := by
  have c : Nat.Coprime (base a b A) (n+1) := by
    obtain ⟨k,e⟩ := p
    unfold Nat.Coprime
    rw [e,Nat.add_comm,Nat.gcd_add_mul_left_right]
    simp only [Nat.gcd_one_right]
  unfold base at c
  have ac := c.coprime_mul_right
  have x := c.coprime_mul_left
  have u := x.coprime_mul_right.coprime_mul_right
  have v := x.coprime_mul_right.coprime_mul_left
  have w := x.coprime_mul_left
  have e := ac.mul_left (((u.pow_left (n+1)).mul_left (v.pow_left (n+1))).mul_left (w.pow_left n))
  intro h
  have hd := Int.ofNat_dvd_left.mp h
  simp only [marker,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] at hd
  have z := e.symm.eq_one_of_dvd hd
  omega

theorem nonzero {a b n : Nat} {A : Int} (hn : 0<n) (p : base a b A ∣ n) (B C : Int) :
    combo a b n A B C ≠ 0 := by
  intro h
  obtain ⟨u,v⟩ := congruence a b n A B C
  rw [h,Int.zero_sub,fact,Int.natCast_mul] at v
  have z : (fact n : Int) ≠ 0 := by
    have f := CF.posFact n
    omega
  apply avoid hn p
  refine ⟨-u,Int.eq_of_mul_eq_mul_left z ?_⟩
  rw [Int.mul_assoc _ _ u] at v
  rw [Int.mul_neg,Int.mul_neg,←v,Int.neg_neg]

theorem lower {a b n : Nat} {A : Int} (hn : 0<n) (p : base a b A ∣ n) (B C : Int) :
    fact n ≤ (combo a b n A B C).natAbs := by
  have h := congruence a b n A B C
  have d : (fact n : Int) ∣ (fact (n+1) : Int) := by
    rw [fact,Int.natCast_mul]
    exact Int.dvd_mul_right _ _
  have e := Int.dvd_trans d h
  have t := Int.dvd_add e (Int.dvd_mul_right (fact n:Int) (A*marker a b n))
  rw [Int.sub_add_cancel] at t
  have nz := nonzero hn p B C
  exact Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.mp t)

end Mirror59.Pencil.Hermite

/- PairBound -/
namespace Mirror59.Pencil.Hermite
open Taylor

def tail (a j n k : Nat) := moment a j n * (den a k:Int) - (den a n:Int) * moment a j k

theorem update (a j n k : Nat) :
    tail a j (n+1) k = (a:Int)*(n+1)*tail a j n k + (j:Int)^(n+1)*(den a k:Int) := by
  rw [tail,raw,denStep,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_one,tail]
  grind only

theorem paired (a j k i : Nat) :
    (tail a j (k+i) k).natAbs ≤ j^k * a^k * seg i k * num a j i := by
  induction i with
  | zero =>
    have h : tail a j k k=0 := by unfold tail; rw [Int.mul_comm,Int.sub_self]
    rw [Nat.add_zero,h];exact Nat.zero_le _
  | succ i ih =>
    rw [Nat.add_succ,update,num]
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    rw [←Int.natCast_one,←Int.natCast_add,Int.natAbs_natCast,
        Nat.mul_add (_ * seg _ _)]
    apply Nat.add_le_add
    · refine Nat.le_trans (Nat.mul_le_mul_left _ ih) ?_
      have l := segStep i k
      rw [Nat.add_comm i k] at l
      exact Nat.le_of_eq (by
        calc
          _ = a * j^k * a^k * ((k+i+1)*seg i k) * num a j i := by
            simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _ = _ := by rw [←l];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · have h : fact k ≤ seg (i+1) k := by
        have z := splitSeg 0 k
        rw [Nat.zero_add,fact,Nat.one_mul] at z
        rw [z];exact segMono (Nat.zero_le _) _
      rw [den,Nat.add_assoc k i,Nat.pow_add]
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) ?_
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

theorem boundTail {a : Nat} (ha : 0<a) (j n k : Nat) (h : k≤n) :
    (tail a j n k).natAbs ≤ j^k * (ceiling a j * den a n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  refine Nat.le_trans (paired a j k i) (Nat.le_trans
    (Nat.mul_le_mul_left _ (numBound ha j i)) ?_)
  have e : den a (k+i)=a^k * seg i k * den a i := by
    unfold den
    rw [Nat.pow_add,Nat.add_comm k i,splitSeg]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [e]
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

end Mirror59.Pencil.Hermite

/- Evaluation -/
namespace Mirror59.Pencil.Hermite
open Taylor

theorem repBound {D j M B : Nat} {f : Seq} {x : Int}
    (hx : j+x.natAbs ≤ M) (h : ∀ k, k≤D → (f k).natAbs ≤ j^k*B)
    (m k : Nat) (hk : k+m ≤ D) :
    (rep x m f k).natAbs ≤ j^k*(M^m*B) := by
  induction m generalizing k with
  | zero =>
    rw [rep,Nat.pow_zero,Nat.one_mul]
    exact h _ hk
  | succ m ih =>
    rw [rep,diff]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) ?_
    rw [Int.natAbs_mul]
    refine Nat.le_trans (Nat.add_le_add (ih (k+1) (by omega))
      (Nat.mul_le_mul_left _ (ih k (by omega)))) ?_
    rw [Nat.pow_succ,Nat.pow_succ]
    have e (X Y : Nat) :
        X*j*Y + x.natAbs*(X*Y) = X*((j+x.natAbs)*Y) := by grind only
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)) ?_
    exact Nat.le_of_eq (by simp only [Nat.mul_left_comm,Nat.mul_comm])

theorem linear (a b n j N : Nat) :
    applyAt b n (tail a j N) =
      moment a j N * weight a b n 0 - (den a N:Int)*weight a b n j := by
  have e : tail a j N = fun k => moment a j N * moment a 0 k - (den a N:Int)*moment a j k := by
    funext k
    rw [tail,atZero]
  unfold weight applyAt
  rw [e,repLinear,repLinear,repLinear]

theorem evaluationBound {a j : Nat} (ha : 0<a) (b n N : Nat)
    (hj : j≤2*b) (hn : 3*n+2≤N) :
    (moment a j N * weight a b n 0 - (den a N:Int)*weight a b n j).natAbs ≤
    (4*b)^(3*n+2) * (ceiling a j * den a N) := by
  let B := ceiling a j * den a N
  have t := boundTail ha j N
  have x (k : Nat) (hk : k≤2*n+2) :
      (rep 0 n (tail a j N) k).natAbs ≤ j^k*((4*b)^n*B) :=
    repBound (by omega) t _ _ (by omega)
  have y (k : Nat) (hk : k≤n+1) :
      (rep (b:Int) (n+1) (rep 0 n (tail a j N)) k).natAbs ≤ j^k*((4*b)^(n+1)*((4*b)^n*B)) :=
    repBound (by omega) x _ _ (by omega)
  have z := repBound (x:=((2*b : Nat) : Int)) (M:=4*b) (by omega) y (n+1) 0 (by omega)
  rw [←linear]
  unfold applyAt
  rw [Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,
    ←Nat.pow_add,show n+1+(n+1)+n=3*n+2 by omega] at z
  exact z

end Mirror59.Pencil.Hermite

/- Separation -/
namespace Mirror59.Pencil.Hermite
open Taylor

def relation (a b : Nat) (A B C : Int) (N : Nat) :=
  A*(den a N:Int) + B*moment a b N + C*moment a (2*b) N

def cost (a b : Nat) (B C : Int) :=
  B.natAbs * ceiling a b + C.natAbs * ceiling a (2*b)

theorem combineEstimate {a : Nat} (ha : 0<a) (b n N : Nat) (hn : 3*n+2 ≤ N)
    (A B C : Int) :
    (relation a b A B C N * weight a b n 0 - (den a N:Int)*combo a b n A B C).natAbs ≤
      (4*b)^(3*n+2)*cost a b B C*den a N := by
  have e : relation a b A B C N * weight a b n 0 - (den a N:Int)*combo a b n A B C =
      B*(moment a b N * weight a b n 0 - (den a N:Int)*weight a b n b) +
      C*(moment a (2*b) N * weight a b n 0 - (den a N:Int)*weight a b n (2*b)) := by
    unfold relation combo
    grind only
  rw [e]
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  refine Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (evaluationBound (j:=b) ha b n N (by omega) hn))
    (Nat.mul_le_mul_left _ (evaluationBound (j:=2*b) ha b n N (by omega) hn))) ?_
  rw [cost,Nat.mul_add ((4*b)^_),Nat.add_mul]
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

theorem chooseIndex {a b : Nat} (ha : 0<a) (hb : 0<b)
    {A : Int} (hA : A ≠ 0) (B C : Int) :
    ∃ n : Nat, (4*b)^(3*n+2)*cost a b B C < (combo a b n A B C).natAbs := by
  let r := (4*b)^3
  let s := (4*b)^2*cost a b B C
  obtain ⟨k,hk,f⟩ := factorialWins r (s+1)
  have u : 0 < base a b A := Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb) hb) ha)
  let n := base a b A * k
  have le : k≤n := Nat.le_mul_of_pos_left _ u
  have j := f n le
  have p : 0<r^n := Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) hb))
  refine ⟨n,Nat.lt_of_lt_of_le ?_ (lower (by omega) (Nat.dvd_mul_right _ _) B C)⟩
  apply Nat.lt_of_lt_of_le _ j
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s) p

/-- No relation between the three finite Taylor sums can be
arbitrarily small after normalization. This uniform positive gap,
not just nonvanishing on a subsequence, rules out constant periods. -/
theorem separated {a b : Nat} (ha : 0<a) (hb : 0<b)
    {A : Int} (hA : A ≠ 0) (B C : Int) :
    ∃ D M : Nat, ∀ N, M≤N →
      den a N ≤ (relation a b A B C N).natAbs * D := by
  obtain ⟨n,g⟩ := chooseIndex ha hb hA B C
  refine ⟨(weight a b n 0).natAbs,3*n+2,fun N hn => ?_⟩
  have u := combineEstimate ha b n N hn A B C
  have v := Int.natAbs_sub_le (relation a b A B C N * weight a b n 0)
    (relation a b A B C N * weight a b n 0 - (den a N:Int)*combo a b n A B C)
  have e (x y : Int) : x - (x-y) = y := by omega
  rw [e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Nat.mul_comm (den a N)] at v
  have y := Nat.mul_le_mul_right (den a N) g
  rw [Nat.succ_mul] at y
  omega

end Mirror59.Pencil.Hermite

/- RegularGeometry -/
namespace AffineGeometry59

abbrev Vec := Int × Int
abbrev Tab := Vec × Vec
def advance (Y : Tab) (d : Int) : Tab := ((Y.1.1*d+Y.2.1,Y.1.2*d+Y.2.2),Y.1)
def frame (g : Nat → Int) : Nat → Tab
  | 0 => ((1,0),(0,1))
  | n+1 => advance (frame g n) (g n)
def det (Y : Tab) : Int := Y.1.1 * Y.2.2 - Y.2.1 * Y.1.2

variable {g : Nat → Int}
theorem unimodular (g : Nat → Int) (n : Nat) : (det (frame g n)).natAbs = 1 := by
  induction n with
  | zero => rfl
  | succ n h =>
    have e : det (frame g (n+1)) = - det (frame g n) := by
      simp only [frame,advance,det]; grind only
    rw [e,Int.natAbs_neg,h]

theorem ordered (hg : ∀ i, 1 ≤ g i) (n : Nat) : let Y := frame g (n+1)
    1 ≤ Y.1.1 ∧ 1 ≤ Y.2.1 ∧ 1 ≤ Y.1.2 ∧ 0 ≤ Y.2.2 ∧ Y.2.2 ≤ Y.1.2 := by
  induction n with
  | zero => simp only [frame, advance, Int.one_mul, Int.add_zero, Int.zero_mul, Int.zero_add, hg,
      Std.le_refl, Int.zero_le_ofNat, and_self]
  | succ n h =>
    have xp := Int.mul_le_mul_of_nonneg_left (hg (n+1)) (Int.le_trans (by decide : (0:Int)≤1) h.1)
    have xq := Int.mul_le_mul_of_nonneg_left (hg (n+1)) (Int.le_trans (by decide : (0:Int)≤1) h.2.2.1)
    rw [Int.mul_one] at xp xq
    dsimp only [frame,advance] at h xp xq ⊢
    omega

theorem qbound (hg : ∀ i, 1 ≤ g i) (n : Nat) :
    (n : Int)+1 ≤ (frame g (n+2)).1.2 := by
  induction n with
  | zero => exact (ordered hg 1).2.2.1
  | succ n ih =>
    have h := (ordered hg n).2.2.1
    have k : 1 ≤ (frame g (n+2)).1.2 := (ordered hg (n+1)).2.2.1
    have e := Int.mul_le_mul_of_nonneg_left (hg (n+2)) (Int.le_trans (by decide : (0:Int)≤1) k)
    rw [Int.mul_one] at e
    rw [frame];dsimp only [advance]
    have h' : 1 ≤ (frame g (n+2)).2.2 := h
    omega

theorem pgrows (hg : ∀ i, 1 ≤ g i) (n p : Nat) (hn : 0<n) (hp : 0<p) :
    (frame g n).1.1 < (frame g (n+p)).1.1 := by
  induction p with
  | zero => omega
  | succ p ih =>
    have h := ordered hg (n+p-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n+p)] at h
    have e := Int.mul_le_mul_of_nonneg_left (hg (n+p)) (Int.le_trans (by decide : (0:Int)≤1) h.1)
    rw [Int.mul_one] at e
    rw [Nat.add_succ,frame]
    change _ < (frame g (n+p)).1.1 * g (n+p) + (frame g (n+p)).2.1
    by_cases z : p=0
    · subst p;simp only [Nat.add_zero] at h e ⊢;omega
    · have m := ih (by omega);omega

theorem pdet (hg : ∀ i, 1 ≤ g i) (n p : Nat) (hn : 0<n) (hp : 0<p) :
    let Y := frame g (n+p); let X := frame g n
    Y.1.1 * X.2.1 - Y.2.1 * X.1.1 ≠ 0 := by
  let Y := frame g (n+p)
  let X := frame g n
  have xn := ordered hg (n-1)
  rw [Nat.sub_add_cancel hn] at xn
  have pos : 1 ≤ X.1.1 := xn.1
  have strict : X.1.1 < Y.1.1 := pgrows hg n p hn hp
  dsimp only
  intro h
  change Y.1.1 * X.2.1 - Y.2.1 * X.1.1 = 0 at h
  have d : Y.1.1 ∣ X.1.1 * det Y := by
    refine ⟨X.1.1 * Y.2.2 - X.2.1 * Y.1.2, ?_⟩
    unfold det;grind only
  have t := Int.natAbs_dvd_natAbs.mpr d
  have u : (det Y).natAbs = 1 := unimodular g (n+p)
  rw [Int.natAbs_mul,u,Nat.mul_one] at t
  have k := Nat.le_of_dvd (by omega) t
  omega

end AffineGeometry59

/- Align -/
namespace AffineGeometry59
variable {g : Nat → Int}

def letter (k : Nat) (Y : Tab) (t : Nat × Nat) : Tab :=
  advance Y ((t.1+1+k*t.2 : Nat) : Int)

theorem foldExact (n p k : Nat) (t : Fin p → Nat × Nat)
    (h : ∀ i : Fin p, g (n+i.val) = (((t i).1+1+k*(t i).2 : Nat) : Int)) :
    frame g (n+p) = (List.ofFn t).foldl (letter k) (frame g n) := by
  induction p generalizing n with
  | zero => rfl
  | succ p ih =>
    have hs : ∀ i : Fin p, g (n+1+i.val) =
        (((t i.succ).1+1+k*(t i.succ).2 : Nat) : Int) := by
      intro i
      rw [show n+1+i.val=n+i.succ.val by rw [Fin.val_succ]; omega]
      exact h i.succ
    rw [List.ofFn_succ,List.foldl_cons,
      show n + (p+1) = n+1+p by omega,ih (n+1) (fun i => t i.succ) hs]
    have h0 : g n = (((t 0).1+1+k*(t 0).2 : Nat) : Int) := h 0
    rw [frame,h0];rfl

theorem digits (hg : ∀ i, 1≤g i) {p off : Nat} (hp : 0<p)
    (base : Fin p → Int) (step : Fin p → Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, g (off+k*p+i.val) = base i + (k:Int)*step i) :
    (∀ n, off ≤ n → g (n+p) = g n) ∨
    ∃ word : List (Nat × Nat),
      (∃ t ∈ word, 0 < t.2) ∧
      ∀ k : Nat, frame g (off+2*p+(k+1)*p) =
        word.foldl (letter k) (frame g (off+2*p+k*p)) := by
  by_cases act : ∃ i, 0<step i
  · right
    let t : Fin p → Nat × Nat := fun i => ((base i+2*step i-1).toNat,step i)
    refine ⟨List.ofFn t, ?_, ?_⟩
    · obtain ⟨i,e⟩ := act
      exact ⟨t i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩
    intro k
    rw [Nat.succ_mul k p,←Nat.add_assoc]
    apply foldExact
    intro i
    have a := hg (off+2*p+i.val)
    rw [h] at a
    have pos : 0 ≤ base i + 2*step i - 1 := by omega
    rw [show off+2*p+k*p+i.val = off + (2+k)*p + i.val by rw [Nat.add_mul]; omega, h]
    simp only [t,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg pos]
    grind only
  · left
    intro n hn
    let i : Fin p := ⟨(n-off)%p, Nat.mod_lt _ hp⟩
    let k := (n-off)/p
    have d : k*p+i.val = n-off := Nat.div_add_mod' _ _
    have z : step i = 0 := by
      have b : ¬0 < step i := fun f => act ⟨i,f⟩
      omega
    have a := h k i
    have b := h (k+1) i
    rw [show off+k*p+i.val = n by omega,z,Int.natCast_zero,Int.mul_zero] at a
    rw [Nat.succ_mul,show off+(k*p+p)+i.val=n+p by omega,z,Int.natCast_zero,Int.mul_zero] at b
    exact b.trans a.symm

end AffineGeometry59

/- Short -/
namespace AffineGeometry59
variable {R : Type} [Lean.Grind.CommRing R]

abbrev zz (R : Type) [Lean.Grind.CommRing R] (a : Int) := @Int.cast R Lean.Grind.Ring.intCast a

def err (x : R) (v : Vec) : R := zz R v.1 - x * zz R v.2

theorem advanceError (x : R) (Y : Tab) (d : Int) :
    err x (advance Y d).1 = zz R d * err x Y.1 + err x Y.2 := by
  simp only [advance,err,zz,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
  grind only

theorem forward (x : R) (g : Nat→Int) (f : Nat→R)
    (init : zz R (g 0) + f 0 = x)
    (later : ∀ n, (zz R (g (n+1)) + f (n+1)) * f n = 1)
    (n : Nat) :
    err x (frame g (n+1)).1 = -(f n * err x (frame g (n+1)).2) := by
  induction n with
  | zero =>
    rw [frame,advanceError]
    change zz R (g 0) * err x (1,0) + err x (0,1) = -(f 0 * err x (1,0))
    simp only [err,zz,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero]
    grind only
  | succ n ih =>
    rw [frame,advanceError]
    change _ = -(f (n+1) * err x (frame g (n+1)).1)
    rw [ih]
    have u := later n
    grind only

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Bound absolute value unconditionally without an abs typeclass. -/
def box (t : R) : Prop := -1 ≤ t ∧ t ≤ 1

theorem contract (z a b : R) (ha : 0 ≤ a) (h : a ≤ b) (hx : box (z*b)) :
    box (z*a) := by
  unfold box at *
  have u := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  rcases Std.le_total (a := (0:R)) (b := z) with s|s
  · have v := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h s
    have w := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ha s
    grind only
  · have m : 0 ≤ -z := by grind only
    have v := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h m
    have w := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ha m
    grind only

theorem unitProduct (z w : R) (hz : box z) (hw : box w) : box (z*w) := by
  rcases Std.le_total (a := (0:R)) (b := w) with h|h
  · apply contract z w 1 h hw.2
    rw [Lean.Grind.Semiring.mul_one]
    exact hz
  · have n : box (z * -w) := by
      apply contract z (-w) 1 (by grind only) (by have := hw.1;grind only)
      rw [Lean.Grind.Semiring.mul_one]
      exact hz
    unfold box at n ⊢
    grind only

theorem through (x : R) (Y : Tab) (f : R) (hf : 0 < f) (hf' : f < 1)
    (h : err x Y.1 = -(f * err x Y.2))
    (ha : 1 ≤ Y.1.2) (hb : 0 ≤ Y.2.2) (u : (det Y).natAbs = 1) :
    box (err x Y.1 * zz R Y.1.2) ∧ box (err x Y.2 * zz R Y.1.2) := by
  have e : err x Y.2 * (zz R Y.1.2 + f * zz R Y.2.2) = -(zz R (det Y)) := by
    simp only [err,det,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul] at h ⊢
    grind only
  have z := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have s : box (err x Y.2 * zz R Y.1.2) := by
    have l : 0 ≤ zz R Y.1.2 := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    have r : 0 ≤ zz R Y.2.2 := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ hb
    have p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left r (Std.le_of_lt hf)
    apply contract _ _ (zz R Y.1.2 + f * zz R Y.2.2) l (by grind only)
    rw [e];unfold box
    have k : det Y = 1 ∨ det Y = -1 := by omega
    rcases k with k|k <;> rw [k] <;> simp only [zz,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_neg] <;> grind only
  refine ⟨?_,s⟩
  have t := unitProduct (-f) _ (by unfold box;grind only) s
  rw [h]
  rw [show -(f * err x Y.2) * zz R Y.1.2 = -f * (err x Y.2 * zz R Y.1.2) by grind only]
  exact t

def Short (x : R) (g : Nat→Int) : Prop := ∀ n, 0<n →
    box (err x (frame g n).1 * zz R (frame g n).1.2) ∧
    box (err x (frame g n).2 * zz R (frame g n).1.2)

theorem pointwise (x : R) (g : Nat→Int) (f : Nat→R)
    (hg : ∀ i, 1 ≤ g i)
    (hf : ∀ n, 0 < f n ∧ f n < 1)
    (init : zz R (g 0) + f 0 = x)
    (later : ∀ n, (zz R (g (n+1)) + f (n+1)) * f n = 1) :
    Short x g := by
  intro n hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    have h := ordered hg n
    exact through _ _ _ (hf n).1 (hf n).2 (forward x g f init later n)
      h.2.2.1 h.2.2.2.1 (unimodular _ _)

end AffineGeometry59

/- Periodic -/
namespace AffineGeometry59
variable {R : Type} [Lean.Grind.CommRing R]

def chord (x : R) (Y X : Tab) : R := err x Y.1 * err x X.2 - err x Y.2 * err x X.1

theorem flip (x : R) (Y X : Tab) (d : Int) :
    chord x (advance Y d) (advance X d) = -chord x Y X := by
  unfold chord
  rw [advanceError,advanceError]
  change _ * err x X.1 - err x Y.1 * _ = _
  grind only

theorem slides (x : R) (g : Nat→Int) (n p : Nat)
    (s : ∀ i, n ≤ i → g (i+p) = g i) (k : Nat) :
    let z := chord x (frame g (n+p)) (frame g n)
    let w := chord x (frame g (n+k+p)) (frame g (n+k))
    w = z ∨ w = -z := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [show n + (k+1) + p = n+k+p+1 by omega,Nat.add_succ n k,
        frame,frame,s (n+k) (by omega),flip]
    rcases ih with e|e
    · exact Or.inr (congrArg Neg.neg e)
    · rw [e,Lean.Grind.AddCommGroup.neg_neg];exact Or.inl rfl

theorem poly (x : R) (Y X : Tab) (e : chord x Y X = 0)
    (h : Y.1.1 * X.2.1 - Y.2.1 * X.1.1 ≠ 0) :
    ∃ A B C : Int, A ≠ 0 ∧ zz R A + zz R B*x + zz R C*(x*x) = 0 := by
  refine ⟨_,Y.2.1*X.1.2+Y.2.2*X.1.1-(Y.1.1*X.2.2+Y.1.2*X.2.1),
      Y.1.2*X.2.2-Y.2.2*X.1.2,h,?_⟩
  simp only [chord,err,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_add,
      Lean.Grind.Ring.intCast_mul] at e ⊢
  grind only

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
variable {x : R} {g : Nat→Int}

theorem qone (hg : ∀ i, 1 ≤ g i) {n : Nat} (hn : 0<n) :
    1 ≤ zz R (frame g n).1.2 := by
  have h := (ordered hg (n-1)).2.2.1
  rw [Nat.sub_add_cancel hn] at h
  have t : 0 ≤ zz R ((frame g n).1.2 - 1) :=
    Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  simp only [zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_one] at t
  grind only

theorem onescale {q z : R} (hq : 1 ≤ q) (h : box (z*q)) : box z := by
  have v := contract z 1 q (Std.le_of_lt Lean.Grind.OrderedRing.zero_lt_one) hq h
  rw [Lean.Grind.Semiring.mul_one] at v
  exact v

theorem smallChord (hg : ∀ i, 1 ≤ g i) (errBound : Short x g)
    (n p : Nat) (hn : 0<n) :
    let z := chord x (frame g (n+p)) (frame g n)
    let q := zz R (frame g n).1.2;
    -2 ≤ z*q ∧ z*q ≤ 2 := by
  have q := qone (R:=R) hg (show 0<n+p by omega)
  have u := errBound (n+p) (by omega)
  have v := errBound n hn
  have a := unitProduct _ _ (onescale q u.1) v.2
  have b := unitProduct _ _ (onescale q u.2) v.1
  dsimp only [chord]
  unfold box at a b
  grind only

def Large (R : Type) [Lean.Grind.CommRing R] [LT R] : Prop :=
  ∀ t : R, 0<t → ∃ k : Nat, 2 < t*zz R (k : Int)

theorem driven (h : Large R) (f : Nat→R)
    (a : ∀ k : Nat, zz R (k : Int) ≤ f k) {t : R} (b : ∀ k, t*f k ≤ 2) : t ≤ 0 := by
  by_cases p : 0<t
  · obtain ⟨k,w⟩ := h t p
    have u := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (a k) (Std.le_of_lt p)
    have d := b k
    grind only
  · grind only

theorem periodic (h : Large R) (hg : ∀ i, 1 ≤ g i) (errBound : Short x g)
    (off p : Nat) (hp : 0<p) (s : ∀ i, off ≤ i → g (i+p) = g i) :
    ∃ A B C : Int, A ≠ 0 ∧ zz R A + zz R B*x + zz R C*(x*x) = 0 := by
  let n := off + 2
  have hn : 0 < n := by unfold n; omega
  let z := chord x (frame g (n+p)) (frame g n)
  let f := fun k : Nat => zz R (frame g (n+k)).1.2
  have a : ∀ k : Nat, zz R (k : Int) ≤ f k := by
    intro k
    have d := qbound hg (off+k)
    rw [show off+k+2=n+k by unfold n;omega] at d
    have l : 0 ≤ zz R ((frame g (n+k)).1.2 - k) :=
      Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    simp only [zz,Lean.Grind.Ring.intCast_sub] at l
    unfold f;grind only
  have u : ∀ k, -2 ≤ z*f k ∧ z*f k ≤ 2 := by
    intro k
    have e := smallChord hg errBound (n+k) p (by omega)
    dsimp only at e
    have w := slides x g n p (fun i hi => s i (by unfold n at hi;omega)) k
    rcases w with w|w
    · rw [w] at e;exact e
    · rw [w] at e
      unfold z f;grind only
  have up := driven h f a (t:=z) (fun k => (u k).2)
  have lo := driven h f a (t:=-z) (fun k => by have b := (u k).1;grind only)
  have e : z = 0 := by grind only
  exact poly _ _ _ e (pdet hg n p hn hp)

end AffineGeometry59

/- Window -/
namespace AffineGeometry59
variable {R : Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

def Tiny (R : Type) [Lean.Grind.CommRing R] [LT R] : Prop :=
  ∀ d : R, 0<d → ∃ u : R, 0<u ∧ u*d = 1

theorem slack (t d q b : R) (hd : 0 ≤ d) (hq : d ≤ q) (e : b * (q*q) = 1)
    (l : -b ≤ t) (r : t ≤ b) : box (t * (d*q)) := by
  have z : 0 ≤ q := Std.le_trans hd hq
  have u := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hd z
  have v := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hq z
  have w := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right z z
  have w' : 0 ≤ q*q := by grind only
  apply contract _ _ _ (by grind only) v
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right l w'
  have c := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right r w'
  unfold box;grind only

theorem project (u v : Nat) (hv : 0 < v) (y : R)
    (eq : y * zz R v = zz R u) (T : Vec) (q : Int)
    (l : -2 ≤ err y T * zz R q) (r : err y T * zz R q ≤ 2) :
    (T.1*v - T.2*u).natAbs * q.natAbs ≤ 2*v := by
  let m := (T.1*v - T.2*u) * q
  have e : zz R m = err y T * zz R q * zz R v := by
    simp only [m,err,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul]
    grind only
  have w : 0 ≤ zz R v := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right l w
  have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right r w
  have lo : -(2*(v : Int)) ≤ m := by
    apply Lean.Grind.OrderedRing.le_of_intCast_le_intCast (R:=R)
    change zz R (-(2*(v : Int))) ≤ zz R m
    rw [e];simp only [zz,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_mul]
    grind only
  have hi : m ≤ 2*(v : Int) := by
    apply Lean.Grind.OrderedRing.le_of_intCast_le_intCast (R:=R)
    change zz R m ≤ zz R (2*(v : Int))
    rw [e];simp only [zz,Lean.Grind.Ring.intCast_mul]
    grind only
  rw [←Int.natAbs_mul]
  change m.natAbs ≤ _
  omega

theorem robust (x : R) (T : Vec) (q : Int) (hd : 0 ≤ T.2) (hq : T.2 ≤ q)
    (hx : box (err x T * zz R q)) (b : R) (e : b * (zz R q*zz R q) = 1)
    (u v : Nat) (hv : 0<v) (y : R) (eq : y * zz R v = zz R u)
    (l : -b ≤ y-x) (r : y-x ≤ b) :
    (T.1*v - T.2*u).natAbs * q.natAbs ≤ 2*v := by
  have d : 0 ≤ zz R T.2 := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ hd
  have z : 0 ≤ zz R (q-T.2) := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have m : zz R T.2 ≤ zz R q := by
    simp only [zz,Lean.Grind.Ring.intCast_sub] at z;grind only
  have a := slack _ _ _ _ d m e l r
  unfold box at a hx
  unfold err at hx
  apply project u v hv y eq T q <;> unfold err <;> grind only

end AffineGeometry59

/- GeneralGeometry -/
namespace AffineGeometry59
variable {R : Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

def Window (x : R) (Y : Tab) : Prop :=
  ∃ b : R, 0<b ∧ ∀ u v : Nat, 0<v → ∀ y : R, y * zz R v = zz R u →
    -b ≤ y-x → y-x ≤ b →
      (Y.1.1*v - Y.1.2*u).natAbs * Y.1.2.natAbs ≤ 2*v ∧
      (Y.2.1*v - Y.2.2*u).natAbs * Y.1.2.natAbs ≤ 2*v

theorem neighborhood {x : R} {g : Nat→Int} (t : Tiny R) (hg : ∀ i, 1≤g i)
    (errBound : Short x g) (n : Nat) (hn : 0<n) : Window x (frame g n) := by
  have q := qone (R:=R) hg hn
  have h : 0 < zz R (frame g n).1.2 := Std.lt_of_lt_of_le Lean.Grind.OrderedRing.zero_lt_one q
  have h' := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h h
  rw [Lean.Grind.Semiring.mul_zero] at h'
  obtain ⟨b,bp,e⟩ := t _ h'
  have s := (ordered hg (n-1)).2.2
  rw [Nat.sub_add_cancel hn] at s
  obtain ⟨r,w⟩ := errBound n hn
  refine ⟨b,bp,?_⟩
  intro u v hv y eq l a
  exact ⟨robust _ _ _ (by omega) (Std.le_refl _) r _ e _ _ hv _ eq l a,
    robust _ _ _ s.2.1 s.2.2 w _ e _ _ hv _ eq l a⟩

theorem regular (large : Large R) (tiny : Tiny R) (x : R) (g : Nat→Int) (f : Nat→R)
    (hg : ∀ i, 1 ≤ g i) (hf : ∀ n, 0 < f n ∧ f n < 1)
    (init : zz R (g 0) + f 0 = x)
    (later : ∀ n, (zz R (g (n+1)) + f (n+1)) * f n = 1)
    (p off : Nat) (hp : 0<p) (base : Fin p → Int) (step : Fin p → Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, g (off+k*p+i.val) = base i + (k:Int)*step i) :
    (∃ A B C : Int, A ≠ 0 ∧ zz R A + zz R B*x + zz R C*(x*x) = 0) ∨
    ∃ (word : List (Nat × Nat)) (W : Nat → Tab),
      let X := W 0
      (∃ t ∈ word, 0<t.2) ∧ 0 < X.1.2 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ X.1.2 ∧
      (det X).natAbs = 1 ∧
      (∀ k : Nat, W (k+1) = word.foldl (letter k) (W k)) ∧
      (∀ k : Nat, Window x (W k)) := by
  have errBound := pointwise x g f hg hf init later
  rcases digits hg hp base step h with s|⟨word,u,a⟩
  · exact Or.inl (periodic large hg errBound off p hp s)
  right
  let m := off + 2*p + 0*p
  have hm : 0 < m := by unfold m;omega
  have q := (ordered hg (m-1)).2.2
  rw [Nat.sub_add_cancel hm] at q
  refine ⟨word,fun k => frame g (off+2*p+k*p),u,?_,q.2.1,q.2.2,
    unimodular _ _,a,?_⟩
  · change 0 < (frame g m).1.2
    exact Int.lt_of_lt_of_le (by decide : (0:Int)<1) q.1
  · intro k
    exact neighborhood tiny hg errBound _ (by omega)

end AffineGeometry59

/- StreamGeometry -/
namespace AffineGeometry59

theorem allSome {S : Type} (a : Nat→Option S)
    (stops : ∀ i, a i = none → a (i+1) = none)
    (g : S→Int) {p off : Nat} (hp : 0 < p)
    (base : Fin p→Int) (step : Fin p→Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, (a (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) (n : Nat) :
    ∃ v, a n = some v := by
  cases eq : a n with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have hk : ∀ k : Nat, a (n+k) = none := by
      intro k
      induction k with
      | zero => exact eq
      | succ k ih => exact stops _ ih
    have l : n ≤ off+n*p := by
      have t := Nat.mul_le_mul_left n hp
      omega
    have f : a (off+n*p) = none := by
      have e := hk (off+n*p-n)
      rwa [Nat.add_sub_of_le l] at e
    have j := h n ⟨0,hp⟩
    dsimp only [Nat.add_zero] at j
    rw [f] at j
    contradiction

variable {R : Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem streamGeometry (large : Large R) (tiny : Tiny R) (x : R) {S : Type}
    (a : Nat→Option S) (g : S→Int) (f : S→R)
    (stops : ∀ i, a i = none → a (i+1) = none)
    (head : ∀ u, a 0 = some u → 1 ≤ g u ∧ zz R (g u) + f u = x)
    (parts : ∀ n u, a n = some u → 0 ≤ f u ∧ f u < 1)
    (succ : ∀ n u v, a n = some u → a (n+1) = some v →
        f u ≠ 0 ∧ 1 ≤ g v ∧ (zz R (g v) + f v)*f u = 1)
    (p off : Nat) (hp : 0 < p) (base : Fin p→Int) (step : Fin p→Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, (a (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) :
    (∃ A B C : Int, A ≠ 0 ∧ zz R A + zz R B*x + zz R C*(x*x) = 0) ∨
    ∃ (word : List (Nat × Nat)) (W : Nat → Tab),
      let X := W 0
      (∃ t ∈ word, 0<t.2) ∧ 0 < X.1.2 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ X.1.2 ∧
      (det X).natAbs = 1 ∧
      (∀ k : Nat, W (k+1) = word.foldl (letter k) (W k)) ∧
      (∀ k : Nat, Window x (W k)) := by
  have s := allSome a stops g hp base step h
  let r := fun n => Classical.choose (s n)
  have t : ∀ n, a n = some (r n) := fun n => Classical.choose_spec (s n)
  have u := head _ (t 0)
  have d := fun n => succ _ _ _ (t n) (t (n+1))
  refine regular large tiny x (fun n => g (r n)) (fun n => f (r n))
     ?_ ?_ u.2 (fun n => (d n).2.2) p off hp base step ?_
  · intro i
    cases i with
    | zero => exact u.1
    | succ i => exact (d i).2.1
  · intro n
    have b := parts n _ (t n)
    have e := (d n).1
    exact ⟨by grind only,b.2⟩
  · intro k i
    have e := h k i
    rw [t] at e
    exact Option.some.inj e

end AffineGeometry59

/- NoQuadratic -/
namespace AffineGeometry59
variable {R : Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem monoInt {a b : Int} (h : a ≤ b) : zz R a ≤ zz R b := by
  have t : 0 ≤ zz R (b-a) :=
    Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  simp only [zz,Lean.Grind.Ring.intCast_sub] at t;grind only

theorem oneThird (t : Tiny R) (j : Int) : ∃ b : R, 0<b ∧
    ∀ u : R, -b ≤ u → u ≤ b → box (3*u*zz R j) := by
  let l := zz R (j.natAbs:Int)
  have pos : 0 ≤ l := Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have p := Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have h : 0 < 3*l+1 := by grind only
  obtain ⟨b,bp,be⟩ := t _ h
  refine ⟨b,bp,?_⟩
  intro u un up
  have x := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right un (Std.le_of_lt h)
  have y := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right up (Std.le_of_lt h)
  have e : box (u * (3*l)) :=
    contract u (3*l) (3*l+1) (by grind only) (by grind only) (by unfold box;grind only)
  have f : (j.natAbs : Int) = j ∨ (j.natAbs : Int) = -j := by omega
  unfold box at e ⊢
  unfold l at e
  rcases f with f|f
  · rw [f] at e;grind only
  · rw [f] at e
    simp only [zz,Lean.Grind.Ring.intCast_neg] at e
    grind only

theorem between (N : Nat) (hN : 0<N) (j : Int) (D : Nat)
    (h : N ≤ j.natAbs * D) (z : R) (e : z * zz R N = zz R j * zz R D)
    (bounds : -2 ≤ 3*z ∧ 3*z ≤ 2) : False := by
  have pos : 0 < zz R N := Lean.Grind.OrderedRing.pos_intCast_of_pos _ (by omega)
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right bounds.1 (Std.le_of_lt pos)
  have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right bounds.2 (Std.le_of_lt pos)
  rw [←Int.natAbs_natCast D,←Int.natAbs_mul] at h
  have k : (N:Int) ≤ j*D ∨ (N:Int) ≤ -(j*D) := by omega
  rcases k with k|k
  · have m := monoInt (R:=R) k
    simp only [zz,Lean.Grind.Ring.intCast_mul] at m
    grind only
  · have m := monoInt (R:=R) k
    simp only [zz,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_mul] at m
    grind only

theorem forbidden {N : Nat} (hN : 0<N) (A B C : Int) (D : Nat)
    (x y z : R) (u v : Int)
    (eq : zz R A + zz R B*x + zz R C*(x*x) = 0)
    (e : y * zz R N = zz R u) (f : z * zz R N = zz R v)
    (b : box (3*(y-x)*zz R (B*D))) (c : box (3*(z-x*x)*zz R (C*D)))
    (h : N ≤ (A*N+B*u+C*v).natAbs * D) : False := by
  apply between N hN _ D h ((zz R A + zz R B*y + zz R C*z)*zz R D)
  · simp only [zz,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    grind only
  · clear h e f hN u v N
    have iden : 3 * ((zz R A + zz R B*y + zz R C*z) * zz R D)
        = 3*(y-x)*zz R (B*D) + 3*(z-x*x)*zz R (C*D) := by
      simp only [zz,Lean.Grind.Ring.intCast_mul]
      grind only
    rw [iden]
    unfold box at b c
    grind only

end AffineGeometry59

/- NoConstant -/
namespace AffineGeometry59
open Mirror59.Pencil Mirror59.Pencil.Taylor Mirror59.Pencil.Hermite

variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]

/-- Convergence of the ordinary Taylor sections with denominator aⁿ n!. -/
def Sections (a j : Nat) (x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ M : Nat, ∀ n, M ≤ n → ∃ y : R,
    y * zz R (den a n : Int) = zz R (num a j n : Int) ∧ -ε ≤ y - x ∧ y - x ≤ ε

variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem notQuadratic (tiny : Tiny R) {a j : Nat} (ha : 0 < a) (hj : 0 < j)
    {x : R} (s : Sections a j x) (t : Sections a (2*j) (x*x))
    {A B C : Int} (hA : A ≠ 0)
    (eq : zz R A + zz R B*x + zz R C*(x*x) = 0) : False := by
  obtain ⟨D,K,h⟩ := separated ha hj hA B C
  obtain ⟨b,bp,be⟩ := oneThird tiny (B*D)
  obtain ⟨c,cp,ce⟩ := oneThird tiny (C*D)
  obtain ⟨M,bu⟩ := s b bp
  obtain ⟨L,cu⟩ := t c cp
  let n := K+M+L
  obtain ⟨y,e,yl,yr⟩ := bu n (by unfold n;omega)
  obtain ⟨z,f,zl,zr⟩ := cu n (by unfold n;omega)
  exact forbidden (posDen ha n) A B C D x y z _ _ eq e f
      (be _ yl yr) (ce _ zl zr) (h n (by unfold n;omega))

end AffineGeometry59

/- Necessity -/
namespace Mirror59.Pencil.CF

abbrev Both := (Int × Int) × (Int × Int)
def unpack (X : Both) : M := ⟨X.1.1,X.2.1,X.1.2,X.2.2⟩
def appendLetter (n : Nat) (Y : Both) (t : Letter) : Both :=
  let d : Int := ((t.1+1+n*t.2 : Nat) : Int)
  ((Y.1.1*d + Y.2.1,Y.1.2*d + Y.2.2),Y.1)

theorem foldBlock (p : Word) (k : Nat) (X : Both) :
    unpack (p.foldl (appendLetter k) X) = mul (unpack X) (block p k) := by
  induction p generalizing X with
  | nil => simp only [List.foldl_nil, mul, block, diag, Int.mul_one, Int.mul_zero, Int.add_zero,
      Int.zero_add]
  | cons t p ih =>
    rw [List.foldl_cons,ih,block,←mulAssoc]
    have e : unpack (appendLetter k X t) = mul (unpack X) (step t k) := by
      simp only [unpack, appendLetter, Int.natCast_add, Int.cast_ofNat_Int, Int.natCast_mul, mul, step,
          digit, Int.mul_one, Int.mul_zero, Int.add_zero]
    rw [e]

theorem positiveDegree (p : Word) (g : ∃ t ∈ p, 0<t.2) : 0<degree p := by
  induction p with
  | nil => simp only [List.not_mem_nil, false_and, exists_const] at g
  | cons t p ih =>
    obtain ⟨s,hs,h⟩ := g
    rw [degree]
    rcases List.mem_cons.mp hs with rfl | w
    · unfold moving
      split <;> omega
    · exact Nat.add_pos_right _ (ih ⟨s,w,h⟩)

end Mirror59.Pencil.CF

namespace AffineGeometry59
open Mirror59.Pencil Mirror59.Pencil.CF

variable {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]

theorem affineTracks {a q : Nat} (ha : 0<a) (hq : 0<q) (cop : Nat.Coprime a q)
    (p : Word) (W : Nat→Tab) {x : R} (s : Sections a (2*q) x)
    (g : ∃ t ∈ p, 0 < t.2)
    (c : 0 < (W 0).1.2) (d : 0 ≤ (W 0).2.2) (dc : (W 0).2.2 ≤ (W 0).1.2)
    (unit : (det (W 0)).natAbs = 1)
    (move : ∀ k, W (k+1) = p.foldl (letter k) (W k))
    (track : ∀ k, Window x (W k)) : q=1 := by
  let T := fun k => unpack (W k)
  have base : Prefix p T := by
    refine ⟨⟨c,d,dc⟩,unit,?_⟩
    intro k
    unfold T
    rw [move k]
    exact foldBlock p k (W k)
  refine Taylor.integralOfTracks ha hq cop (positiveDegree p g) base ?_
  intro k N
  obtain ⟨ε,he,hw⟩ := track k
  obtain ⟨M,m⟩ := s ε he
  obtain ⟨y,e,l,r⟩ := m (M+N) (by omega)
  exact ⟨M+N,by omega,hw _ _ (Taylor.posDen ha _) y e l r⟩

variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- Only ordinary exponential series at r = 2q/a and 2r and the elementary
stream recurrences are used. Both the constant and moving words are covered. -/
theorem necessity (large : Large R) (tiny : Tiny R)
    {a q : Nat} (ha : 0<a) (hq : 0<q) (cop : Nat.Coprime a q)
    (x : R) (s : Sections a (2*q) x) (t : Sections a (2*(2*q)) (x*x))
    {S : Type} (seq : Nat→Option S) (g : S→Int) (f : S→R)
    (stops : ∀ i, seq i = none → seq (i+1) = none)
    (head : ∀ u, seq 0 = some u → 1 ≤ g u ∧ zz R (g u) + f u = x)
    (parts : ∀ n u, seq n = some u → 0 ≤ f u ∧ f u < 1)
    (succ : ∀ n u v, seq n = some u → seq (n+1) = some v →
        f u ≠ 0 ∧ 1 ≤ g v ∧ (zz R (g v) + f v)*f u = 1)
    (p off : Nat) (hp : 0 < p) (base : Fin p→Int) (step : Fin p→Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, (seq (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) : q = 1 := by
  rcases streamGeometry large tiny x seq g f stops head parts succ p off hp base step h with
    ⟨A,B,C,hA,e⟩ | ⟨w,W,u,c,d,dc,unit,move,win⟩
  · exact (notQuadratic tiny ha (Nat.mul_pos (by decide) hq) s t hA e).elim
  · exact affineTracks ha hq cop w W s u c d dc unit move win

end AffineGeometry59

/- SectionBridge -/
namespace AffineGeometry59
open Mirror59 Mirror59.Pencil.Taylor

variable {R : Type} [Lean.Grind.CommRing R]

theorem zzNatMul (R : Type) [Lean.Grind.CommRing R] (u v : Nat) :
    zz R ((u * v : Nat) : Int) = zz R (u : Int) * zz R (v : Int) := by
  simp only [zz,Int.natCast_mul,Lean.Grind.Ring.intCast_mul]

theorem zzNatPow (R : Type) [Lean.Grind.CommRing R] (u n : Nat) :
    zz R ((u ^ n : Nat) : Int) = zz R (u : Int) ^ n := by
  simp only [zz,Int.natCast_pow,Lean.Grind.Ring.intCast_pow]

theorem termScale (a j n : Nat) (r z : R) (e : r * zz R a = zz R j)
    (h : z * zz R (fact n) = r^n) :
    z * zz R (den a n) = zz R ((j^n:Nat):Int) := by
  rw [den,zzNatMul,zzNatPow,zzNatPow,←e,Lean.Grind.CommSemiring.mul_pow,←h]
  grind only

/-- The n-th section includes the term of degree n. No limit,
archimedean hypothesis or field division is needed in this identity. -/
theorem numeratorIdentity (a j : Nat) (r : R) (e : r * zz R a = zz R j)
    (w : Nat→R) (init : w 0 = 1)
    (h : ∀ n : Nat, (w (n+1) - w n) * zz R (fact (n+1)) = r^(n+1))
    (n : Nat) : w n * zz R (den a n) = zz R (num a j n) := by
  induction n with
  | zero =>
    have t : den a 0 = 1 := by simp only [den, Nat.pow_zero, fact, Nat.mul_one]
    rw [init,t,num,Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    have u := termScale a j (n+1) r _ e (h n)
    rw [denStep,zzNatMul] at u
    rw [num,denStep,zzNatMul,Int.natCast_add]
    simp only [zz,Lean.Grind.Ring.intCast_add,Int.natCast_mul,Lean.Grind.Ring.intCast_mul] at u ⊢
    grind only

variable [LE R] [LT R]

theorem fromPartialSums (a j : Nat) (r x : R) (e : r * zz R a = zz R j)
    (w : Nat→R) (init : w 0 = 1)
    (h : ∀ n : Nat, (w (n+1) - w n) * zz R (fact (n+1)) = r^(n+1))
    (converges : ∀ ε : R, 0 < ε → ∃ M : Nat, ∀ n, M ≤ n →
      -ε ≤ w n - x ∧ w n - x ≤ ε) : Sections a j x := by
  intro ε he
  obtain ⟨M,t⟩ := converges ε he
  exact ⟨M,fun n hn => ⟨w n,numeratorIdentity _ _ _ e w init h n,t n hn⟩⟩

end AffineGeometry59

/- PieceBridge -/
namespace AffineGeometry59

variable {R S : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
   [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem inverseLarge (u v : R) (hu : 0<u) (lt : u<1) (inv : v*u = 1) : 1<v := by
  rcases Std.le_total (a:=v) (b:=1) with e|e
  · have d := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right e (Std.le_of_lt hu)
    grind only
  · by_cases h : v=1
    · rw [h,Lean.Grind.Semiring.one_mul] at inv;grind only
    · grind only

variable [DecidableEq R]

theorem throughPieces
    (large : Large R) (inverse : R→R) (inv : ∀ t : R, 0<t → 0 < inverse t ∧ inverse t * t = 1)
    {a q : Nat} (ha : 0<a) (hq : 0<q) (cop : Nat.Coprime a q)
    (x : R) (hx : 1 < x) (s : Sections a (2*q) x) (t : Sections a (2*(2*q)) (x*x))
    (cut : R→S) (g : S→Int) (f : S→R)
    (head : ∀ y, 1 < y → 1 ≤ g (cut y))
    (parts : ∀ y, 0 ≤ f (cut y) ∧ f (cut y) < 1)
    (total : ∀ y, zz R (g (cut y)) + f (cut y) = y)
    (seq : Nat→Option S) (init : seq 0 = some (cut x))
    (next : ∀ n, seq (n+1) = (seq n).bind
      (fun u => if f u = 0 then none else some (cut (inverse (f u)))))
    (p off : Nat) (hp : 0 < p) (base : Fin p→Int) (step : Fin p→Nat)
    (h : ∀ k : Nat, ∀ i : Fin p, (seq (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) : q = 1 := by
  have all : ∀ n u, seq n = some u → 0 ≤ f u ∧ f u < 1 := by
    intro n u e
    cases n with
    | zero =>
      have v := Option.some.inj (e.symm.trans init)
      rw [v];exact parts _
    | succ n =>
      rw [next] at e
      cases d : seq n with
      | none => rw [d] at e;contradiction
      | some v =>
        rw [d] at e
        change (if f v = 0 then none else some (cut (inverse (f v)))) = some u at e
        split at e
        · contradiction
        · have t := Option.some.inj e
          rw [←t];exact parts _
  have tiny : Tiny R := fun d hd => ⟨inverse d,inv d hd⟩
  refine necessity large tiny ha hq cop x s t seq g f ?_ ?_ all ?_ p off hp base step h
  · intro n e
    rw [next,e];rfl
  · intro u e
    rw [Option.some.inj (e.symm.trans init)]
    exact ⟨head _ hx,total _⟩
  · intro n u v e j
    rw [next,e] at j
    change (if f u = 0 then none else some (cut (inverse (f u)))) = some v at j
    by_cases z : f u = 0
    · rw [if_pos z] at j;contradiction
    rw [if_neg z] at j
    have b := all _ _ e
    have pos : 0 < f u := by grind only
    have id := (inv _ pos).2
    have lt := inverseLarge _ _ pos b.2 id
    rw [←Option.some.inj j,total]
    exact ⟨z,head _ lt,id⟩

end AffineGeometry59

/- RationalBridge -/
namespace AffineGeometry59

theorem arithmeticInput (r : Rat) (hr : 0<r) :
    let s := 2/r
    0 < s.num.natAbs ∧ r*(s.num.natAbs:Rat) = ((2*s.den:Nat):Rat) := by
  let s := 2/r
  have rs : s*r=2 := Rat.div_mul_cancel (Rat.ne_of_lt hr).symm
  have pos : 0 < s := (Rat.mul_pos_iff_of_pos_right hr).mp (by rw [rs];decide)
  have nn : 0 ≤ s.num := Rat.num_nonneg.mpr (Rat.lt_iff_le_and_ne.mp pos).1
  have nz : s.num ≠ 0 := fun z => Rat.ne_of_lt pos (Rat.num_eq_zero.mp z).symm
  have d : (s.num:Rat) / s.den = s := (Rat.mkRat_eq_div _ _).symm.trans (Rat.mkRat_self _)
  have m : s * s.den = (s.num:Rat) := by
    refine (congrArg (fun z : Rat => z*s.den) d.symm).trans ?_
    exact Rat.div_mul_cancel (Rat.ne_of_lt (Rat.natCast_pos.mpr s.den_pos)).symm
  refine ⟨Int.natAbs_pos.mpr nz, ?_⟩
  change r*(s.num.natAbs:Rat) = ((2*s.den:Nat):Rat)
  rw [←Rat.intCast_natCast,Int.natAbs_of_nonneg nn,←m,←Rat.mul_assoc,Rat.mul_comm r s,rs,
    Rat.natCast_mul]
  rfl

variable {R S : Type} [Lean.Grind.CommRing R] [LE R] [LT R]

/-- Usual partial sums through degree n converge to x. -/
def Ordinary (u x : R) : Prop :=
  ∃ w : Nat→R, w 0 = 1 ∧
    (∀ n : Nat, (w (n+1) - w n) * zz R (Mirror59.fact (n+1)) = u^(n+1)) ∧
    ∀ ε : R, 0 < ε → ∃ M : Nat, ∀ n, M ≤ n → -ε ≤ w n - x ∧ w n - x ≤ ε

variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
   [DecidableEq R]

theorem rationalNecessity
    (large : Large R) (inverse : R→R) (inv : ∀ t : R, 0<t → 0 < inverse t ∧ inverse t * t = 1)
    (incl : Rat→R)
    (incNat : ∀ n : Nat, incl (n:Rat) = zz R n)
    (incMul : ∀ u v : Rat, incl (u*v) = incl u * incl v)
    (incPos : ∀ r : Rat, 0<r → 0 < incl r)
    (E : R→R) (gt : ∀ y, 0<y → 1 < E y)
    (twice : ∀ y, E (y+y) = E y * E y) (sum : ∀ y, Ordinary y (E y))
    (cut : R→S) (g : S→Int) (f : S→R)
    (head : ∀ y, 1 < y → 1 ≤ g (cut y))
    (parts : ∀ y, 0 ≤ f (cut y) ∧ f (cut y) < 1)
    (total : ∀ y, zz R (g (cut y)) + f (cut y) = y)
    (seq : R→Nat→Option S) (init : ∀ x, seq x 0 = some (cut x))
    (next : ∀ x n, seq x (n+1) = (seq x n).bind
      (fun u => if f u = 0 then none else some (cut (inverse (f u))))) :
    ∀ r : Rat, 0<r → (∃ p : Nat, ∃ base : Fin p→Int, ∃ step : Fin p→Nat,
      0<p ∧ ∃ off : Nat, ∀ k : Nat, ∀ i : Fin p,
        (seq (E (incl r)) (off+k*p+i.val)).map g = some (base i+(k:Int)*step i)) →
        ∃ k : Int, 2/r = (k:Rat) := by
  intro r hr pat
  obtain ⟨p,b,z,hp,off,h⟩ := pat
  let s := 2/r
  let a := s.num.natAbs
  let q := s.den
  obtain ⟨ha,m⟩ := arithmeticInput r hr
  have v : incl r * zz R a = zz R ((2*q:Nat):Int) := by
    change r * (a:Rat) = ((2*q:Nat):Rat) at m
    have b := congrArg incl m
    rw [incMul,incNat,incNat] at b
    exact b
  have d : (incl r + incl r) * zz R a = zz R ((2*(2*q):Nat):Int) := by
    rw [zzNatMul]
    have tt : zz R (2:Nat) = 2 := by
      change zz R (2:Int) = 2
      exact Lean.Grind.Ring.intCast_ofNat 2
    rw [tt,←v]
    grind only
  obtain ⟨w,w0,wf,wc⟩ := sum (incl r)
  obtain ⟨u,u0,uf,uc⟩ := sum (incl r + incl r)
  rw [twice] at uc
  have one : s.den = 1 :=
    throughPieces large inverse inv ha s.den_pos s.reduced _ (gt _ (incPos r hr))
      (fromPartialSums a (2*q) _ _ v w w0 wf wc)
      (fromPartialSums a (2*(2*q)) _ _ d u u0 uf uc)
      cut g f head parts total _ (init _) (next _) p off hp b z h
  refine ⟨s.num, ?_⟩
  change s = (s.num:Rat)
  exact Rat.ext (Rat.num_intCast s.num).symm (one.trans (Rat.den_intCast s.num).symm)

end AffineGeometry59

/- Exact H3 bridge, for insertion after the credited Init core.
   Core: science-prince/ai-math-research-2026#163, RationalFloor-v1 packet.
   Credit: @science-prince. Original reduction and target: @RGerhardt-Pressmind.
-/
namespace Row59MathlibAdapter

open Filter GenContFract
open scoped Topology

private theorem zzReal (z : ℤ) : AffineGeometry59.zz ℝ z = (z : ℝ) :=
  rfl

private theorem factEq (n : ℕ) : Mirror59.fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Mirror59.fact, Nat.factorial_succ, ih, Nat.mul_comm]

private theorem realLarge : AffineGeometry59.Large ℝ := by
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ)/t)
  refine ⟨k, ?_⟩
  rw [zzReal, Int.cast_natCast, mul_comm t]
  exact (div_lt_iff₀ ht).mp hk

private theorem expOrdinary (y : ℝ) :
    AffineGeometry59.Ordinary y (Real.exp y) := by
  let u (i : ℕ) : ℝ := y^i / (Nat.factorial i : ℝ)
  let w (n : ℕ) : ℝ := (Finset.range (n+1)).sum u
  have hs : HasSum u (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hlimit : Tendsto w atTop (𝓝 (Real.exp y)) :=
    hs.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨w, ?_, ?_, ?_⟩
  · simp [w, u]
  · intro n
    have he : w (n+1) = w n + u (n+1) := Finset.sum_range_succ u (n+1)
    rw [he, add_sub_cancel_left, zzReal, Int.cast_natCast, factEq]
    exact div_mul_cancel₀ _ (by positivity)
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlimit ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h : |w n - Real.exp y| < ε := by
      simpa only [Real.dist_eq] using hN n hn
    exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

theorem exactH3 : OMA.R_mo_118128_R1.H3 := by
  intro r hr hasPeriod
  simp only [OMA.S_mo_118128.HasPeriod, OMA.S_mo_118128.Expands] at hasPeriod
  obtain ⟨p, base, step, hp, off, hdigits⟩ := hasPeriod
  refine AffineGeometry59.rationalNecessity
    (R := ℝ) (S := IntFractPair ℝ)
    realLarge (fun t => t⁻¹) (fun t ht => ⟨inv_pos.mpr ht, inv_mul_cancel₀ ht.ne'⟩)
    (fun u : ℚ => (u : ℝ))
    (fun n => by rw [zzReal, Int.cast_natCast, Rat.cast_natCast])
    (fun u v => Rat.cast_mul u v)
    (fun u hu => (Rat.cast_pos (K := ℝ)).mpr hu)
    Real.exp (fun y hy => Real.one_lt_exp_iff.mpr hy)
    (fun y => Real.exp_add y y) expOrdinary
    IntFractPair.of IntFractPair.b IntFractPair.fr
    ?_ ?_ ?_ IntFractPair.stream (fun _ => rfl) (fun _ _ => rfl) r hr
    ⟨p, base, step, hp, off, hdigits⟩
  · intro y hy
    change (1 : ℤ) ≤ Int.floor y
    exact Int.le_floor.mpr (by simpa only [Int.cast_one] using hy.le)
  · intro y
    exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  · intro y
    change AffineGeometry59.zz ℝ (Int.floor y) + Int.fract y = y
    rw [zzReal]
    exact Int.floor_add_fract y

end Row59MathlibAdapter

theorem OMA.solution : OMA.R_mo_118128_R1.H3 := Row59MathlibAdapter.exactH3
