import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.Nat.Coprime

namespace WiderFibCore

def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibN n + fibN (n + 1)

def prev (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => fibN k

theorem fib_zero : fibN 0 = 0 := rfl
theorem fib_one : fibN 1 = 1 := rfl
theorem fib_two : fibN 2 = 1 := rfl
theorem fib_add_two (n : Nat) : fibN (n + 2) = fibN n + fibN (n + 1) := rfl
theorem prev_succ (n : Nat) : prev (n + 1) = fibN n := rfl
theorem fib_succ (n : Nat) : fibN (n + 1) = fibN n + prev n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [fib_add_two n, prev_succ n, Nat.add_comm]

theorem fib_add (m n : Nat) :
    fibN (m + n) = fibN m * fibN (n + 1) + prev m * fibN n := by
  let T (k : Nat) := fibN (m + k) = fibN m * fibN (k + 1) + prev m * fibN k
  have h (k : Nat) : T k ∧ T (k + 1) := by
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · change fibN (m + 0) = fibN m * fibN 1 + prev m * fibN 0
        rw [Nat.add_zero, fib_one, fib_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      · change fibN (m + 1) = fibN m * fibN 2 + prev m * fibN 1
        rw [fib_two, fib_one, Nat.mul_one, Nat.mul_one]
        exact fib_succ m
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change T (k + 2)
      simp only [T] at *
      rw [← Nat.add_assoc m k 2, fib_add_two (m + k), Nat.add_assoc m k 1, ih.1, ih.2,
        show k + 2 + 1 = (k + 1) + 2 by rfl, fib_add_two (k + 1), fib_add_two k,
        Nat.mul_add, Nat.mul_add]
      simp only [Nat.mul_add]
      ac_rfl
  exact (h n).1

theorem fib_double (n : Nat) :
    fibN (2 * n) = fibN n * (2 * prev n + fibN n) := by
  rw [Nat.two_mul, fib_add n n, fib_succ n, Nat.two_mul]
  simp only [Nat.mul_add, Nat.mul_comm (prev n) (fibN n)]
  simp only [Nat.add_left_comm, Nat.add_comm]

theorem fib_double_add_one (n : Nat) :
    fibN (2 * n + 1) = (fibN (n + 1)) * (fibN (n + 1)) + fibN n * fibN n := by
  have h : 2 * n + 1 = (n + 1) + n := by
    rw [Nat.two_mul]
    simp only [Nat.add_assoc, Nat.add_comm]
  rw [h, fib_add (n + 1) n, prev_succ n]

theorem prev_double (n : Nat) : prev (2 * n) = fibN n * fibN n + prev n * prev n := by
  cases n with
  | zero => rfl
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by rw [Nat.mul_add]
    rw [h, prev_succ (2 * k + 1), fib_double_add_one k, prev_succ k]

def pair (n : Nat) : Nat × Nat := (fibN n, prev n)

def step (z : Nat × Nat) (b : Bool) : Nat × Nat :=
  let a := z.1
  let c := z.2
  let x := a * (2 * c + a)
  if b then ((a + c) * (a + c) + a * a, x) else (x, a * a + c * c)

theorem step_pair (n : Nat) (b : Bool) :
    step (pair n) b = pair (2 * n + if b then 1 else 0) := by
  cases b with
  | false => simp [step, pair, fib_double, prev_double]
  | true => simp [step, pair, fib_double, fib_double_add_one, prev_succ, fib_succ n]

def index (n : Nat) (bs : List Bool) : Nat :=
  bs.foldl (fun m b => 2 * m + if b then 1 else 0) n

theorem fold_step_pair (bs : List Bool) (n : Nat) :
    bs.foldl step (pair n) = pair (index n bs) := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl step (step (pair n) b) = pair (index (2 * n + if b then 1 else 0) bs)
    rw [step_pair, ih]

def modPair (p : Nat) (z : Nat × Nat) : Nat × Nat := (z.1 % p, z.2 % p)

private theorem add_mod_congr {p a a' b b' : Nat}
    (ha : a % p = a' % p) (hb : b % p = b' % p) : (a + b) % p = (a' + b') % p := by
  calc
    _ = (a % p + b % p) % p := Nat.add_mod _ _ _
    _ = (a' % p + b' % p) % p := by rw [ha,hb]
    _ = _ := (Nat.add_mod _ _ _).symm

private theorem mul_mod_congr {p a a' b b' : Nat}
    (ha : a % p = a' % p) (hb : b % p = b' % p) : (a * b) % p = (a' * b') % p := by
  calc
    _ = (a % p * (b % p)) % p := Nat.mul_mod _ _ _
    _ = (a' % p * (b' % p)) % p := by rw [ha,hb]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem step_mod_reduce (p : Nat) (z : Nat × Nat) (b : Bool) :
    modPair p (step (modPair p z) b) = modPair p (step z b) := by
  obtain ⟨a,c⟩ := z
  have ha := Nat.mod_mod a p
  have hc := Nat.mod_mod c p
  have hx := mul_mod_congr ha (add_mod_congr (mul_mod_congr (rfl : 2 % p = 2 % p) hc) ha)
  have hsum := add_mod_congr ha hc
  have h0 := add_mod_congr (mul_mod_congr ha ha) (mul_mod_congr hc hc)
  have h1 := add_mod_congr (mul_mod_congr hsum hsum) (mul_mod_congr ha ha)
  cases b
  · exact Prod.ext hx h0
  · exact Prod.ext h1 hx

theorem fold_mod_reduce (p : Nat) (bs : List Bool) (z : Nat × Nat) :
    bs.foldl (fun x b => modPair p (step x b)) (modPair p z) =
      modPair p (bs.foldl step z) := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    change bs.foldl (fun x b => modPair p (step x b)) (modPair p (step (modPair p z) b)) =
      modPair p (bs.foldl step (step z b))
    rw [step_mod_reduce, ih]

/-- The modular evaluator computes exactly the recurrence value at the given binary index. -/
theorem binary_fib_mod (p : Nat) (bs : List Bool) :
    (bs.foldl (fun x b => modPair p (step x b)) (modPair p (0, 1))).1 =
      fibN (index 0 bs) % p := by
  change (bs.foldl (fun x b => modPair p (step x b)) (modPair p (pair 0))).1 = _
  rw [fold_mod_reduce, fold_step_pair]
  rfl

theorem pair_coprime (n : Nat) : Nat.Coprime (prev n) (fibN n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.gcd (prev (n+1)) (fibN (n+1)) = 1
    rw [prev_succ n, fib_succ n, Nat.gcd_self_add_right]
    exact Nat.Coprime.symm ih

theorem gcd_period_add (m n : Nat) :
    Nat.gcd (fibN m) (fibN (n + m)) = Nat.gcd (fibN m) (fibN n) := by
  rw [Nat.add_comm n m, fib_add m n, Nat.gcd_mul_left_add_right]
  exact (pair_coprime m).gcd_mul_left_cancel_right (fibN n)

theorem gcd_period_mul (m n k : Nat) :
    Nat.gcd (fibN m) (fibN (n + k * m)) = Nat.gcd (fibN m) (fibN n) := by
  induction k with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, gcd_period_add, ih]

theorem fib_gcd (m n : Nat) : fibN (Nat.gcd m n) = Nat.gcd (fibN m) (fibN n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp only [Nat.gcd_zero_left, fib_zero]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec m n, ih]
    calc
      _ = Nat.gcd (fibN m) (fibN (n % m)) := Nat.gcd_comm _ _
      _ = Nat.gcd (fibN m) (fibN (n % m + n / m * m)) := (gcd_period_mul m (n % m) (n / m)).symm
      _ = _ := by rw [Nat.mod_add_div']

#print axioms pair_coprime
#print axioms fib_gcd

#print axioms fib_add
#print axioms step_pair
#print axioms binary_fib_mod

def bits (width n : Nat) : List Bool :=
  match width with
  | 0 => []
  | k + 1 => bits k (n / 2) ++ [n % 2 == 1]

private theorem mod2_as_bit (n : Nat) :
    (if n % 2 == 1 then 1 else 0) = n % 2 := by
  have h := Nat.mod_lt n (by decide : 0 < 2)
  cases e : n % 2 with
  | zero => rfl
  | succ z =>
    rw [e] at h
    have z0 : z = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Nat.lt_of_succ_lt_succ h))
    subst z
    rfl

theorem index_bits (w n : Nat) (h : n < 2 ^ w) : index 0 (bits w n) = n := by
  induction w generalizing n with
  | zero =>
    have hn : n < 1 := by simpa only [Nat.pow_zero] using h
    have e : n = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    subst n
    rfl
  | succ k ih =>
    have hd : n / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [Nat.pow_succ] using h
    change index 0 (bits k (n / 2) ++ [n % 2 == 1]) = n
    unfold index
    rw [List.foldl_append]
    change 2 * index 0 (bits k (n / 2)) + (if n % 2 == 1 then 1 else 0) = n
    rw [ih _ hd, mod2_as_bit, Nat.div_add_mod]

def fastResidue (p w n : Nat) : Nat :=
  ((bits w n).foldl (fun x b => modPair p (step x b)) (modPair p (0, 1))).1

theorem fastResidue_eq (p w n : Nat) (h : n < 2 ^ w) : fastResidue p w n = fibN n % p := by
  unfold fastResidue
  rw [binary_fib_mod, index_bits _ _ h]

theorem example_high_rank : 327529 ∣ fibN 4549 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← fastResidue_eq 327529 16 4549 (by decide)]
  decide +kernel

theorem example_low_absence : ¬ 327529 ∣ fibN 4548 := by
  intro hd
  have h := Nat.mod_eq_zero_of_dvd hd
  rw [← fastResidue_eq 327529 16 4548 (by decide)] at h
  have hh : fastResidue 327529 16 4548 ≠ 0 := by decide +kernel
  exact hh h

#print axioms index_bits
#print axioms fastResidue_eq
#print axioms example_high_rank
#print axioms example_low_absence

end WiderFibCore
