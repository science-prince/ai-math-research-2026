import Lean

namespace MSE158293

/-- Original recurrence, defined by its four residue cases. -/
def orig (n : Nat) : Nat :=
  6 * (n / 4) + match n % 4 with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 5

/-- Multiplication by 3/2 rounded to an integer, with ties to even. -/
def T (y : Nat) : Nat :=
  (3 * y + if y % 4 = 1 then 1 else 0) / 2

theorem cases4 (n : Nat) :
    n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

theorem shift_original (n : Nat) : T (n + 1) = orig n + 1 := by
  rcases cases4 n with h | h | h | h
  · have hn : (n + 1) % 4 = 1 := by omega
    simp [orig, T, h, hn] <;> omega
  · have hn : (n + 1) % 4 = 2 := by omega
    simp [orig, T, h, hn] <;> omega
  · have hn : (n + 1) % 4 = 3 := by omega
    simp [orig, T, h, hn] <;> omega
  · have hn : (n + 1) % 4 = 0 := by omega
    simp [orig, T, h, hn] <;> omega

def eps (y : Nat) : Int := 2 * (T y : Int) - 3 * (y : Int)

theorem eps0 (y : Nat) (h : y % 2 = 0) : eps y = 0 := by
  have hn : y % 4 ≠ 1 := by omega
  simp [eps, T, hn] <;> omega

theorem eps1 (y : Nat) (h : y % 4 = 1) : eps y = 1 := by
  simp [eps, T, h] <;> omega

theorem eps3 (y : Nat) (h : y % 4 = 3) : eps y = -1 := by
  have hn : y % 4 ≠ 1 := by omega
  simp [eps, T, hn] <;> omega

theorem T_odd_even (y : Nat) (h : y % 2 = 1) : T y % 2 = 0 := by
  rcases cases4 y with hc | hc | hc | hc
  · omega
  · simp [T, hc] <;> omega
  · omega
  · simp [T, hc] <;> omega

theorem T0_even (y : Nat) (h : y % 4 = 0) : T y % 2 = 0 := by
  simp [T, h] <;> omega

theorem T2_odd (y : Nat) (h : y % 4 = 2) : T y % 2 = 1 := by
  simp [T, h] <;> omega

theorem T_grows (y : Nat) (h : 0 < y) : y < T y := by
  by_cases hy : y % 4 = 1
  · simp [T, hy] <;> omega
  · have h₂ : 2 ≤ y := by omega
    simp [T, hy] <;> omega

def orbit (y : Nat) : Nat → Nat
  | 0 => y
  | n+1 => orbit (T y) n

/-- Integer numerator of the n-step backwards-scaled displacement. -/
def D (y : Nat) : Nat → Int
  | 0 => 0
  | n+1 => 2 * D (T y) n + (3 : Int)^n * eps y

theorem D_identity (y n : Nat) :
    D y n = (2 : Int)^n * (orbit y n : Int) - (3 : Int)^n * (y : Int) := by
  induction n generalizing y with
  | zero => simp [D, orbit]
  | succ n ih =>
    simp only [D, orbit, ih, eps, Int.pow_succ, Int.mul_sub]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

def radius (y : Nat) : Int := if y % 2 = 0 then 2 else 3

theorem D_bound (y n : Nat) :
    -(radius y * (3 : Int)^n) < 5 * D y n ∧
    5 * D y n < radius y * (3 : Int)^n := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y % 2 = 0 <;> simp [D, radius, hy] <;> decide
  | succ n ih =>
    have An := ih (T y)
    by_cases hy : y % 2 = 0
    · have he := eps0 y hy
      by_cases hz : T y % 2 = 0
      · simp [radius, hz] at An
        simp [D, he, radius, hy, Int.pow_succ]
        omega
      · simp [radius, hz] at An
        simp [D, he, radius, hy, Int.pow_succ]
        omega
    · have hy' : y % 2 = 1 := by omega
      have hz := T_odd_even y hy'
      simp [radius, hz] at An
      rcases cases4 y with hc | hc | hc | hc
      · omega
      · have he := eps1 y hc
        simp [D, he, radius, hy, Int.pow_succ]
        omega
      · omega
      · have he := eps3 y hc
        simp [D, he, radius, hy, Int.pow_succ]
        omega

theorem mod4_zero_bound (y n : Nat) (h : y % 4 = 0) :
    -(4 * (3 : Int)^(n+1)) < 15 * D y (n+1) ∧
    15 * D y (n+1) < 4 * (3 : Int)^(n+1) := by
  have hz := T0_even y h
  have ho : y % 2 = 0 := by omega
  have An := D_bound (T y) n
  simp [radius, hz] at An
  simp [D, eps0 y ho, Int.pow_succ]
  omega

theorem mod4_one_bound (y n : Nat) (h : y % 4 = 1) :
    (3 : Int)^(n+1) < 15 * D y (n+1) ∧
    5 * D y (n+1) < 3 * (3 : Int)^(n+1) := by
  have ho : y % 2 = 1 := by omega
  have hz := T_odd_even y ho
  have An := D_bound (T y) n
  simp [radius, hz] at An
  simp [D, eps1 y h, Int.pow_succ]
  omega

theorem mod4_three_bound (y n : Nat) (h : y % 4 = 3) :
    -(3 * (3 : Int)^(n+1)) < 5 * D y (n+1) ∧
    15 * D y (n+1) < -(3 : Int)^(n+1) := by
  have ho : y % 2 = 1 := by omega
  have hz := T_odd_even y ho
  have An := D_bound (T y) n
  simp [radius, hz] at An
  simp [D, eps3 y h, Int.pow_succ]
  omega

theorem mod4_two_gap (y n : Nat) (h : y % 4 = 2) :
    2 * (3 : Int)^(n+2) < 45 * D y (n+2) ∨
    45 * D y (n+2) < -(2 * (3 : Int)^(n+2)) := by
  have ho : y % 2 = 0 := by omega
  have hz := T2_odd y h
  rcases cases4 (T y) with hc | hc | hc | hc
  · omega
  · have A := (mod4_one_bound (T y) n hc).1
    left
    simp [D, eps0 y ho, Int.pow_succ] at A ⊢
    omega
  · omega
  · have A := (mod4_three_bound (T y) n hc).2
    right
    simp [D, eps0 y ho, Int.pow_succ] at A ⊢
    omega


/-- Undo the wrapped lift at the origin in a scaled period of 4. -/
def phase (y n : Nat) : Int :=
  let q := (3 : Int)^n
  let r := (y % 4 : Nat) * q + D y n
  if r < 0 then r + 4*q else r

/-- All finite (backwards-scaled) shadow approximants avoid three open arcs.
This is a scaled statement over integers, not a limit or a claim about H2. -/
theorem phase_allowed (y n : Nat) :
    let r := phase y (n+2)
    let q := (3 : Int)^(n+2)
    (15*r < 4*q ∨ 56*q < 15*r) ∨
    (16*q < 15*r ∧ 45*r < 88*q) ∨
    (92*q < 45*r ∧ 15*r < 44*q) := by
  dsimp only
  rcases cases4 y with h | h | h | h
  · have B := mod4_zero_bound y (n+1) h
    change -(4 * (3 : Int)^(n+2)) < 15 * D y (n+2) ∧ 15 * D y (n+2) < 4 * (3 : Int)^(n+2) at B
    by_cases hr : D y (n+2) < 0
    · simp [phase, h, hr]
      omega
    · simp [phase, h, hr]
      omega
  · have B := mod4_one_bound y (n+1) h
    change (3 : Int)^(n+2) < 15 * D y (n+2) ∧ 5 * D y (n+2) < 3 * (3 : Int)^(n+2) at B
    have P : 0 < (3 : Int)^(n+2) := Int.pow_pos (by decide)
    have hr : ¬ ((3 : Int)^(n+2) + D y (n+2) < 0) := by omega
    simp [phase, h, hr]
    omega
  · have B := D_bound y (n+2)
    have E : y % 2 = 0 := by omega
    simp [radius, E] at B
    have C := mod4_two_gap y n h
    have hr : ¬ (2 * (3 : Int)^(n+2) + D y (n+2) < 0) := by omega
    simp [phase, h, hr]
    omega
  · have B := mod4_three_bound y (n+1) h
    change -(3 * (3 : Int)^(n+2)) < 5 * D y (n+2) ∧ 15 * D y (n+2) < -(3 : Int)^(n+2) at B
    have P : 0 < (3 : Int)^(n+2) := Int.pow_pos (by decide)
    have hr : ¬ (3 * (3 : Int)^(n+2) + D y (n+2) < 0) := by omega
    simp [phase, h, hr]
    omega


theorem orbit_add (y a b : Nat) :
    orbit y (a+b) = orbit (orbit y a) b := by
  induction a generalizing y with
  | zero => simp [orbit]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (T y)

theorem orbit_ge (y n : Nat) : y ≤ orbit y n := by
  induction n generalizing y with
  | zero => simp [orbit]
  | succ n ih =>
    have ht : y ≤ T y := by
      by_cases hh : y = 0
      · omega
      · exact Nat.le_of_lt (T_grows y (by omega))
    exact Nat.le_trans ht (ih (T y))

theorem orbit_grows (y n : Nat) (hy : 0 < y) (hn : 0 < n) : y < orbit y n := by
  cases n with
  | zero => omega
  | succ n => exact Nat.lt_of_lt_of_le (T_grows y hy) (orbit_ge (T y) n)

theorem D_same_epsilon (y z n : Nat)
    (h : ∀ j : Nat, j < n → eps (orbit y j) = eps (orbit z j)) :
    D y n = D z n := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    have hhead : eps y = eps z := h 0 (by omega)
    have htail : ∀ j : Nat, j < n → eps (orbit (T y) j) = eps (orbit (T z) j) := by
      intro j hj
      exact h (j+1) (by omega)
    rw [D, D, hhead, ih (T y) (T z) htail]

theorem eps_residue (y z : Nat) (heq : y % 4 = z % 4) : eps y = eps z := by
  rcases cases4 y with h | h | h | h
  · rw [eps0 y (by omega), eps0 z (by omega)]
  · rw [eps1 y h, eps1 z (by omega)]
  · rw [eps0 y (by omega), eps0 z (by omega)]
  · rw [eps3 y h, eps3 z (by omega)]

/-- Periodic signed errors are impossible on a positive starting integer. -/
theorem no_eps_period (y p : Nat) (hy : 0 < y) (hp : 0 < p)
    (h : ∀ n : Nat, eps (orbit y (n+p)) = eps (orbit y n)) : False := by
  let A := (2 : Int)^p
  let B := (3 : Int)^p
  let b := D y p
  let x (k : Nat) : Int := (orbit y (k*p) : Int)
  have hshift (k j : Nat) : eps (orbit y (k*p+j)) = eps (orbit y j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have H : (k+1)*p+j = (k*p+j)+p := by
        simp [Nat.add_mul, Nat.add_left_comm, Nat.add_comm]
      rw [H, h, ih]
  have hD (k : Nat) : D (orbit y (k*p)) p = b := by
    change D (orbit y (k*p)) p = D y p
    apply D_same_epsilon
    intro j _
    rw [← orbit_add]
    exact hshift k j
  have hrec (k : Nat) : A*x (k+1) = B*x k+b := by
    have hh := D_identity (orbit y (k*p)) p
    rw [← orbit_add, hD] at hh
    change b = A * (orbit y (k*p+p) : Int) - B * x k at hh
    have hX : (orbit y (k*p+p) : Int) = x (k+1) := by
      simp [x, Nat.add_mul]
    rw [hX] at hh
    omega
  let Z (k : Nat) := (B-A)*x k+b
  have hZ (k : Nat) : A*Z (k+1) = B*Z k := by
    change A*((B-A)*x (k+1)+b) = B*((B-A)*x k+b)
    calc
      A*((B-A)*x (k+1)+b) = (B-A)*(A*x (k+1))+A*b := by
        simp only [Int.mul_add, Int.mul_left_comm, Int.mul_comm]
      _ = B*((B-A)*x k+b) := by
        rw [hrec]
        simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc,
          Int.mul_left_comm, Int.mul_comm]
        omega
  have hprod (k : Nat) : A^k*Z k = B^k*Z 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        A^(k+1)*Z (k+1) = A^k*(A*Z (k+1)) := by rw [Int.pow_succ, Int.mul_assoc]
        _ = B*(A^k*Z k) := by rw [hZ, Int.mul_left_comm]
        _ = B^(k+1)*Z 0 := by rw [ih, Int.pow_succ, Int.mul_comm (B^k) B, Int.mul_assoc]
  have hdiv (k : Nat) : (2 : Nat)^(p*k) ∣ (Z 0).natAbs := by
    have hh := congrArg Int.natAbs (hprod k)
    simp only [A, B, Int.natAbs_mul, Int.natAbs_pow, ← Nat.pow_mul] at hh
    change (2 : Nat)^(p*k)*(Z k).natAbs = (3 : Nat)^(p*k)*(Z 0).natAbs at hh
    have hd : (2 : Nat)^(p*k) ∣ (3 : Nat)^(p*k)*(Z 0).natAbs := ⟨_, hh.symm⟩
    have hc : ((2 : Nat)^(p*k)).Coprime ((3 : Nat)^(p*k)) :=
      ((show Nat.Coprime 2 3 from by decide).pow_left _).pow_right _
    exact hc.dvd_of_dvd_mul_left hd
  have hzero : (Z 0).natAbs = 0 := by
    by_cases hz : (Z 0).natAbs = 0
    · exact hz
    · let k := (Z 0).natAbs
      have hL : 2 ^ (p*k) ≤ k := Nat.le_of_dvd (by omega) (hdiv k)
      have hk : k ≤ p*k := by
        calc
          k = 1*k := (Nat.one_mul k).symm
          _ ≤ p*k := Nat.mul_le_mul_right k (by omega)
      have hLE : 2 ^ k ≤ 2 ^ (p*k) := Nat.pow_le_pow_right (by decide) hk
      have hLT : k < 2 ^ k := Nat.lt_two_pow_self
      omega
  have z0 : Z 0 = 0 := Int.natAbs_eq_zero.mp hzero
  have a0 : A ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have z1 : Z 1 = 0 := by
    apply Int.eq_of_mul_eq_mul_left a0
    simpa [z0] using hZ 0
  have ba : B-A ≠ 0 := by
    have ht : (2 : Nat)^p < (3 : Nat)^p := Nat.pow_lt_pow_left (by decide) (by omega)
    have ht' : ((2^p : Nat) : Int) < ((3^p : Nat) : Int) := by omega
    have c2 : ((2 : Nat) : Int) = (2 : Int) := by decide
    have c3 : ((3 : Nat) : Int) = (3 : Int) := by decide
    have ht'' : (2 : Int)^p < (3 : Int)^p := by simpa only [Int.natCast_pow, c2, c3] using ht'
    change (3 : Int)^p - (2 : Int)^p ≠ 0
    exact Int.ne_of_gt (Int.sub_pos_of_lt ht'')
  have eqx : x 0 = x 1 := by
    apply Int.eq_of_mul_eq_mul_left ba
    change (B-A)*x 0+b=0 at z0
    change (B-A)*x 1+b=0 at z1
    omega
  have ng := orbit_grows y p hy hp
  have eqn : (y : Int) = (orbit y p : Int) := by simpa [x, orbit] using eqx
  omega

/-- In particular the mod-four residue word has no eventual period. -/
theorem no_eventual_mod4_period (y : Nat) (hy : 0 < y) :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ j : Nat,
      (orbit y (N+j+p)) % 4 = (orbit y (N+j)) % 4 := by
  intro H
  obtain ⟨N, p, hp, h⟩ := H
  apply no_eps_period (orbit y N) p (Nat.lt_of_lt_of_le hy (orbit_ge y N)) hp
  intro j
  rw [← orbit_add, ← orbit_add, ← Nat.add_assoc]
  exact eps_residue _ _ (h j)

theorem fixed_seed_mod4_aperiodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ j : Nat,
      (orbit 3 (N+j+p)) % 4 = (orbit 3 (N+j)) % 4 :=
  no_eventual_mod4_period 3 (by decide)


theorem phase_true_mod (y n : Nat) :
    ((2 : Int)^n * (orbit y n : Int)) % (4*(3 : Int)^n) = phase y n := by
  let q := (3 : Int)^n
  let r := ((y % 4 : Nat) : Int)*q+D y n
  have p : 0 < q := Int.pow_pos (by decide)
  have hDecomp : (2 : Int)^n * (orbit y n : Int) = r + (4*q)*(y/4 : Nat) := by
    have Ry : (y : Int) = (y % 4 : Nat) + 4 * (y/4 : Nat) := by omega
    have Rq : q * (y : Int) = ((y % 4 : Nat) : Int)*q + (4*q)*(y/4 : Nat) := by
      calc
        q * (y : Int) = q * ((y % 4 : Nat) + 4 * (y/4 : Nat)) := congrArg (fun z : Int => q*z) Ry
        _ = ((y % 4 : Nat) : Int)*q + (4*q)*(y/4 : Nat) := by
          simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm]
    have R := D_identity y n
    change D y n = (2 : Int)^n * (orbit y n : Int) - q*(y : Int) at R
    rw [Rq] at R
    dsimp only [r]
    omega
  have rangeR : -4*q < r ∧ r < 4*q := by
    have B := D_bound y n
    change -(radius y*q) < 5*D y n ∧ 5*D y n < radius y*q at B
    have C : -(3*q) < 5*D y n ∧ 5*D y n < 3*q := by
      by_cases E : y % 2 = 0 <;> simp [radius,E] at B <;> omega
    rcases cases4 y with h | h | h | h <;> simp [r,h] <;> omega
  change ((2 : Int)^n * (orbit y n : Int)) % (4*q) = (if r < 0 then r+4*q else r)
  rw [hDecomp, Int.add_mul_emod_self_left]
  by_cases h : r < 0
  · rw [if_pos h]
    have w : (r+4*q) % (4*q) = r % (4*q) := by
      exact (by simp : (r+4*q) % (4*q) = r % (4*q))
    rw [← w]
    apply Int.emod_eq_of_lt <;> omega
  · rw [if_neg h]
    apply Int.emod_eq_of_lt <;> omega

def oldOrbit (u : Nat) : Nat → Nat
  | 0 => u
  | n+1 => oldOrbit (orig u) n

theorem orbit_shift (u n : Nat) : orbit (u+1) n = oldOrbit u n+1 := by
  induction n generalizing u with
  | zero => simp [orbit, oldOrbit]
  | succ n ih =>
    rw [orbit, oldOrbit, shift_original, ih]

/-- Aperiodicity for the literal starting value and the original recurrence. -/
theorem original_seed_mod4_aperiodic :
    ¬ ∃ N p : Nat, 0 < p ∧ ∀ j : Nat,
      (oldOrbit 2 (N+j+p)) % 4 = (oldOrbit 2 (N+j)) % 4 := by
  intro H
  obtain ⟨N, p, hp, h⟩ := H
  apply fixed_seed_mod4_aperiodic
  refine ⟨N, p, hp, ?_⟩
  intro j
  have hl : orbit 3 (N+j+p) = oldOrbit 2 (N+j+p)+1 := orbit_shift 2 (N+j+p)
  have hr : orbit 3 (N+j) = oldOrbit 2 (N+j)+1 := orbit_shift 2 (N+j)
  rw [hl, hr]
  have hj := h j
  omega

#print axioms phase_true_mod
#print axioms orbit_shift
#print axioms original_seed_mod4_aperiodic

#print axioms orbit_add
#print axioms orbit_ge
#print axioms orbit_grows
#print axioms D_same_epsilon
#print axioms eps_residue
#print axioms no_eps_period
#print axioms no_eventual_mod4_period
#print axioms fixed_seed_mod4_aperiodic

#print axioms phase_allowed

#print axioms shift_original
#print axioms eps0
#print axioms eps1
#print axioms eps3
#print axioms T_odd_even
#print axioms T_grows
#print axioms D_identity
#print axioms D_bound
#print axioms mod4_zero_bound
#print axioms mod4_one_bound
#print axioms mod4_two_gap
#print axioms mod4_three_bound

end MSE158293
