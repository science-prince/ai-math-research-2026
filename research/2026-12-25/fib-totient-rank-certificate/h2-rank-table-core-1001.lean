import Init.Data.Nat.Lcm
import Init.Data.List.Range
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

namespace WiderRankCore

/-- An index selected by its absence at all proper divisors is a full rank. -/
theorem rank_of_proper_divisors
    (f : Nat → Nat)
    (hfg : ∀ a b, f (Nat.gcd a b) = Nat.gcd (f a) (f b))
    {p r : Nat} (hr : 0 < r)
    (h1 : p ∣ f r)
    (h0 : ∀ d, d ∣ r → d < r → ¬ p ∣ f d)
    (n : Nat) : p ∣ f n ↔ r ∣ n := by
  constructor
  · intro hn
    have hp : p ∣ f (Nat.gcd r n) := by
      rw [hfg]
      exact Nat.dvd_gcd h1 hn
    apply Nat.gcd_eq_left_iff_dvd.mp
    by_cases h : Nat.gcd r n = r
    · exact h
    · have hl : Nat.gcd r n < r := Nat.lt_of_le_of_ne (Nat.gcd_le_left n hr) h
      exact False.elim (h0 _ (Nat.gcd_dvd_left r n) hl hp)
  · intro hn
    have hg : Nat.gcd (f r) (f n) = f r := by
      rw [← hfg, Nat.gcd_eq_left hn]
    exact Nat.dvd_trans h1 (Nat.gcd_eq_left_iff_dvd.mp hg)

/-- A small set of atomic deleted factors controls every proper divisor. -/
theorem rank_of_factor_deletions
    (f : Nat → Nat) (Atom : Nat → Prop)
    (hfg : ∀ a b, f (Nat.gcd a b) = Nat.gcd (f a) (f b))
    (ha : ∀ m, m ≠ 1 → ∃ q, Atom q ∧ q ∣ m)
    {p r : Nat} (hr : 0 < r) (h1 : p ∣ f r)
    (hm : ∀ q, Atom q → q ∣ r → ¬ p ∣ f (r / q))
    (n : Nat) : p ∣ f n ↔ r ∣ n := by
  apply rank_of_proper_divisors f hfg hr h1 _ n
  intro d hd hlt hp
  obtain ⟨a, e⟩ := hd
  have ha1 : a ≠ 1 := by
    intro h
    exact (Nat.ne_of_lt hlt) (by simpa only [h, Nat.mul_one] using e.symm)
  obtain ⟨q, hq, hqa⟩ := ha a ha1
  have hmul : d * q ∣ r := by
    rw [e]
    exact Nat.mul_dvd_mul_left d hqa
  have hqr : q ∣ r := Nat.dvd_trans (Nat.dvd_mul_left q d) hmul
  have hdq : d ∣ r / q :=
    (Nat.dvd_div_iff_mul_dvd hqr).2 (by simpa only [Nat.mul_comm] using hmul)
  have hfd : f d ∣ f (r / q) := by
    apply Nat.gcd_eq_left_iff_dvd.mp
    rw [← hfg, Nat.gcd_eq_left hdq]
  exact hm q hq hqr (Nat.dvd_trans hp hfd)

#print axioms rank_of_proper_divisors
#print axioms rank_of_factor_deletions

end WiderRankCore

namespace WiderFibCore

def skipUnlessProper (p w r d : Nat) : Bool :=
  (d == r) || (fastResidue p w d != 0)

/-- For each small trial divisor we check both it and its complementary divisor. -/
def checkRanks (p w r bound : Nat) : Bool :=
  decide (0 < r) && decide (r < 2 ^ w) && decide (r < (bound + 1) * (bound + 1)) &&
  (fastResidue p w r == 0) &&
  (List.range (bound + 1)).all (fun d =>
    if r % d == 0 then skipUnlessProper p w r d && skipUnlessProper p w r (r / d) else true)

private theorem skipUnlessProper_sound {p w r d : Nat}
    (hw : r < 2 ^ w) (hproper : d < r)
    (hh : skipUnlessProper p w r d = true) : ¬ p ∣ fibN d := by
  intro hd
  have hm : fastResidue p w d = 0 := by
    rw [fastResidue_eq _ _ _ (Nat.lt_trans hproper hw)]
    exact Nat.mod_eq_zero_of_dvd hd
  simp [skipUnlessProper, hm, Nat.ne_of_lt hproper] at hh

theorem checkRanks_sound {p w r bound : Nat} (h : checkRanks p w r bound = true) (n : Nat) :
    p ∣ fibN n ↔ r ∣ n := by
  simp only [checkRanks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hr,hw⟩,hB⟩,hHit⟩,hMiss⟩ := h
  apply WiderRankCore.rank_of_proper_divisors fibN fib_gcd hr
  · apply Nat.dvd_of_mod_eq_zero
    rw [← fastResidue_eq p w r hw]
    exact hHit
  · intro d hd hproper
    have hdpos := Nat.pos_of_dvd_of_pos hd hr
    let e : Nat := r / d
    have hdE : d * e = r := Nat.mul_div_cancel' hd
    have he : e ∣ r := ⟨d, by rw [Nat.mul_comm, hdE]⟩
    have hepos := Nat.pos_of_dvd_of_pos he hr
    have heDiv : r / e = d := by rw [← hdE, Nat.mul_div_cancel _ hepos]
    have hchoice : d < bound + 1 ∨ e < bound + 1 := by
      by_cases hx : d < bound + 1
      · exact Or.inl hx
      · right
        apply Nat.lt_of_not_ge
        intro hxe
        have z := Nat.mul_le_mul (Nat.le_of_not_gt hx) hxe
        rw [hdE] at z
        exact (Nat.not_le_of_gt hB) z
    rcases hchoice with hdB | heB
    · have hh := hMiss d hdB
      rw [Nat.mod_eq_zero_of_dvd hd] at hh
      have hh' : (skipUnlessProper p w r d && skipUnlessProper p w r e) = true := hh
      exact skipUnlessProper_sound hw hproper ((Bool.and_eq_true _ _).mp hh').1
    · have hh := hMiss e heB
      rw [Nat.mod_eq_zero_of_dvd he, heDiv] at hh
      have hh' : (skipUnlessProper p w r e && skipUnlessProper p w r d) = true := hh
      exact skipUnlessProper_sound hw hproper ((Bool.and_eq_true _ _).mp hh').2

theorem sample_rank_99989 : ∀ n, 99989 ∣ fibN n ↔ 24997 ∣ n :=
  checkRanks_sound (p := 99989) (w := 16) (r := 24997) (bound := 158) (by decide +kernel)

theorem sample_rank_327529 : ∀ n, 327529 ∣ fibN n ↔ 4549 ∣ n :=
  checkRanks_sound (p := 327529) (w := 16) (r := 4549) (bound := 67) (by decide +kernel)

#print axioms checkRanks_sound
#print axioms sample_rank_99989
#print axioms sample_rank_327529
end WiderFibCore


namespace WiderFibCore

def modIter (p : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => modPair p (0, 1)
  | k + 1, n =>
    if n == 0 then modPair p (0, 1)
    else modPair p (step (modIter p k (n / 2)) (n % 2 == 1))

theorem modIter_eq (p w n : Nat) (h : n < 2 ^ w) :
    modIter p w n = modPair p (pair n) := by
  induction w generalizing n with
  | zero =>
    have hn : n < 1 := by simpa only [Nat.pow_zero] using h
    have e : n = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    subst n
    rfl
  | succ k ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · have hd : n / 2 < 2 ^ k := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        simpa only [Nat.pow_succ] using h
      simp only [modIter, beq_iff_eq, if_neg hn]
      rw [ih _ hd, step_mod_reduce, step_pair, mod2_as_bit, Nat.div_add_mod]

def resIter (p w n : Nat) : Nat := (modIter p w n).1

theorem resIter_eq (p w n : Nat) (h : n < 2^w) :
    resIter p w n = fibN n % p := by
  rw [resIter,modIter_eq p w n h]
  rfl

#print axioms modIter_eq
#print axioms resIter_eq

end WiderFibCore

namespace WiderFibCore

def Atom (q : Nat) : Prop := 1 < q ∧ ∀ d, 1 < d → d < q → ¬ d ∣ q

theorem two_atom : Atom 2 := by
  refine ⟨by decide, ?_⟩
  intro d h1 h2
  exact False.elim ((Nat.not_le_of_gt h2) (Nat.succ_le_of_lt h1))

theorem exists_atom_dvd (m : Nat) (hm : m ≠ 1) : ∃ q, Atom q ∧ q ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst m
      exact ⟨2,two_atom,Nat.dvd_zero _⟩
    have h1 : 1 < m := by
      apply Nat.lt_of_le_of_ne (Nat.one_le_of_lt (Nat.zero_lt_of_ne_zero h0))
      exact Ne.symm hm
    by_cases hA : Atom m
    · exact ⟨m,hA,Nat.dvd_refl _⟩
    have hd : ∃ d, 1 < d ∧ d < m ∧ d ∣ m := by
      apply Classical.byContradiction
      intro hn
      exact hA ⟨h1, fun d hd hd' hdv => hn ⟨d,hd,hd',hdv⟩⟩
    obtain ⟨d,hd,hd',hdv⟩ := hd
    obtain ⟨q,hq,hqd⟩ := ih d hd' (Nat.ne_of_gt hd)
    exact ⟨q,hq,Nat.dvd_trans hqd hdv⟩

theorem Atom.eq_of_dvd {p a : Nat} (hp : Atom p) (ha : Atom a) (h : p ∣ a) : p = a :=
  match Nat.eq_or_lt_of_le (Nat.le_of_dvd (Nat.zero_lt_of_lt ha.1) h) with
  | .inl he => he
  | .inr hl => False.elim (ha.2 p hp.1 hl h)

theorem Atom.dvd_mul {p a b : Nat} (hp : Atom p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  have hc : Nat.Coprime p a := by
    change Nat.gcd p a = 1
    let g := Nat.gcd p a
    have hgp : g ∣ p := Nat.gcd_dvd_left _ _
    have hgl := Nat.le_of_dvd (Nat.zero_lt_of_lt hp.1) hgp
    have hgne : g ≠ p := fun e => hpa (Nat.gcd_eq_left_iff_dvd.mp e)
    have hlt := Nat.lt_of_le_of_ne hgl hgne
    have hl : ¬ 1 < g := fun hh => hp.2 g hh hlt hgp
    have hg0 := Nat.pos_of_dvd_of_pos hgp (Nat.zero_lt_of_lt hp.1)
    exact Nat.le_antisymm (Nat.le_of_not_gt hl) (Nat.one_le_of_lt hg0)
  exact Or.inr (hc.dvd_of_dvd_mul_left h)

theorem Atom.dvd_list {p : Nat} (hp : Atom p) (L : List Nat) (h : p ∣ L.prod) :
    ∃ a ∈ L, p ∣ a := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    exact False.elim ((Nat.ne_of_gt hp.1) (Nat.eq_one_of_dvd_one h))
  | cons a L ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul h with ha | ht
    · exact ⟨a,List.mem_cons_self,ha⟩
    · obtain ⟨q,hq,hqd⟩ := ih ht
      exact ⟨q,List.mem_cons_of_mem _ hq,hqd⟩

def checkAtom (q b : Nat) : Bool :=
  decide (1 < q) && decide (q < (b + 1) * (b + 1)) &&
  (List.range (b+1)).all (fun d => decide (d ≤ 1) || (q % d != 0))

theorem checkAtom_sound {q b : Nat} (h : checkAtom q b = true) : Atom q := by
  simp only [checkAtom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hq,hb⟩,hh⟩ := h
  refine ⟨hq, ?_⟩
  intro d hd hlt hdv
  let e := q / d
  have hde : d * e = q := Nat.mul_div_cancel' hdv
  have hed : e ∣ q := ⟨d, by rw [Nat.mul_comm, hde]⟩
  have he0 := Nat.pos_of_dvd_of_pos hed (Nat.zero_lt_of_lt hq)
  have he1 : 1 < e := by
    apply Nat.lt_of_le_of_ne (Nat.one_le_of_lt he0)
    intro h0
    rw [← h0, Nat.mul_one] at hde
    exact (Nat.ne_of_lt hlt) hde
  by_cases hdb : d < b+1
  · exact (hh d hdb).elim (Nat.not_le_of_gt hd) (fun hn => hn (Nat.mod_eq_zero_of_dvd hdv))
  · have heb : e < b+1 := by
      apply Nat.lt_of_not_ge
      intro hbad
      have hprod := Nat.mul_le_mul (Nat.le_of_not_gt hdb) hbad
      rw [hde] at hprod
      exact (Nat.not_le_of_gt hb) hprod
    exact (hh e heb).elim (Nat.not_le_of_gt he1) (fun hn => hn (Nat.mod_eq_zero_of_dvd hed))

def checkRankFD (p w r : Nat) (slots : List (Nat × Nat)) : Bool :=
  decide (0 < r) && decide (r < 2 ^ w) &&
  (resIter p w r == 0) &&
  ((slots.map Prod.fst).prod == r) &&
  slots.all (fun (q,b) => checkAtom q b && (resIter p w (r / q) != 0))

/-- The factored-rank certificate checks only one modular Fibonacci value per atomic index divisor (and the hit at the rank). -/
theorem checkRankFD_sound {p w r : Nat} {slots : List (Nat × Nat)}
    (h : checkRankFD p w r slots = true) (n : Nat) : p ∣ fibN n ↔ r ∣ n := by
  simp only [checkRankFD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr,hw⟩,hH⟩,hp⟩,hAll⟩ := h
  apply WiderRankCore.rank_of_factor_deletions fibN Atom fib_gcd exists_atom_dvd hr
  · exact Nat.dvd_of_mod_eq_zero ((resIter_eq _ _ _ hw).symm.trans hH)
  · intro q hq hqr hbad
    have hn : q ∣ (slots.map Prod.fst).prod := hp.symm ▸ hqr
    obtain ⟨a,ha,haD⟩ := hq.dvd_list _ hn
    obtain ⟨slot,hs,haeq⟩ := List.mem_map.mp ha
    have hh := hAll slot hs
    have he : q = slot.1 := hq.eq_of_dvd (checkAtom_sound hh.1) (haeq.symm ▸ haD)
    have hR : resIter p w (r / q) = 0 := by
      rw [resIter_eq _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw)]
      exact Nat.mod_eq_zero_of_dvd hbad
    exact (bne_iff_ne.mp hh.2) (he ▸ hR)

theorem example_rankfact_99989 : ∀ n, 99989 ∣ fibN n ↔ 24997 ∣ n :=
  checkRankFD_sound (p:=99989) (r:=24997) (w:=17) (slots:=[(7,2),(3571,59)]) (by decide +kernel)

#print axioms exists_atom_dvd
#print axioms Atom.dvd_mul
#print axioms checkAtom_sound
#print axioms checkRankFD_sound
#print axioms example_rankfact_99989
end WiderFibCore

namespace WiderFibCore
abbrev FDRankRow := Nat × Nat × List (Nat × Nat)
def verifyRankFDBlock (w : Nat) (rows : List FDRankRow) : Bool :=
  rows.all (fun (p,r,L) => checkRankFD p w r L)
theorem verifyRankFDBlock_sound {w : Nat} {rows : List FDRankRow}
    (h : verifyRankFDBlock w rows = true)
    (row : FDRankRow) (hrow : row ∈ rows) (n : Nat) : (row.1 ∣ fibN n ↔ row.2.1 ∣ n) :=
  checkRankFD_sound ((List.all_eq_true.mp h) row hrow) n
#print axioms verifyRankFDBlock_sound
end WiderFibCore

namespace WiderFibCore

def ratio24 (n : Nat) : Prop :=
  1618033 * fibN n ≤ 1000000 * fibN (n + 1) ∧
  1000000 * fibN (n + 1) ≤ 1618034 * fibN n

theorem two_step_ratio (x y : Nat)
    (hlo : 1618033 * x ≤ 1000000 * y)
    (hhi : 1000000 * y ≤ 1618034 * x) :
    1618033 * (x + y) ≤ 1000000 * (x + y + y) ∧
      1000000 * (x + y + y) ≤ 1618034 * (x + y) := by
  have hl : 618033 * x ≤ 381967 * y := by
    apply Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 1000000)
    calc
      1000000 * (618033 * x) = (1000000 * 618033) * x := by rw [Nat.mul_assoc]
      _ ≤ (381967 * 1618033) * x := Nat.mul_le_mul_right x (by decide)
      _ = 381967 * (1618033 * x) := by rw [Nat.mul_assoc]
      _ ≤ 381967 * (1000000 * y) := Nat.mul_le_mul_left _ hlo
      _ = 1000000 * (381967 * y) := Nat.mul_left_comm _ _ _
  have hh : 381966 * y ≤ 618034 * x := by
    apply Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 1000000)
    calc
      1000000 * (381966 * y) = 381966 * (1000000 * y) := Nat.mul_left_comm _ _ _
      _ ≤ 381966 * (1618034 * x) := Nat.mul_le_mul_left _ hhi
      _ = (381966 * 1618034) * x := by rw [Nat.mul_assoc]
      _ ≤ (1000000 * 618034) * x := Nat.mul_le_mul_right x (by decide)
      _ = 1000000 * (618034 * x) := by rw [Nat.mul_assoc]

  have leftForm (a m δ : Nat) (e : a = m + δ) :
      a * (x + y) = m * x + a * y + δ * x := by
    calc
      _ = a * x + a * y := Nat.mul_add _ _ _
      _ = (m + δ) * x + a * y := congrArg (fun t => t * x + a * y) e
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  have centerForm (a δ : Nat) (e : 1000000 + 1000000 = a + δ) :
      1000000 * (x + y + y) = 1000000 * x + a * y + δ * y := by
    calc
      _ = 1000000 * x + (1000000 + 1000000) * y := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      _ = 1000000 * x + (a + δ) * y := congrArg (fun t => 1000000 * x + t * y) e
      _ = _ := by rw [Nat.add_mul, Nat.add_assoc]
  constructor
  · rw [leftForm 1618033 1000000 618033 (by decide), centerForm 1618033 381967 (by decide)]
    exact Nat.add_le_add_left hl _
  · rw [leftForm 1618034 1000000 618034 (by decide), centerForm 1618034 381966 (by decide)]
    exact Nat.add_le_add_left hh _

theorem ratio24_advance (n : Nat) (h : ratio24 n) : ratio24 (n + 2) := by
  change 1618033 * fibN (n + 2) ≤ 1000000 * fibN (n + 2 + 1) ∧
    1000000 * fibN (n + 2 + 1) ≤ 1618034 * fibN (n + 2)
  rw [show n + 2 + 1 = (n + 1) + 2 by rfl, fib_add_two (n + 1), fib_add_two n]
  simpa only [Nat.add_comm (fibN (n+1)) (fibN n + fibN (n+1))] using two_step_ratio _ _ h.1 h.2

def fibBit13 (n : Nat) : Nat := resIter 0 13 n
theorem fibBit13_eq (n : Nat) (h : n < 8192) : fibBit13 n = fibN n := by
  rw [fibBit13, resIter_eq _ _ _ h, Nat.mod_zero]

theorem ratio24_init : ratio24 24 := by
  change 1618033 * fibN 24 ≤ 1000000 * fibN 25 ∧ 1000000 * fibN 25 ≤ 1618034 * fibN 24
  rw [← fibBit13_eq 24 (by decide), ← fibBit13_eq 25 (by decide)]
  decide +kernel
theorem ratio25_init : ratio24 25 := by
  change 1618033 * fibN 25 ≤ 1000000 * fibN 26 ∧ 1000000 * fibN 26 ≤ 1618034 * fibN 25
  rw [← fibBit13_eq 25 (by decide), ← fibBit13_eq 26 (by decide)]
  decide +kernel

theorem ratio24_all (n : Nat) (h : 24 ≤ n) : ratio24 n := by
  have all (k : Nat) : ratio24 (24 + k) ∧ ratio24 (25 + k) := by
    induction k with
    | zero => exact ⟨ratio24_init,ratio25_init⟩
    | succ k ih =>
      have e₁ : 24 + (k+1) = 25 + k := by
        change 24 + k + 1 = 24 + 1 + k
        exact Nat.add_right_comm _ _ _
      have e₂ : 25 + (k+1) = 24 + k + 2 := by
        calc
          25 + (k+1) = (24 + 1) + (k+1) := rfl
          _ = 24 + (1 + (k+1)) := Nat.add_assoc _ _ _
          _ = 24 + (k + (1+1)) := congrArg (fun a => 24 + a) (Nat.add_left_comm _ _ _)
          _ = 24 + k + 2 := (Nat.add_assoc _ _ _).symm
      rw [e₁,e₂]
      exact ⟨ih.2,ratio24_advance _ ih.1⟩
  have e : 24 + (n - 24) = n := Nat.add_sub_of_le h
  exact e ▸ (all (n - 24)).1

#print axioms two_step_ratio
#print axioms ratio24_advance
#print axioms ratio24_init
#print axioms ratio25_init
#print axioms ratio24_all

end WiderFibCore

namespace WiderFibCore

theorem Atom.dvd_pow {p a : Nat} (hp : Atom p) (k : Nat) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at h
    exact False.elim ((Nat.ne_of_gt hp.1) (Nat.eq_one_of_dvd_one h))
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (hp.dvd_mul h).elim ih id

structure PrimeRankEntry where
  p : Nat
  bound : Nat
  r : Nat
  slots : List (Nat × Nat)

def tableCheckRow (B w : Nat) (R : PrimeRankEntry) : Bool :=
  decide (R.p ≤ B) && checkAtom R.p R.bound && checkRankFD R.p w R.r R.slots

theorem tableCheckRow_sound {B w : Nat} {R : PrimeRankEntry}
    (h : tableCheckRow B w R = true) :
    R.p ≤ B ∧ Atom R.p ∧ (∀ n, R.p ∣ fibN n ↔ R.r ∣ n) := by
  simp only [tableCheckRow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,checkAtom_sound h.1.2,checkRankFD_sound h.2⟩

def tableCheck (B w : Nat) (rs : List PrimeRankEntry) : Bool :=
  rs.all (tableCheckRow B w)

def tableProduct (rs : List PrimeRankEntry) : Nat := (rs.map PrimeRankEntry.p).prod

/-- A complete prime-rank table gives an exact divisibility query via index membership. -/
theorem rankTable_support {B w Q K : Nat} {rs : List PrimeRankEntry}
    (hQ : ∀ d, 1 ≤ d → d ≤ B → d ∣ Q)
    (cover : Q ∣ tableProduct rs ^ K)
    (hT : tableCheck B w rs = true) (p n : Nat) :
    Atom p ∧ p ≤ B ∧ p ∣ fibN n ↔
      ∃ s ∈ rs, s.p = p ∧ s.r ∣ n := by
  constructor
  · rintro ⟨hA,hB,hF⟩
    have hPQ : p ∣ Q := hQ p (Nat.le_of_lt hA.1) hB
    have hpProd : p ∣ tableProduct rs := hA.dvd_pow K (Nat.dvd_trans hPQ cover)
    obtain ⟨a,ha,had⟩ := hA.dvd_list _ hpProd
    obtain ⟨st,hst,he⟩ := List.mem_map.mp ha
    have hrow := tableCheckRow_sound ((List.all_eq_true.mp hT) st hst)
    have e : p = st.p := hA.eq_of_dvd hrow.2.1 (he.symm ▸ had)
    have hh : st.p ∣ fibN n := e ▸ hF
    exact ⟨st,hst,e.symm,(hrow.2.2 n).mp hh⟩
  · rintro ⟨st,hst,rfl,hr⟩
    have hrow := tableCheckRow_sound ((List.all_eq_true.mp hT) st hst)
    exact ⟨hrow.2.1,hrow.1,(hrow.2.2 n).mpr hr⟩

theorem rankTable_support_rows {B w Q K : Nat} {rs : List PrimeRankEntry}
    (hQ : ∀ d, 1 ≤ d → d ≤ B → d ∣ Q)
    (cover : Q ∣ tableProduct rs ^ K)
    (hT : ∀ row ∈ rs, tableCheckRow B w row = true) (p n : Nat) :
    Atom p ∧ p ≤ B ∧ p ∣ fibN n ↔
      ∃ s ∈ rs, s.p = p ∧ s.r ∣ n := by
  constructor
  · rintro ⟨hA,hB,hF⟩
    have hPQ : p ∣ Q := hQ p (Nat.le_of_lt hA.1) hB
    have hpProd : p ∣ tableProduct rs := hA.dvd_pow K (Nat.dvd_trans hPQ cover)
    obtain ⟨a,ha,had⟩ := hA.dvd_list _ hpProd
    obtain ⟨st,hst,he⟩ := List.mem_map.mp ha
    have hrow := tableCheckRow_sound (hT st hst)
    have e : p = st.p := hA.eq_of_dvd hrow.2.1 (he.symm ▸ had)
    have hh : st.p ∣ fibN n := e ▸ hF
    exact ⟨st,hst,e.symm,(hrow.2.2 n).mp hh⟩
  · rintro ⟨st,hst,rfl,hr⟩
    have hrow := tableCheckRow_sound (hT st hst)
    exact ⟨hrow.2.1,hrow.1,(hrow.2.2 n).mpr hr⟩

def cutoffLCM (B : Nat) : Nat → Nat → Nat
  | 0, a => if a ≤ B then a else 1
  | k + 1, a => Nat.lcm (cutoffLCM B k a) (cutoffLCM B k (a + 2 ^ k))

theorem dvd_cutoffLCM (B k : Nat) : ∀ a d, a ≤ d → d < a + 2 ^ k → d ≤ B → d ∣ cutoffLCM B k a := by
  induction k with
  | zero =>
    intro a d h1 h2 h3
    have e : d = a := by
      have h := Nat.le_of_lt_succ h2
      exact Nat.le_antisymm h h1
    subst d
    simp [cutoffLCM,h3]
  | succ k ih =>
    intro a d h1 h2 hb
    rw [cutoffLCM]
    by_cases hc : d < a + 2 ^ k
    · exact Nat.dvd_trans (ih a d h1 hc hb) (Nat.dvd_lcm_left _ _)
    · have h2' : d < (a + 2 ^ k) + 2 ^ k := by
        have e : a + 2^(k+1) = (a + 2^k) + 2^k := by
          rw [Nat.pow_succ,Nat.mul_two,Nat.add_assoc]
        simpa only [e] using h2
      exact Nat.dvd_trans (ih (a+2^k) d (Nat.le_of_not_gt hc) h2' hb) (Nat.dvd_lcm_right _ _)

#print axioms Atom.dvd_pow
#print axioms tableCheckRow_sound
#print axioms rankTable_support
#print axioms dvd_cutoffLCM
end WiderFibCore

namespace WiderFibCore
private theorem combineRows {B w : Nat} {l r : List PrimeRankEntry}
    (hL : ∀ z ∈ l, tableCheckRow B w z = true) (hR : ∀ z ∈ r, tableCheckRow B w z = true) :
    ∀ z ∈ l ++ r, tableCheckRow B w z = true := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hL z h
  · exact hR z h

private def rankPart0 : List PrimeRankEntry := [
⟨2,1,3,[(3,1)]⟩,
⟨3,1,4,[(2,1),(2,1)]⟩,
⟨5,2,5,[(5,2)]⟩,
⟨7,2,8,[(2,1),(2,1),(2,1)]⟩,
⟨11,3,10,[(2,1),(5,2)]⟩,
⟨13,3,7,[(7,2)]⟩,
⟨17,4,9,[(3,1),(3,1)]⟩,
⟨19,4,18,[(2,1),(3,1),(3,1)]⟩,
⟨23,4,24,[(2,1),(2,1),(2,1),(3,1)]⟩,
⟨29,5,14,[(2,1),(7,2)]⟩,
⟨31,5,30,[(2,1),(3,1),(5,2)]⟩,
⟨37,6,19,[(19,4)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart0_ok : tableCheck 1001 11 rankPart0 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart0_rows : ∀ z ∈ rankPart0, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart0_ok
private def rankPart1 : List PrimeRankEntry := [
⟨41,6,20,[(2,1),(2,1),(5,2)]⟩,
⟨43,6,44,[(2,1),(2,1),(11,3)]⟩,
⟨47,6,16,[(2,1),(2,1),(2,1),(2,1)]⟩,
⟨53,7,27,[(3,1),(3,1),(3,1)]⟩,
⟨59,7,58,[(2,1),(29,5)]⟩,
⟨61,7,15,[(3,1),(5,2)]⟩,
⟨67,8,68,[(2,1),(2,1),(17,4)]⟩,
⟨71,8,70,[(2,1),(5,2),(7,2)]⟩,
⟨73,8,37,[(37,6)]⟩,
⟨79,8,78,[(2,1),(3,1),(13,3)]⟩,
⟨83,9,84,[(2,1),(2,1),(3,1),(7,2)]⟩,
⟨89,9,11,[(11,3)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart1_ok : tableCheck 1001 11 rankPart1 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart1_rows : ∀ z ∈ rankPart1, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart1_ok
private def rankPart2 : List PrimeRankEntry := [
⟨97,9,49,[(7,2),(7,2)]⟩,
⟨101,10,50,[(2,1),(5,2),(5,2)]⟩,
⟨103,10,104,[(2,1),(2,1),(2,1),(13,3)]⟩,
⟨107,10,36,[(2,1),(2,1),(3,1),(3,1)]⟩,
⟨109,10,27,[(3,1),(3,1),(3,1)]⟩,
⟨113,10,19,[(19,4)]⟩,
⟨127,11,128,[(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1)]⟩,
⟨131,11,130,[(2,1),(5,2),(13,3)]⟩,
⟨137,11,69,[(3,1),(23,4)]⟩,
⟨139,11,46,[(2,1),(23,4)]⟩,
⟨149,12,37,[(37,6)]⟩,
⟨151,12,50,[(2,1),(5,2),(5,2)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart2_ok : tableCheck 1001 11 rankPart2 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart2_rows : ∀ z ∈ rankPart2, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart2_ok
private def rankPart3 : List PrimeRankEntry := [
⟨157,12,79,[(79,8)]⟩,
⟨163,12,164,[(2,1),(2,1),(41,6)]⟩,
⟨167,12,168,[(2,1),(2,1),(2,1),(3,1),(7,2)]⟩,
⟨173,13,87,[(3,1),(29,5)]⟩,
⟨179,13,178,[(2,1),(89,9)]⟩,
⟨181,13,90,[(2,1),(3,1),(3,1),(5,2)]⟩,
⟨191,13,190,[(2,1),(5,2),(19,4)]⟩,
⟨193,13,97,[(97,9)]⟩,
⟨197,14,99,[(3,1),(3,1),(11,3)]⟩,
⟨199,14,22,[(2,1),(11,3)]⟩,
⟨211,14,42,[(2,1),(3,1),(7,2)]⟩,
⟨223,14,224,[(2,1),(2,1),(2,1),(2,1),(2,1),(7,2)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart3_ok : tableCheck 1001 11 rankPart3 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart3_rows : ∀ z ∈ rankPart3, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart3_ok
private def rankPart4 : List PrimeRankEntry := [
⟨227,15,228,[(2,1),(2,1),(3,1),(19,4)]⟩,
⟨229,15,114,[(2,1),(3,1),(19,4)]⟩,
⟨233,15,13,[(13,3)]⟩,
⟨239,15,238,[(2,1),(7,2),(17,4)]⟩,
⟨241,15,120,[(2,1),(2,1),(2,1),(3,1),(5,2)]⟩,
⟨251,15,250,[(2,1),(5,2),(5,2),(5,2)]⟩,
⟨257,16,129,[(3,1),(43,6)]⟩,
⟨263,16,88,[(2,1),(2,1),(2,1),(11,3)]⟩,
⟨269,16,67,[(67,8)]⟩,
⟨271,16,270,[(2,1),(3,1),(3,1),(3,1),(5,2)]⟩,
⟨277,16,139,[(139,11)]⟩,
⟨281,16,28,[(2,1),(2,1),(7,2)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart4_ok : tableCheck 1001 11 rankPart4 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart4_rows : ∀ z ∈ rankPart4, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart4_ok
private def rankPart5 : List PrimeRankEntry := [
⟨283,16,284,[(2,1),(2,1),(71,8)]⟩,
⟨293,17,147,[(3,1),(7,2),(7,2)]⟩,
⟨307,17,44,[(2,1),(2,1),(11,3)]⟩,
⟨311,17,310,[(2,1),(5,2),(31,5)]⟩,
⟨313,17,157,[(157,12)]⟩,
⟨317,17,159,[(3,1),(53,7)]⟩,
⟨331,18,110,[(2,1),(5,2),(11,3)]⟩,
⟨337,18,169,[(13,3),(13,3)]⟩,
⟨347,18,116,[(2,1),(2,1),(29,5)]⟩,
⟨349,18,174,[(2,1),(3,1),(29,5)]⟩,
⟨353,18,59,[(59,7)]⟩,
⟨359,18,358,[(2,1),(179,13)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart5_ok : tableCheck 1001 11 rankPart5 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart5_rows : ∀ z ∈ rankPart5, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart5_ok
private def rankPart6 : List PrimeRankEntry := [
⟨367,19,368,[(2,1),(2,1),(2,1),(2,1),(23,4)]⟩,
⟨373,19,187,[(11,3),(17,4)]⟩,
⟨379,19,378,[(2,1),(3,1),(3,1),(3,1),(7,2)]⟩,
⟨383,19,384,[(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(3,1)]⟩,
⟨389,19,97,[(97,9)]⟩,
⟨397,19,199,[(199,14)]⟩,
⟨401,20,100,[(2,1),(2,1),(5,2),(5,2)]⟩,
⟨409,20,204,[(2,1),(2,1),(3,1),(17,4)]⟩,
⟨419,20,418,[(2,1),(11,3),(19,4)]⟩,
⟨421,20,21,[(3,1),(7,2)]⟩,
⟨431,20,430,[(2,1),(5,2),(43,6)]⟩,
⟨433,20,217,[(7,2),(31,5)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart6_ok : tableCheck 1001 11 rankPart6 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart6_rows : ∀ z ∈ rankPart6, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart6_ok
private def rankPart7 : List PrimeRankEntry := [
⟨439,20,438,[(2,1),(3,1),(73,8)]⟩,
⟨443,21,444,[(2,1),(2,1),(3,1),(37,6)]⟩,
⟨449,21,224,[(2,1),(2,1),(2,1),(2,1),(2,1),(7,2)]⟩,
⟨457,21,229,[(229,15)]⟩,
⟨461,21,46,[(2,1),(23,4)]⟩,
⟨463,21,464,[(2,1),(2,1),(2,1),(2,1),(29,5)]⟩,
⟨467,21,468,[(2,1),(2,1),(3,1),(3,1),(13,3)]⟩,
⟨479,21,478,[(2,1),(239,15)]⟩,
⟨487,22,488,[(2,1),(2,1),(2,1),(61,7)]⟩,
⟨491,22,490,[(2,1),(5,2),(7,2),(7,2)]⟩,
⟨499,22,498,[(2,1),(3,1),(83,9)]⟩,
⟨503,22,504,[(2,1),(2,1),(2,1),(3,1),(3,1),(7,2)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart7_ok : tableCheck 1001 11 rankPart7 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart7_rows : ∀ z ∈ rankPart7, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart7_ok
private def rankPart8 : List PrimeRankEntry := [
⟨509,22,254,[(2,1),(127,11)]⟩,
⟨521,22,26,[(2,1),(13,3)]⟩,
⟨523,22,524,[(2,1),(2,1),(131,11)]⟩,
⟨541,23,90,[(2,1),(3,1),(3,1),(5,2)]⟩,
⟨547,23,548,[(2,1),(2,1),(137,11)]⟩,
⟨557,23,31,[(31,5)]⟩,
⟨563,23,188,[(2,1),(2,1),(47,6)]⟩,
⟨569,23,284,[(2,1),(2,1),(71,8)]⟩,
⟨571,23,570,[(2,1),(3,1),(5,2),(19,4)]⟩,
⟨577,24,289,[(17,4),(17,4)]⟩,
⟨587,24,588,[(2,1),(2,1),(3,1),(7,2),(7,2)]⟩,
⟨593,24,297,[(3,1),(3,1),(3,1),(11,3)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart8_ok : tableCheck 1001 11 rankPart8 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart8_rows : ∀ z ∈ rankPart8, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart8_ok
private def rankPart9 : List PrimeRankEntry := [
⟨599,24,598,[(2,1),(13,3),(23,4)]⟩,
⟨601,24,300,[(2,1),(2,1),(3,1),(5,2),(5,2)]⟩,
⟨607,24,608,[(2,1),(2,1),(2,1),(2,1),(2,1),(19,4)]⟩,
⟨613,24,307,[(307,17)]⟩,
⟨617,24,309,[(3,1),(103,10)]⟩,
⟨619,24,206,[(2,1),(103,10)]⟩,
⟨631,25,630,[(2,1),(3,1),(3,1),(5,2),(7,2)]⟩,
⟨641,25,320,[(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(5,2)]⟩,
⟨643,25,644,[(2,1),(2,1),(7,2),(23,4)]⟩,
⟨647,25,648,[(2,1),(2,1),(2,1),(3,1),(3,1),(3,1),(3,1)]⟩,
⟨653,25,327,[(3,1),(109,10)]⟩,
⟨659,25,658,[(2,1),(7,2),(47,6)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart9_ok : tableCheck 1001 11 rankPart9 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart9_rows : ∀ z ∈ rankPart9, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart9_ok
private def rankPart10 : List PrimeRankEntry := [
⟨661,25,55,[(5,2),(11,3)]⟩,
⟨673,25,337,[(337,18)]⟩,
⟨677,26,113,[(113,10)]⟩,
⟨683,26,684,[(2,1),(2,1),(3,1),(3,1),(19,4)]⟩,
⟨691,26,138,[(2,1),(3,1),(23,4)]⟩,
⟨701,26,175,[(5,2),(5,2),(7,2)]⟩,
⟨709,26,118,[(2,1),(59,7)]⟩,
⟨719,26,718,[(2,1),(359,18)]⟩,
⟨727,26,728,[(2,1),(2,1),(2,1),(7,2),(13,3)]⟩,
⟨733,27,367,[(367,19)]⟩,
⟨739,27,738,[(2,1),(3,1),(3,1),(41,6)]⟩,
⟨743,27,248,[(2,1),(2,1),(2,1),(31,5)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart10_ok : tableCheck 1001 11 rankPart10 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart10_rows : ∀ z ∈ rankPart10, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart10_ok
private def rankPart11 : List PrimeRankEntry := [
⟨751,27,750,[(2,1),(3,1),(5,2),(5,2),(5,2)]⟩,
⟨757,27,379,[(379,19)]⟩,
⟨761,27,95,[(5,2),(19,4)]⟩,
⟨769,27,96,[(2,1),(2,1),(2,1),(2,1),(2,1),(3,1)]⟩,
⟨773,27,387,[(3,1),(3,1),(43,6)]⟩,
⟨787,28,788,[(2,1),(2,1),(197,14)]⟩,
⟨797,28,57,[(3,1),(19,4)]⟩,
⟨809,28,202,[(2,1),(101,10)]⟩,
⟨811,28,270,[(2,1),(3,1),(3,1),(3,1),(5,2)]⟩,
⟨821,28,205,[(5,2),(41,6)]⟩,
⟨823,28,824,[(2,1),(2,1),(2,1),(103,10)]⟩,
⟨827,28,828,[(2,1),(2,1),(3,1),(3,1),(23,4)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart11_ok : tableCheck 1001 11 rankPart11 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart11_rows : ∀ z ∈ rankPart11, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart11_ok
private def rankPart12 : List PrimeRankEntry := [
⟨829,28,69,[(3,1),(23,4)]⟩,
⟨839,28,838,[(2,1),(419,20)]⟩,
⟨853,29,427,[(7,2),(61,7)]⟩,
⟨857,29,429,[(3,1),(11,3),(13,3)]⟩,
⟨859,29,78,[(2,1),(3,1),(13,3)]⟩,
⟨863,29,864,[(2,1),(2,1),(2,1),(2,1),(2,1),(3,1),(3,1),(3,1)]⟩,
⟨877,29,439,[(439,20)]⟩,
⟨881,29,88,[(2,1),(2,1),(2,1),(11,3)]⟩,
⟨883,29,884,[(2,1),(2,1),(13,3),(17,4)]⟩,
⟨887,29,888,[(2,1),(2,1),(2,1),(3,1),(37,6)]⟩,
⟨907,30,908,[(2,1),(2,1),(227,15)]⟩,
⟨911,30,70,[(2,1),(5,2),(7,2)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart12_ok : tableCheck 1001 11 rankPart12 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart12_rows : ∀ z ∈ rankPart12, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart12_ok
private def rankPart13 : List PrimeRankEntry := [
⟨919,30,102,[(2,1),(3,1),(17,4)]⟩,
⟨929,30,464,[(2,1),(2,1),(2,1),(2,1),(29,5)]⟩,
⟨937,30,469,[(7,2),(67,8)]⟩,
⟨941,30,470,[(2,1),(5,2),(47,6)]⟩,
⟨947,30,948,[(2,1),(2,1),(3,1),(79,8)]⟩,
⟨953,30,53,[(53,7)]⟩,
⟨967,31,88,[(2,1),(2,1),(2,1),(11,3)]⟩,
⟨971,31,970,[(2,1),(5,2),(97,9)]⟩,
⟨977,31,163,[(163,12)]⟩,
⟨983,31,984,[(2,1),(2,1),(2,1),(3,1),(41,6)]⟩,
⟨991,31,198,[(2,1),(3,1),(3,1),(11,3)]⟩,
⟨997,31,499,[(499,22)]⟩]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankPart13_ok : tableCheck 1001 11 rankPart13 = true := rfl
set_option maxRecDepth 60000 in
private theorem rankPart13_rows : ∀ z ∈ rankPart13, tableCheckRow 1001 11 z = true := List.all_eq_true.mp rankPart13_ok
def ranksTo1001 : List PrimeRankEntry := rankPart0 ++ rankPart1 ++ rankPart2 ++ rankPart3 ++ rankPart4 ++ rankPart5 ++ rankPart6 ++ rankPart7 ++ rankPart8 ++ rankPart9 ++ rankPart10 ++ rankPart11 ++ rankPart12 ++ rankPart13
set_option maxRecDepth 60000 in
private theorem ranksTo1001_rows : ∀ z ∈ ranksTo1001, tableCheckRow 1001 11 z = true :=
  combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (combineRows (rankPart0_rows) rankPart1_rows) rankPart2_rows) rankPart3_rows) rankPart4_rows) rankPart5_rows) rankPart6_rows) rankPart7_rows) rankPart8_rows) rankPart9_rows) rankPart10_rows) rankPart11_rows) rankPart12_rows) rankPart13_rows
private def lcm1001 : Nat := cutoffLCM 1001 10 1
private theorem lcm1001_has (d : Nat) (hlo : 1 ≤ d) (hhi : d ≤ 1001) : d ∣ lcm1001 := by
  apply dvd_cutoffLCM 1001 10 1 d hlo _ hhi
  exact Nat.lt_of_le_of_lt hhi (by decide)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem lcm1001_covered : lcm1001 ∣ tableProduct ranksTo1001 ^ 10 := by
  apply Nat.dvd_of_mod_eq_zero
  rfl
theorem primesTo1001_rank_table (p n : Nat) :
    Atom p ∧ p ≤ 1001 ∧ p ∣ fibN n ↔
      ∃ s ∈ ranksTo1001, s.p = p ∧ s.r ∣ n :=
  rankTable_support_rows lcm1001_has lcm1001_covered ranksTo1001_rows p n
set_option maxRecDepth 60000 in
theorem ranksTo1001_count : ranksTo1001.length = 168 := rfl
#print axioms lcm1001_covered
#print axioms ranksTo1001_rows
#print axioms primesTo1001_rank_table
#print axioms ranksTo1001_count
end WiderFibCore

