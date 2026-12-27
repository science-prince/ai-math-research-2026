import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic


/-!
Elementary core for the a=38 exclusion (m=77) in MSE 3779447.
No Nagell--Ljunggren result is assumed; the two needed nonsquare repunits
are proved by exact polynomial sandwiches and finite small-base checks.
-/
namespace OddSigmaA38Core

def geom (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+p*geom p n

theorem geom_append (p m n : Nat) :
    geom p (m+n) = geom p m + p^m*geom p n := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    have h : m+1+n = m+n+1 := by omega
    change geom p (m+1+n) = geom p (m+1) + p^(m+1)*geom p n
    rw [h,geom,ih,geom,Nat.pow_succ']
    grind

theorem geom_mul_index (p m n : Nat) :
    geom p (m*n) = geom p m * geom (p^m) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have h : m*(n+1) = m+m*n := by grind
    change geom p (m*(n+1)) = geom p m * geom (p^m) (n+1)
    rw [h, geom_append, ih, geom]
    grind

theorem geom_step_power (p n : Nat) :
    p*geom p n+1 = geom p n + p^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    change p*(1+p*geom p n)+1 = (1+p*geom p n)+p^(n+1)
    rw [Nat.pow_succ']
    calc
      p*(1+p*geom p n)+1 = p*(p*geom p n+1)+1 := by grind
      _ = p*(geom p n+p^n)+1 := by rw [ih]
      _ = (1+p*geom p n)+p*p^n := by grind

theorem geom_mod_two (p n : Nat) (hp : p % 2 = 1) :
    geom p n % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : (p*geom p n)%2 = n%2 := by rw [Nat.mul_mod,hp,ih]; omega
    change (1+p*geom p n)%2 = (n+1)%2
    rw [Nat.add_mod 1 (p*geom p n) 2,hm]
    omega

theorem no_square_between (A P : Nat)
    (hL : P*P < A) (hU : A < (P+1)*(P+1)) (t : Nat) : A ≠ t*t := by
  intro h
  by_cases ht : t ≤ P
  · have hv := Nat.mul_le_mul ht ht
    omega
  · have ht' : P+1 ≤ t := by omega
    have hv := Nat.mul_le_mul ht' ht'
    omega

def approx7 (p : Nat) : Nat := 16*p^3+8*p^2+6*p+5
def rem7 (p : Nat) : Nat := 140*p^2+196*p+231
def approx11 (p : Nat) : Nat := 256*p^5+128*p^4+96*p^3+80*p^2+70*p+63
def rem11 (p : Nat) : Nat := 29568*p^4+42240*p^3+50556*p^2+56716*p+61567

theorem rep7_identity (p : Nat) :
    256*geom p 7 = approx7 p*approx7 p + rem7 p := by
  simp only [geom,approx7,rem7,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  grind

theorem rep11_identity (p : Nat) :
    65536*geom p 11 = approx11 p*approx11 p + rem11 p := by
  simp only [geom,approx11,rem11,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  grind

theorem rep7_remainder_cap (p : Nat) (hp : 7 ≤ p) :
    rem7 p < 2*approx7 p+1 := by
  have hM : 427*p < 84*p*p := calc
    427*p < 588*p := Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
    _ = (84*7)*p := by grind
    _ ≤ (84*p)*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
  have hL : rem7 p ≤ 140*p*p+427*p := by
    have h := Nat.mul_le_mul_left 231 (show 1 ≤ p by omega)
    rw [Nat.mul_one] at h
    unfold rem7
    rw [Nat.pow_two]
    have h' : 196*p+231*p=427*p := by grind
    have h'' : 140*(p*p)=140*p*p := by grind
    rw [h''] 
    omega
  have hU : 224*p*p ≤ 2*approx7 p+1 := calc
    224*p*p = 32*7*p*p := by grind
    _ ≤ 32*p*p*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    _ = 32*p^3 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; grind
    _ ≤ 2*approx7 p+1 := by
      unfold approx7
      have h : 2*(16*p^3+8*p^2+6*p+5)+1 =
         32*p^3+(16*p^2+12*p+11) := by grind
      rw [h]
      exact Nat.le_add_right _ _
  have hsum : 140*p*p+84*p*p=224*p*p := by grind
  omega

theorem rep11_remainder_cap (p : Nat) (hp : 64 ≤ p) :
    rem11 p < 2*approx11 p+1 := by
  have h0 : 0 < p := by omega
  have h1 : 1 ≤ p^3 := Nat.one_le_pow _ _ h0
  have h2 : p ≤ p^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h0 (show (1:Nat)≤3 by decide)
  have h3 : p^2 ≤ p^3 := Nat.pow_le_pow_right h0 (by decide)
  have hL : rem11 p ≤ 29568*p^4+211079*p^3 := calc
    rem11 p = 29568*p^4+42240*p^3+50556*p^2+56716*p+61567 := rfl
    _ ≤ 29568*p^4+42240*p^3+50556*p^3+56716*p^3+61567*p^3 := by
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _)
          (Nat.mul_le_mul_left _ h2))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 61567 h1)
    _ = 29568*p^4+211079*p^3 := by grind
  have hM : 211079*p^3 < 3456*p^4 := calc
    211079*p^3 < 221184*p^3 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos h0)
    _ = (3456*64)*p^3 := by grind
    _ ≤ (3456*p)*p^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = 3456*p^4 := by rw [Nat.pow_succ']; grind
  have hU : 33024*p^4 ≤ 2*approx11 p+1 := calc
    33024*p^4 = (512*64)*p^4+256*p^4 := by grind
    _ ≤ (512*p)*p^4+256*p^4 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)) _
    _ = 512*p^5+256*p^4 := by rw [Nat.pow_succ']; grind
    _ ≤ 2*approx11 p+1 := by
      unfold approx11
      have h : 2*(256*p^5+128*p^4+96*p^3+80*p^2+70*p+63)+1 =
        (512*p^5+256*p^4)+(192*p^3+160*p^2+140*p+127) := by grind
      rw [h]
      exact Nat.le_add_right _ _
  have hsum : 29568*p^4+3456*p^4=33024*p^4 := by grind
  omega

private theorem scale_contra (N P D R : Nat)
    (hId : D*D*N = P*P+R) (hR : 0 < R) (hcap : R < 2*P+1) (t : Nat) :
    N ≠ t*t := by
  intro he
  have hLt : P*P < D*D*N := by omega
  have hSq : (P+1)*(P+1) = P*P+2*P+1 := by grind
  have hGt : D*D*N < (P+1)*(P+1) := by omega
  have ht : D*D*N = (D*t)*(D*t) := by rw [he]; grind
  exact no_square_between (D*D*N) P hLt hGt (D*t) ht

def low11 (i : Fin 31) : Nat := (([297,3493,18153,62630,168911,386454,786027,1463555,2543949,4184958,6580997,9966999,14622244,20874206,29102392,39742179,53288658,70300470,91403650,117295463,148748248,186613254,231824484,285402531,348458422,422197454,507923038,607040536,721061100,851605519,1000408048] : List Nat)[i.val]?).getD 0

theorem small11 : ∀ i : Fin 31, low11 i * low11 i < geom (2*i.val+3) 11 ∧
    geom (2*i.val+3) 11 < (low11 i+1)*(low11 i+1) := by decide

theorem rep7_not_square (p : Nat) (hp : 3 ≤ p) (ho : p%2=1) (t : Nat) :
    geom p 7 ≠ t*t := by
  by_cases h : 7 ≤ p
  · exact scale_contra (geom p 7) (approx7 p) 16 (rem7 p) (rep7_identity p)
      (by unfold rem7; omega) (rep7_remainder_cap p h) t
  · have hh : p=3 ∨ p=5 := by omega
    rcases hh with rfl | rfl
    · exact no_square_between (geom 3 7) 33 (by decide) (by decide) t
    · exact no_square_between (geom 5 7) 139 (by decide) (by decide) t

theorem rep11_not_square (p : Nat) (hp : 3 ≤ p) (ho : p%2=1) (t : Nat) :
    geom p 11 ≠ t*t := by
  by_cases h : 64 ≤ p
  · exact scale_contra (geom p 11) (approx11 p) 256 (rem11 p) (rep11_identity p)
      (by unfold rem11; omega) (rep11_remainder_cap p h) t
  · let i : Fin 31 := ⟨(p-3)/2, by omega⟩
    have he : p = 2*i.val+3 := by dsimp [i]; omega
    rw [he]
    exact no_square_between (geom (2*i.val+3) 11) (low11 i) (small11 i).1 (small11 i).2 t

end OddSigmaA38Core

#print axioms OddSigmaA38Core.geom_append
#print axioms OddSigmaA38Core.geom_mul_index
#print axioms OddSigmaA38Core.geom_step_power
#print axioms OddSigmaA38Core.geom_mod_two
#print axioms OddSigmaA38Core.no_square_between
#print axioms OddSigmaA38Core.rep7_identity
#print axioms OddSigmaA38Core.rep11_identity
#print axioms OddSigmaA38Core.rep7_remainder_cap
#print axioms OddSigmaA38Core.rep11_remainder_cap
#print axioms OddSigmaA38Core.small11
#print axioms OddSigmaA38Core.rep7_not_square
#print axioms OddSigmaA38Core.rep11_not_square

/-! Exact Mathlib reduction excluding x=p^38 for every odd prime p. -/
namespace OddSigmaA38Mathlib

open ArithmeticFunction Finset
open scoped BigOperators
open OddSigmaA38Core

theorem geom_eq_sum (p n : ℕ) : geom p n = ∑ i ∈ range n, p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    calc
      geom p (n+1) = 1+p*geom p n := rfl
      _ = 1+p*(∑ i ∈ range n, p^i) := by rw [ih]
      _ = ∑ i ∈ range (n+1), p^i := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_succ',pow_zero,add_comm]

theorem sigma_prime_pow_geom {p : ℕ} (hp : p.Prime) (b : ℕ) :
    sigma 1 (p^b) = geom p (b+1) :=
  (sigma_one_apply_prime_pow hp).trans (geom_eq_sum p (b+1)).symm

theorem geom_congr {p q k : ℕ} (h : p ≡ q [MOD k]) (n : ℕ) :
    geom p n ≡ geom q n [MOD k] := by
  induction n with
  | zero => exact Nat.ModEq.refl _
  | succ n ih => exact (Nat.ModEq.refl 1).add (h.mul ih)

private theorem geom_one (n : ℕ) : geom 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+1*geom 1 n = n+1
    rw [one_mul,ih,add_comm]

theorem pow_congr_of_geom_dvd {p n k : ℕ} (hd : k ∣ geom p n) :
    p^n ≡ 1 [MOD k] := by
  have h0 : geom p n ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr hd
  have h1 : p*geom p n+1 ≡ 1 [MOD k] := by
    simpa only [mul_zero,zero_add] using (h0.mul_left p).add_right 1
  have h2 : geom p n+p^n ≡ p^n [MOD k] := by
    simpa only [zero_add] using h0.add_right (p^n)
  rw [geom_step_power] at h1
  exact h2.symm.trans h1

theorem geom_dvd_len_of_one {p n k : ℕ} (h : p ≡ 1 [MOD k])
    (hd : k ∣ geom p n) : k ∣ n := by
  have hh := geom_congr h n
  rw [geom_one] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))

private theorem residue11 : ∀ i : Fin 11, geom i.val 7 % 11 ≠ 0 := by decide
private theorem residue7 : ∀ i : Fin 7, geom i.val 11 % 7 ≠ 0 := by decide

theorem no11_dvd_geom7 (p : ℕ) : ¬ 11 ∣ geom p 7 := by
  intro h
  have hm := (geom_congr (Nat.mod_modEq p 11) 7).trans (Nat.modEq_zero_iff_dvd.mpr h)
  exact residue11 ⟨p%11,Nat.mod_lt _ (by decide)⟩
    (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hm))

theorem no7_dvd_geom11 (p : ℕ) : ¬ 7 ∣ geom p 11 := by
  intro h
  have hm := (geom_congr (Nat.mod_modEq p 7) 11).trans (Nat.modEq_zero_iff_dvd.mpr h)
  exact residue7 ⟨p%7,Nat.mod_lt _ (by decide)⟩
    (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hm))

private theorem residue5_7 : ∀ i : Fin 5, geom i.val 7 % 5 ≠ 0 := by decide
private theorem residue5_11 : ∀ i : Fin 5, geom i.val 11 % 5 ≠ 0 := by decide

theorem no5_dvd_geom7 (p : ℕ) : ¬ 5 ∣ geom p 7 := by
  intro h
  have hm := (geom_congr (Nat.mod_modEq p 5) 7).trans (Nat.modEq_zero_iff_dvd.mpr h)
  exact residue5_7 ⟨p%5,Nat.mod_lt _ (by decide)⟩
    (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hm))

theorem no5_dvd_geom11 (p : ℕ) : ¬ 5 ∣ geom p 11 := by
  intro h
  have hm := (geom_congr (Nat.mod_modEq p 5) 11).trans (Nat.modEq_zero_iff_dvd.mpr h)
  exact residue5_11 ⟨p%5,Nat.mod_lt _ (by decide)⟩
    (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hm))

theorem geom_coprime_complement_of_coprime {p m n : ℕ} (h : (geom p m).Coprime n) :
    (geom p m).Coprime (geom (p^m) n) := by
  let g := Nat.gcd (geom p m) (geom (p^m) n)
  have hA : g ∣ geom p m := Nat.gcd_dvd_left _ _
  have hB : g ∣ geom (p^m) n := Nat.gcd_dvd_right _ _
  have hN : g ∣ n := geom_dvd_len_of_one (pow_congr_of_geom_dvd hA) hB
  have hAB : Nat.gcd (geom p m) n = 1 := h
  apply Nat.eq_one_of_dvd_one
  have hG := Nat.dvd_gcd hA hN
  rwa [hAB] at hG

theorem geom_coprime_complement {p m n : ℕ} (hn : n.Prime) (h : ¬ n ∣ geom p m) :
    (geom p m).Coprime (geom (p^m) n) :=
  geom_coprime_complement_of_coprime (hn.coprime_iff_not_dvd.mpr h).symm

theorem geom7_tail_coprime (p j : ℕ) : (geom p 7).Coprime (11*5^j) := by
  have h11 : Nat.gcd (geom p 7) 11 = 1 :=
    ((show (11:Nat).Prime by decide).coprime_iff_not_dvd.mpr (no11_dvd_geom7 p)).symm
  have h5 : Nat.gcd (geom p 7) 5 = 1 :=
    ((show (5:Nat).Prime by decide).coprime_iff_not_dvd.mpr (no5_dvd_geom7 p)).symm
  change Nat.gcd (geom p 7) (11*5^j) = 1
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one h11]
  exact Nat.gcd_pow_right_of_gcd_eq_one h5

theorem geom11_tail_coprime (p j : ℕ) : (geom p 11).Coprime (7*5^j) := by
  have h7 : Nat.gcd (geom p 11) 7 = 1 :=
    ((show (7:Nat).Prime by decide).coprime_iff_not_dvd.mpr (no7_dvd_geom11 p)).symm
  have h5 : Nat.gcd (geom p 11) 5 = 1 :=
    ((show (5:Nat).Prime by decide).coprime_iff_not_dvd.mpr (no5_dvd_geom11 p)).symm
  change Nat.gcd (geom p 11) (7*5^j) = 1
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one h7]
  exact Nat.gcd_pow_right_of_gcd_eq_one h5

theorem five_pow_mod4 (j : ℕ) : 5^j % 4 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      5^(j+1)%4 = ((5^j)%4*(5%4))%4 := by rw [pow_succ,Nat.mul_mod]
      _ = 1 := by rw [ih]

theorem geom7_geom11_coprime (p : ℕ) : (geom p 7).Coprime (geom p 11) := by
  let g := Nat.gcd (geom p 7) (geom p 11)
  have hA : g ∣ geom p 7 := Nat.gcd_dvd_left _ _
  have hB : g ∣ geom p 11 := Nat.gcd_dvd_right _ _
  have h7 := pow_congr_of_geom_dvd hA
  have h11 := pow_congr_of_geom_dvd hB
  have h56 : p^56 ≡ 1 [MOD g] := by
    rw [show (56:Nat)=7*8 by decide,pow_mul]
    simpa only [one_pow] using h7.pow 8
  have h55 : p^55 ≡ 1 [MOD g] := by
    rw [show (55:Nat)=11*5 by decide,pow_mul]
    simpa only [one_pow] using h11.pow 5
  have h56p : p^56 ≡ p [MOD g] := by
    rw [show (56:Nat)=55+1 by decide,pow_succ]
    simpa only [one_mul] using h55.mul_right p
  have h1 : p ≡ 1 [MOD g] := h56p.symm.trans h56
  have hD := Nat.dvd_gcd (geom_dvd_len_of_one h1 hA) (geom_dvd_len_of_one h1 hB)
  exact Nat.eq_one_of_dvd_one (show g ∣ 1 from hD)

theorem sigma_odd_implies_square {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) :
    IsSquare n := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  have hFactor : ∀ q : ℕ, q.Prime → Even (n.factorization q) := by
    intro q hq
    by_cases hd : q ∣ n
    · let a := n.factorization q
      let X := q^a
      let Y := n/X
      have hXY : X*Y=n := Nat.ordProj_mul_ordCompl_eq_self n q
      have hCP : X.Coprime Y := (Nat.coprime_ordCompl hq hn0).pow_left _
      have hS : sigma 1 n = geom q (a+1) * sigma 1 Y := calc
        sigma 1 n = sigma 1 (X*Y) := by rw [hXY]
        _ = _ := by
          rw [(isMultiplicative_sigma (k:=1)).map_mul_of_coprime hCP]
          exact congrArg (fun z : ℕ => z * sigma 1 Y) (sigma_prime_pow_geom hq a)
      have hO : Odd (geom q (a+1)) := (Nat.odd_mul.mp (hS ▸ hs)).1
      obtain ⟨v,hv⟩ := hd
      have hQo : Odd q := (Nat.odd_mul.mp (hv ▸ hn)).1
      have hM := geom_mod_two q (a+1) (Nat.odd_iff.mp hQo)
      have hM0 := Nat.odd_iff.mp hO
      change Even a
      exact ⟨a/2, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact ⟨0, rfl⟩
  let z := ∏ q ∈ n.primeFactors, q^(n.factorization q/2)
  refine ⟨z, ?_⟩
  calc
    n = ∏ q ∈ n.primeFactors, q^(n.factorization q) :=
      Nat.prod_primeFactors_pow_factorization hn0
    _ = ∏ q ∈ n.primeFactors, (q^(n.factorization q/2))^2 := by
      refine Finset.prod_congr rfl ?_
      intro q hq
      rw [←pow_mul]
      obtain ⟨a,ha⟩ := hFactor q (Nat.prime_of_mem_primeFactors hq)
      have he : (n.factorization q)/2*2 = n.factorization q := by omega
      rw [he]
    _ = z^2 := Finset.prod_pow _ _ _
    _ = z*z := pow_two z

theorem sigma_even_of_odd_nonsquare {n : ℕ} (hn : Odd n) (h : ¬ IsSquare n) :
    Even (sigma 1 n) :=
  Nat.not_odd_iff_even.mp (fun hO => h (sigma_odd_implies_square hn hO))

set_option maxHeartbeats 800000 in
/-- A full, unbounded prime-base subfamily exclusion for MSE 3779447. -/
theorem odd_prime_power_77_five_excluded {p a j : ℕ} (hp : p.Prime) (hpo : Odd p)
    (len : 2*a+1 = 77*5^j) :
    sigma 1 (sigma 1 ((p^a)^2)) ≠ 2*(p^a)*sigma 1 (p^a) := by
  have hLen4 : (2*a+1)%4=1 := by
    calc
      (2*a+1)%4 = ((77%4)*((5^j)%4))%4 := by rw [len,Nat.mul_mod]
      _ = 1 := by rw [five_pow_mod4]
  have hAmod : (a+1)%2=1 := by omega
  let N := geom p (2*a+1)
  let A := geom p 7
  let B := geom p 11
  let V := geom (p^7) (11*5^j)
  let W := geom (p^11) (7*5^j)
  have hN1 : N = A*V := by
    unfold N
    rw [len,show 77*5^j=7*(11*5^j) by ring]
    exact geom_mul_index p 7 (11*5^j)
  have hN2 : N = B*W := by
    unfold N
    rw [len,show 77*5^j=11*(7*5^j) by ring]
    exact geom_mul_index p 11 (7*5^j)
  have hAV : A.Coprime V := geom_coprime_complement_of_coprime (geom7_tail_coprime p j)
  have hBW : B.Coprime W := geom_coprime_complement_of_coprime (geom11_tail_coprime p j)
  have hAB : A.Coprime B := geom7_geom11_coprime p
  have hBdvN : B ∣ N := ⟨W,hN2⟩
  have hBdvV : B ∣ V := hAB.symm.dvd_mul_left.mp (hN1 ▸ hBdvN)
  obtain ⟨K,hK⟩ := hBdvV
  have hPmod := Nat.odd_iff.mp hpo
  have hPA : Odd A := Nat.odd_iff.mpr (geom_mod_two p 7 hPmod)
  have hPB : Odd B := Nat.odd_iff.mpr (geom_mod_two p 11 hPmod)
  have hBpos : 0 < B := by obtain ⟨z,hz⟩ := hPB; omega
  have hW : W=A*K := by
    apply Nat.mul_left_cancel hBpos
    rw [← hN2,hN1,hK]
    ring
  have hBK : B.Coprime K := hBW.of_dvd_right ⟨A, by rw [hW,mul_comm]⟩
  have hsN : sigma 1 N = sigma 1 A * (sigma 1 B * sigma 1 K) := by
    rw [hN1,(isMultiplicative_sigma (k:=1)).map_mul_of_coprime hAV,hK,
      (isMultiplicative_sigma (k:=1)).map_mul_of_coprime hBK]
  have hp3 := hp.odd_iff.mp hpo
  have hEvA : Even (sigma 1 A) := sigma_even_of_odd_nonsquare hPA (by
    rintro ⟨t,ht⟩
    exact rep7_not_square p hp3 hPmod t ht)
  have hEvB : Even (sigma 1 B) := sigma_even_of_odd_nonsquare hPB (by
    rintro ⟨t,ht⟩
    exact rep11_not_square p hp3 hPmod t ht)
  obtain ⟨u,hu⟩ := hEvA
  obtain ⟨v,hv⟩ := hEvB
  have hs4 : 4 ∣ sigma 1 N := ⟨u*v*sigma 1 K, by rw [hsN,hu,hv]; ring⟩
  have hIn : sigma 1 ((p^a)^2) = N := by
    rw [←pow_mul,mul_comm a 2]
    exact sigma_prime_pow_geom hp (2*a)
  have hOddS : Odd (sigma 1 (p^a)) := by
    rw [sigma_prime_pow_geom hp]
    apply Nat.odd_iff.mpr
    rw [geom_mod_two p (a+1) hPmod]
    exact hAmod
  have hOddT : Odd ((p^a)*sigma 1 (p^a)) := Nat.odd_mul.mpr ⟨hpo.pow,hOddS⟩
  intro hEq
  rw [hIn] at hEq
  have hs4' : 4 ∣ 2*((p^a)*sigma 1 (p^a)) := by rw [←mul_assoc,←hEq]; exact hs4
  obtain ⟨w,hw⟩ := hs4'
  obtain ⟨z,hz⟩ := hOddT
  omega

theorem odd_prime_power_38_excluded {p : ℕ} (hp : p.Prime) (hpo : Odd p) :
    sigma 1 (sigma 1 ((p^38)^2)) ≠ 2*(p^38)*sigma 1 (p^38) :=
  odd_prime_power_77_five_excluded hp hpo (j:=0) (by decide)

end OddSigmaA38Mathlib

#print axioms OddSigmaA38Mathlib.geom_eq_sum
#print axioms OddSigmaA38Mathlib.sigma_prime_pow_geom
#print axioms OddSigmaA38Mathlib.geom_congr
#print axioms OddSigmaA38Mathlib.pow_congr_of_geom_dvd
#print axioms OddSigmaA38Mathlib.geom_dvd_len_of_one
#print axioms OddSigmaA38Mathlib.no11_dvd_geom7
#print axioms OddSigmaA38Mathlib.no7_dvd_geom11
#print axioms OddSigmaA38Mathlib.geom_coprime_complement
#print axioms OddSigmaA38Mathlib.geom7_geom11_coprime
#print axioms OddSigmaA38Mathlib.sigma_odd_implies_square
#print axioms OddSigmaA38Mathlib.sigma_even_of_odd_nonsquare
#print axioms OddSigmaA38Mathlib.odd_prime_power_38_excluded

#print axioms OddSigmaA38Mathlib.no5_dvd_geom7
#print axioms OddSigmaA38Mathlib.no5_dvd_geom11
#print axioms OddSigmaA38Mathlib.geom_coprime_complement_of_coprime
#print axioms OddSigmaA38Mathlib.geom7_tail_coprime
#print axioms OddSigmaA38Mathlib.geom11_tail_coprime
#print axioms OddSigmaA38Mathlib.five_pow_mod4
#print axioms OddSigmaA38Mathlib.odd_prime_power_77_five_excluded
