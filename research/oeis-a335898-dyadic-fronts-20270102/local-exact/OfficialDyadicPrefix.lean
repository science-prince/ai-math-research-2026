import OMAStatements.S_oeis_a335898

/-!
# Growth and a finite occurrence test for the Booker–Alkan recursion

The sequence starts 1, 1. To compute the next term, divide each of the two
preceding indices by its own term, round down, and add the terms at those
two new indices. Altug Alkan, following a suggestion of Andrew Booker,
asks whether this visits every positive integer.

We prove that the values tend to infinity but grow more slowly than every
positive power of the index. For n at least eight the two children can be
ordered so that 2u ≤ n and 3v ≤ n. An affine majorant therefore improves
its slope by a factor of 5/6 at each iteration. Both child indices escape
to infinity, hence so do the values. Now both denominators eventually
exceed 2^k, giving a(n)^k ≤ C_k n for every k and every positive n.

Two explicit uniform estimates are 11 a(n)^2 ≤ 16 n (equality at n=11)
and 5 n ≤ 2·5^a(n). For the second, we bound each parent index by a
multiple of the product of its child indices and induct along the two
branches. Thus each positive v occurs only at indices n ≤ 2·5^(v-1).
Testing that entire finite prefix decides membership, including absence.
Every interval [t,2t−2] with t≥2 contains a term. The first eight
positive integers occur.

The two remaining assertions separate coverage modulo powers of two
from uniform control of the first visit to each nonzero residue.
Together they are equivalent to exact surjectivity. For sufficiency
one binary modulus 8^v suffices at target v. The general surjectivity
conjecture remains open.

Source: OEIS A335898 (2020), statement contributed by @eltociear.
-/

namespace BookerAlkan
open OMA.S_oeis_a335898

private theorem plen (j : ℕ) : (pref j).length=j+3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pref,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem next_agree (j i : ℕ) (hi : i < j+3) :
    (pref (j+1)).getD i 0=(pref j).getD i 0 := by
  rw [pref, List.getD_append _ _ _ _ (by rwa [plen])]

private theorem agree {j k i : ℕ} (hj : j ≤ k) (hi : i < j+3) :
    (pref k).getD i 0=(pref j).getD i 0 := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [next_agree k i (by omega),ih]

private theorem read_at {i j : ℕ} (hi : i < j+3) : (pref j).getD i 0=a i := by
  unfold a
  rcases le_total i j with h|h
  · exact agree h (by omega)
  · exact (agree h hi).symm


theorem recurrence (k : ℕ) : a (k+3)=a (((k+2) / a (k+2)))+a (((k+1) / a (k+1))) := by
  rw [←read_at (j:=k+1) (by omega : k+3 < k+1+3),pref,
      List.getD_append_right _ _ _ _ (by rw [plen]),plen,Nat.sub_self]
  simp only [List.getD_cons_zero, Nat.reduceSubDiff]
  rw [read_at (by omega : k+2 < k+3),read_at (by omega : k+1 < k+3),
      read_at (by have := Nat.div_le_self (k+2) (a (k+2)); omega),
      read_at (by have := Nat.div_le_self (k+1) (a (k+1)); omega)]

theorem basic (n : ℕ) : a n ≤ n ∧ (0 < n → 0 < a n) ∧ (3 ≤ n → 2 ≤ a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 5
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have h1 := ih (k+2) (by omega)
    have h2 := ih (k+1) (by omega)
    have c1 : 0 < ((k+2) / a (k+2)) := Nat.div_pos h1.1 (h1.2.1 (by omega))
    have c2 : 0 < ((k+1) / a (k+1)) := Nat.div_pos h2.1 (h2.2.1 (by omega))
    have l1 : ((k+2) / a (k+2)) ≤ (k+2)/2 := Nat.div_le_div_left (h1.2.2 (by omega)) (by decide)
    have l2 : ((k+1) / a (k+1)) ≤ (k+1)/2 := Nat.div_le_div_left (h2.2.2 (by omega)) (by decide)
    have b1 := ih (((k+2) / a (k+2))) (by omega)
    have b2 := ih (((k+1) / a (k+1))) (by omega)
    have := b1.2.1 c1
    have := b2.2.1 c2
    rw [recurrence]
    exact ⟨by omega,by omega,by omega⟩

end BookerAlkan

/-!
# Binary lifts of adjacent rises in the Booker–Alkan recursion

Call an index q a rise at r if a(q)=r and a(q+1)=r+1. For d=2r or 2r+1 put
x=d(q+1). If a(x−1)=a(x)=d, the two quotient indices are exactly q, q+1.
Consequently a(x+1)=2r+1. For d even we have a rise at 2r. For d odd the
next quotient is still q+1, so a(x+2)=2r+2 and we have a rise at 2r+1.

The two remaining questions ask for the existence of a suitable rise among
the rises at a given level. These are sufficient tests. We make no claim
of necessity. They have finite search spaces at each level. Start at r=11
because the odd test can fail lower down, for instance at r=10. The kernel
checks the base cases by validating a table of 8195 terms including index
zero. Each term occupies five bits, least significant first. No trust in the
table is needed. See validate and small_rises.

The unconditional bounds localize the search. Write T = 2^(k(k+1)/2).
For k ≥ 2 all terms through 3T are at most 2^k and all terms from 2T
onward are at least 2^k. Moreover the last term of the long constant
interval in bands is followed by a rise of exactly one. This handles the
even lift of powers of two outright. The two tests imply every positive
level admits a rise, which in particular settles the requested modular
coverage conditional on the tests.

The sequence definition is due to the OEIS A335898 statement contributor
@eltociear. The recurrence lemma is from the parent reduction by
@jh005479-sudo.
-/

namespace OMA.R_oeis_a335898_R1_H1_R1
open OMA.S_oeis_a335898 BookerAlkan

/-- For a rise strictly between consecutive powers of two, does some such rise
also have an equal pair at the boundary obtained by scaling by 2r? -/
def H1 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 11 ≤ r → 2^k < r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) < i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a (2*r*(q+1)-1) = 2*r ∧ a (2*r*(q+1)) = 2*r

/-- The odd scaling test includes the case when the rise leaves a power of two. -/
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

theorem extend {v L R P : ℕ} (hv : 4 ≤ v) (hP : 1 ≤ P) (hPL : P ≤ L)
    (hR : 2*L ≤ R) (hRL : R ≤ 2*v*L) (hc : 2*v*P < R)
    (past : ∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v)
    (flat : ∀ n, L ≤ n → n ≤ R → a n = v) :
    ∀ m, L ≤ m → m ≤ 2*v*(R+1) →
      v ≤ a m ∧ a m ≤ 2*v ∧ (2*v*L+2 ≤ m → a m = 2*v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lm mr
    by_cases h : m ≤ R
    · rw [flat m lm h]
      refine ⟨le_rfl, by omega, ?_⟩
      intro g
      omega
    have child (j : ℕ) (hj : m ≤ j+2) (jm : j < m) :
        v ≤ 2*a (j / a j) ∧ a (j / a j) ≤ v ∧
          (2*v*L+2 ≤ m → a (j / a j) = v) := by
      obtain ⟨lo,hi,eqn⟩ := ih j jm (by omega) (by omega)
      have hp : 0 < a j := by omega
      have jl : P ≤ j / a j := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        calc
          P * a j ≤ P * (2*v) := Nat.mul_le_mul_left _ hi
          _ ≤ j := by rw [Nat.mul_comm]; omega
      have jr : j / a j ≤ R := by
        apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        by_cases h' : 2*v*L+2 ≤ j
        · rw [eqn h', Nat.mul_comm]
          exact lt_of_lt_of_le jm mr
        · calc
            j < (2*L+1)*v := by rw [add_mul, one_mul, show 2*L*v = 2*v*L by ring]; omega
            _ ≤ (R+1)*a j := Nat.mul_le_mul (by omega) lo
      refine ⟨(past _ jl jr).1, (past _ jl jr).2, fun hm => flat _ ?_ jr⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      calc
        L * a j ≤ L * (2*v) := Nat.mul_le_mul_left _ hi
        _ ≤ j := by rw [Nat.mul_comm]; omega
    obtain ⟨k, hk⟩ : ∃ k, m = k+3 := ⟨m-3, by omega⟩
    obtain ⟨l₁,u₁,e₁⟩ := child (k+2) (by omega) (by omega)
    obtain ⟨l₂,u₂,e₂⟩ := child (k+1) (by omega) (by omega)
    rw [hk, recurrence]
    exact ⟨by omega, by omega, fun hm => by rw [e₁ (by omega), e₂ (by omega)]; omega⟩

theorem bands (k : ℕ) (hk : 2 ≤ k) :
    let v := 2^k
    ∃ P L R : ℕ, 1 ≤ P ∧ P ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
      (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
      (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1 ∧
      2^(k*(k+1)/2) ≤ L ∧ L < 2 * 2^(k*(k+1)/2) ∧
      3 * 2^(k*(k+1)/2) ≤ R ∧ R+1 < 4 * 2^(k*(k+1)/2) ∧
      (∀ n, n ≤ R → a n ≤ v) ∧
      (∀ j, 2 ≤ j → j ≤ k → ∀ n, 2 * 2^(j*(j+1)/2) ≤ n → n ≤ R → 2^j ≤ a n) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨3,14,28,by decide,by decide,by decide,by decide,by decide,?_,?_,by decide +kernel,by decide,by decide,by decide,by decide,?_,?_⟩
    · intro n h1 h2
      interval_cases n <;> decide +kernel
    · intro n h1 h2
      interval_cases n <;> decide +kernel
    · intro n h
      interval_cases n <;> decide +kernel
    · intro j hj hj' n hn hn'
      obtain rfl : j = 2 := by omega
      norm_num at hn
      interval_cases n <;> decide +kernel
  | succ k hk ih =>
    let v := 2^k
    have hv : 4 ≤ v := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    obtain ⟨P,L,R,hp,hl,hr,hb,hc,past,flat,jump,tl,lt2,tr,rt4,upper,lower⟩ := ih
    have ext := extend (v := v) hv hp hl hr hb hc past flat
    have ev : 2^(k+1) = 2*v := by rw [pow_succ, Nat.mul_comm]
    let t : ℕ := 2^(k*(k+1)/2)
    have te : 2^((k+1)*(k+1+1)/2) = 2*v*t := by
      rw [show (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) by
        rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring, Nat.add_mul_div_left _ _ (by decide)],
        pow_add, ev, Nat.mul_comm]
    change t ≤ L at tl
    change L < 2*t at lt2
    change 3*t ≤ R at tr
    change R+1 < 4*t at rt4
    change ∀ n, n ≤ R → a n ≤ v at upper
    simp only [ev,te]
    have hL : L ≤ 2*v*L+2 := by nlinarith
    have hR : 2*(2*v*L+2) ≤ 2*v*(R+1) := by nlinarith [Nat.mul_le_mul_left v hr]
    refine ⟨L, 2*v*L+2, 2*v*(R+1), by omega, hL, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change R ≤ 2*v*L at hb
      nlinarith [Nat.mul_le_mul_left (2*v) (show R+1 ≤ 2*(2*v*L+2) by omega)]
    · nlinarith [Nat.mul_le_mul_left v hr]
    · intro n hn hn'
      obtain ⟨loo,hii,_⟩ := ext n hn hn'
      omega
    · intro n hn hn'
      exact (ext n (by omega) hn').2.2 hn
    · let u := 2*v*(R+1)
      have hbig : 2*v*L+2 ≤ u-1 := by unfold u; omega
      have eu : a u = 2*v := (ext u (by omega) le_rfl).2.2 (by omega)
      have eu' : a (u-1) = 2*v := (ext _ (by omega) (Nat.sub_le u 1)).2.2 hbig
      have first : u / a u = R+1 := by
        rw [eu]
        exact Nat.mul_div_cancel_left _ (by omega)
      have second : (u-1) / a (u-1) = R := by
        rw [eu']
        have hmul : u = R*(2*v) + 2*v := by unfold u; ring
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
            (by rw [Nat.succ_mul]; omega)))
          ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      have recu : a (u+1) = a (u / a u) + a ((u-1) / a (u-1)) := by
        simpa only [show u-2+3 = u+1 by omega, show u-2+2 = u by omega,
          show u-2+1 = u-1 by omega] using recurrence (u-2)
      change a (u+1) = 2*v+1
      rw [recu, first, second, jump, flat R (by omega) le_rfl]
      unfold v
      omega
    · exact (Nat.mul_le_mul_left (2*v) tl).trans (by omega)
    · nlinarith [Nat.mul_le_mul_left (2*v) (show L+1 ≤ 2*t by omega)]
    · nlinarith [Nat.mul_le_mul_left (2*v) tr]
    · nlinarith [Nat.mul_le_mul_left (2*v) (show R+2 ≤ 4*t by omega)]
    · intro n hn
      by_cases h : n ≤ R
      · have := upper n h
        omega
      · exact (ext n (by omega) hn).2.1
    · intro j hj hj' n hn hn'
      by_cases h : j ≤ k
      · by_cases h' : n ≤ R
        · exact lower j hj h n hn h'
        · exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h).trans (ext n (by omega) hn').1
      · obtain rfl : j = k+1 := by omega
        rw [te] at hn
        have hh : 2*v*L+2 ≤ 2*(2*v*t) := by
          nlinarith [Nat.mul_le_mul_left (2*v) (show L+1 ≤ 2*t by omega)]
        rw [ev, (ext n (by omega) hn').2.2 (by omega)]


theorem envelope (k : ℕ) (hk : 2 ≤ k) :
    (∀ n, n ≤ 3 * 2^(k*(k+1)/2) → a n ≤ 2^k) ∧
    (∀ n, 2 * 2^(k*(k+1)/2) ≤ n → 2^k ≤ a n) := by
  constructor
  · obtain ⟨P,L,R,_,_,_,_,_,_,_,_,_,_,hR,_,upper,_⟩ := bands k hk
    intro n hn
    exact upper n (hn.trans hR)
  · intro n hn
    obtain ⟨P,L,R,_,_,_,_,_,_,_,_,_,_,hR,_,_,lower⟩ :=
      bands (k+n) (by omega)
    have h : n ≤ (k+n)*(k+n+1)/2 := by
      have := Nat.mul_le_mul (show n ≤ k+n by omega) (show 2 ≤ k+n+1 by omega)
      omega
    have hz := Nat.lt_two_pow_self (n := (k+n)*(k+n+1)/2)
    exact lower k hk (by omega) n hn (by omega)

end OMA.R_oeis_a335898_R1_H1_R1

/-!
Exact dyadic left fronts for the official Booker–Alkan sequence.
The official dyadic-band result is used for the pre-existing right bounds.
-/
