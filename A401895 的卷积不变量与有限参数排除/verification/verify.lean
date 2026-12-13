import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a401895_R1_H3_R1_H1_R1
def H1 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < r → 6*(r+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    s.length < 2040060 →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

open Finset

lemma arithmetic_port (r : ℕ) (a b : ℕ → ℤ) (rx ry X Y u v : ℤ)
    (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
    (na : ∀ i<r, 0≤a i) (nb : ∀ i<r, 0≤b i)
    (ones : ∀ k<r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) = 1)
    (hprod : (1000000:ℤ)^(r+1) ∣
      3*(777*(∑ i ∈ range r, a i*(1000000:ℤ)^i)+(1000000:ℤ)^r*rx)*
        (858*(∑ i ∈ range r, b i*(1000000:ℤ)^i)+(1000000:ℤ)^r*ry)+2)
    (hu : u=777000*(∑ i ∈ range r, a i*(1000000:ℤ)^(r-1-i)))
    (hv : v=858000*(∑ i ∈ range r, b i*(1000000:ℤ)^(r-1-i)))
    (xp : 0≤X) (yp : 0≤Y)
    (loU : 777*(1000000:ℤ)^r ≤ 1000*u)
    (loV : 858*(1000000:ℤ)^r ≤ 1000*v)
    (next : 3*(1000000*u+X)*(1000000*v+Y) < 2*(1000000*(1000000:ℤ)^r)^2) :
    let H := ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2
    (H=0 ∨ H=1) ∧ ((1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-H)) ∧
    2574*X+2331*Y ≤ (if H=0 then 2000000000 else 2000) ∧
    (H+a r+b r=1 → ∀ k<r+1,
      (∑ p ∈ ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) = 1) := by
  have low_block_congruence (A C P G H a c p k rx ry : ℤ)
      (hP : P = 1000000*p) (hPpos : 0<P)
      (hA : A = 1+1000000*a) (hC : C = 1+1000000*c)
      (hAC : A*C = G+H*P+(1000000*P)*k)
      (hgeom : 999999*G+1=P)
      (hprod : (1000000*P) ∣ 3*(777*A+P*rx)*(858*C+P*ry)+2) :
      (1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-H) := by
    let E := 2574*rx+2331*ry+2*(1-H)
    let K := 2*H+1999998*k+2331*a*ry+2574*c*rx+3*p*rx*ry
    have hid : 3*(777*A+P*rx)*(858*C+P*ry)+2 = P*E+(1000000*P)*K := by
      dsimp [E,K]
      linear_combination 1999998*hAC + 2*hgeom +
        (2331*P*ry)*hA + (2574*P*rx)*hC + (3*P*rx*ry)*hP
    obtain ⟨z,hz⟩ := hprod
    rw [hid] at hz
    have heq : P*E = P*(1000000*(z-K)) := by nlinarith [hz]
    have hp0 : P ≠ 0 := by omega
    have hc := mul_left_cancel₀ hp0 heq
    exact ⟨z-K,hc⟩

  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2

  have convolution_full (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), hf r a b k * (1000000:ℤ)^k) =
        (∑ i ∈ range r, a i*(1000000:ℤ)^i) * (∑ j ∈ range r, b j*(1000000:ℤ)^j) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := range r ×ˢ range r) (t := range (2*r+1))
      (g := fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [mem_product,mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*(1000000:ℤ)^(p.1+p.2))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=k),
          a p.1*b p.2*(1000000:ℤ)^(p.1+p.2) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [hf]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p ∈ range r ×ˢ range r, a p.1*b p.2*(1000000:ℤ)^(p.1+p.2) := hfiber
      _ = _ := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [pow_add]
        ring

  have low_convolution (r : ℕ) (a b : ℕ → ℤ)
      (hone : ∀ k<r, hf r a b k = 1) :
      ∃ z : ℤ, (∑ i ∈ range r, a i*(1000000:ℤ)^i) * (∑ j ∈ range r, b j*(1000000:ℤ)^j) =
        (∑ k ∈ range r, (1000000:ℤ)^k) + hf r a b r * (1000000:ℤ)^r +
          (1000000:ℤ)^(r+1)*z := by
    let q : ℕ → ℤ := fun k => hf r a b k * (1000000:ℤ)^k
    let z := ∑ k ∈ range r, hf r a b (r+1+k)*(1000000:ℤ)^k
    refine ⟨z, ?_⟩
    rw [←convolution_full]
    have he : 2*r+1 = (r+1)+r := by omega
    rw [he, Finset.sum_range_add, Finset.sum_range_succ]
    have hp : (∑ k ∈ range r, hf r a b k * (1000000:ℤ)^k) =
        ∑ k ∈ range r, (1000000:ℤ)^k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hone k (mem_range.mp hk),one_mul]
    rw [hp]
    dsimp [z]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_add]
    ring

  have sum_with_first (r : ℕ) (a : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) :
      ∃ z : ℤ, (∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i) = 1+1000000*z := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    refine ⟨∑ i ∈ Finset.range s, a (i+1)*(1000000:ℤ)^i, ?_⟩
    rw [Finset.sum_range_succ', ha]
    simp only [pow_zero,mul_one, Finset.mul_sum]
    have h : (∑ i ∈ Finset.range s, a (i+1)*(1000000:ℤ)^(i+1)) =
        ∑ i ∈ Finset.range s, 1000000*(a (i+1)*(1000000:ℤ)^i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [h]
    ring

  have low_from_flags (r : ℕ) (a b : ℕ → ℤ) (rx ry : ℤ)
      (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
      (hone : ∀ k<r, hf r a b k = 1)
      (hprod : (1000000:ℤ)^(r+1) ∣
        3*(777*(∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i)+(1000000:ℤ)^r*rx)*
          (858*(∑ i ∈ Finset.range r, b i*(1000000:ℤ)^i)+(1000000:ℤ)^r*ry)+2) :
      (1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-hf r a b r) := by
    let A := ∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i
    let C := ∑ i ∈ Finset.range r, b i*(1000000:ℤ)^i
    let P := (1000000:ℤ)^r
    let G := ∑ k ∈ Finset.range r, (1000000:ℤ)^k
    obtain ⟨aa,hA⟩ := sum_with_first r a hr ha
    obtain ⟨cc,hC⟩ := sum_with_first r b hr hb
    obtain ⟨z,hAC⟩ := low_convolution r a b hone
    have hgeom : 999999*G+1=P := by
      have hg := geom_sum_mul_add (999999:ℤ) r
      dsimp [G,P]
      norm_num at hg
      linarith only [hg]
    obtain ⟨s,rs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hP : P=1000000*(1000000:ℤ)^s := by dsimp [P]; rw [rs,pow_succ]; ring
    have hp : 0<P := by dsimp [P]; positivity
    have hAC' : A*C=G+hf r a b r*P+(1000000*P)*z := by
      dsimp [A,C,G,P] at *
      rw [pow_succ] at hAC
      nlinarith only [hAC]
    apply low_block_congruence A C P G (hf r a b r) aa cc ((1000000:ℤ)^s) z rx ry hP hp hA hC hAC' hgeom
    dsimp [A,C,P] at *
    rw [pow_succ] at hprod
    simpa [mul_comm] using hprod

  have hf_extension_old (r k : ℕ) (a b : ℕ → ℤ) (hk : k<r) :
      hf (r+1) a b k = hf r a b k := by
    unfold hf
    have he : ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=k) =
        ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k) := by
      ext ⟨i,j⟩
      simp only [mem_filter,mem_product,mem_range]
      omega
    rw [he]

  have hf_extension_new (r : ℕ) (a b : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) (hb : b 0=1) :
      hf (r+1) a b r = hf r a b r + a r + b r := by
    unfold hf
    let S := (range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r
    have hset : ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=r) =
        insert (r,0) (insert (0,r) S) := by
      ext ⟨i,j⟩
      simp only [mem_filter,mem_product,mem_range,mem_insert,Prod.mk.injEq,S]
      omega
    have hleft : (r,0) ∉ S := by simp [S]
    have hright : (0,r) ∉ S := by simp [S]
    have hne : (r,0) ≠ (0,r) := by intro h; have := congrArg Prod.fst h; omega
    rw [hset, sum_insert (by simp [hne,hleft]),sum_insert hright]
    simp only [ha,hb,mul_one,one_mul]
    ring

  have hf_extension_invariant (r : ℕ) (a b : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
      (hold : ∀ k<r, hf r a b k=1) (hnext : hf r a b r+a r+b r=1) :
      ∀ k<r+1, hf (r+1) a b k=1 := by
    intro k hk
    by_cases h : k<r
    · rw [hf_extension_old r k a b h]; exact hold k h
    · have : k=r := by omega
      subst k
      rw [hf_extension_new r a b hr ha hb]
      exact hnext

  have next_flag_cases (H ar br : ℤ) (hH : H=0 ∨ H=1)
      (ha : ar=0 ∨ ar=1) (hb : br=0 ∨ br=1)
      (he : H+ar+br=1) :
      (H=0 ∧ ((ar=1 ∧ br=0) ∨ (ar=0 ∧ br=1))) ∨
        (H=1 ∧ ar=0 ∧ br=0) := by
    rcases hH with hH|hH <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega

  let B : ℤ := 1000000

  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^(r-1-i)

  have reversed_product (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), hf r a b k * B^(2*r-k)) =
        B^2 * upper r a * upper r b := by
    let S := range r ×ˢ range r
    have fib := sum_fiberwise_of_maps_to (s:=S) (t:=range (2*r+1))
      (g:=fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [S, mem_product, mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*B^(2*r-(p.1+p.2)))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ S.filter (fun p : ℕ×ℕ => p.1+p.2=k),
        a p.1*b p.2*B^(2*r-(p.1+p.2)) := by
          apply sum_congr rfl
          intro k hk
          dsimp only [hf]
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ S, a p.1*b p.2*B^(2*r-(p.1+p.2)) := fib
      _ = _ := by
        simp only [S, sum_product, upper, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have iBound := mem_range.mp hi
        have jBound := mem_range.mp hj
        rw [show 2*r-(j+i) = 2+(r-1-j)+(r-1-i) by omega, pow_add, pow_add]
        ring

  have geometric (r : ℕ) : (B-1)* (∑ i ∈ range r, B^i) = B^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring

  have core_bound (r : ℕ) (a b : ℕ → ℤ) (na : ∀ i<r, 0≤a i) (nb : ∀ i<r, 0≤b i)
      (ones : ∀ k<r, hf r a b k=1) :
      3*B*(777000*upper r a)*(858000*upper r b) + 2*B*B^r ≥
        2*B*(B^r)^2 + 2*(B-1)*B^r*hf r a b r := by
    have nonneg (k : ℕ) : 0 ≤ hf r a b k := by
      apply sum_nonneg
      intro p hp
      have pos := mem_product.mp (mem_filter.mp hp).1
      exact mul_nonneg (na _ (mem_range.mp pos.1)) (nb _ (mem_range.mp pos.2))
    have truncated := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun k => hf r a b k*B^(2*r-k))
      (Finset.range_mono (show r+1 ≤ 2*r+1 by omega))
      (by intro k hk hbad; exact mul_nonneg (nonneg k) (by positivity))
    rw [sum_range_succ, reversed_product, show 2*r-r=r by omega] at truncated
    have sums : (∑ k ∈ range r, hf r a b k * B^(2*r-k)) =
        (B^r*B) * (∑ k ∈ range r, B^k) := by
      rw [← sum_range_reflect (fun k => B^k) r, mul_sum]
      apply sum_congr rfl
      intro k hk
      have : k<r := mem_range.mp hk
      rw [ones k this,one_mul,show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
    rw [sums] at truncated
    let S := ∑ k ∈ range r, B^k
    have geom : (B-1)*S = B^r-1 := geometric r
    change B^r*B*S + hf r a b r*B^r ≤ B^2*upper r a*upper r b at truncated
    have scaled := mul_le_mul_of_nonneg_left truncated (by norm_num [B] : 0 ≤ 2*(B-1))
    have relation := congrArg (fun t : ℤ => 2*B*B^r*t) geom
    change 2*B*B^r*((B-1)*S) = 2*B*B^r*(B^r-1) at relation
    change 3*1000000*(777000*upper r a)*(858000*upper r b) + 2*1000000*B^r ≥
      2*1000000*(B^r)^2 + 2*(1000000-1)*B^r*hf r a b r
    norm_num only [B] at scaled relation ⊢
    linarith only [scaled,relation]

  have next_limit (W u v X Y H : ℤ) (wp : 0<W) (xp : 0≤X) (yp : 0≤Y)
      (nh : 0≤H) (loU : 777*W ≤ 1000*u) (loV : 858*W ≤ 1000*v)
      (res : 3*B*u*v+2*B*W ≥ 2*B*W^2+2*(B-1)*W*H)
      (next : 3*(B*u+X)*(B*v+Y) < 2*(B*W)^2) :
      (H=0 ∨ H=1) ∧ 2574*X+2331*Y ≤ (if H=0 then 2000000000 else 2000) := by
    have mU := mul_le_mul_of_nonneg_right loU yp
    have mV := mul_le_mul_of_nonneg_right loV xp
    have xy := mul_nonneg xp yp
    have weighted : W*(2574*X+2331*Y+2000*(B-1)*H) < W*(2000*B) := by
      norm_num only [B] at *
      linarith only [res,next,mU,mV,xy]
    have hlim := lt_of_mul_lt_mul_left weighted (le_of_lt wp)
    norm_num only [B] at hlim
    constructor
    · omega
    · split_ifs <;> omega

  have initial_one (a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1) :
      ∀ k < 1, hf 1 a b k=1 := by
    intro k hk
    have : k=0 := by omega
    subst k
    have seteq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
    dsimp only [hf]
    rw [seteq,sum_singleton]
    simp [ha,hb]

  have hon : ∀ k<r, hf r a b k=1 := ones
  have hnon : 0 ≤ hf r a b r := by
    unfold hf
    apply Finset.sum_nonneg
    intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mul_nonneg (na _ (Finset.mem_range.mp hp'.1)) (nb _ (Finset.mem_range.mp hp'.2))
  have core := core_bound r a b na nb hon
  rw [← hu, ← hv] at core
  have wp : 0 < B^r := by dsimp [B]; positivity
  have lim := next_limit (B^r) u v X Y (hf r a b r) wp xp yp hnon loU loV core next
  have low := low_from_flags r a b rx ry hr ha hb hon hprod
  refine ⟨lim.1,low,lim.2,?_⟩
  intro h
  exact hf_extension_invariant r a b hr ha hb hon h

open Finset
set_option maxHeartbeats 1400000 in

lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega

lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2

lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]

/-- The low product fixes the second new digit once the first is chosen.
Here the suffixes end in 7 and 8, and 3 · 7 is 1 modulo 10. -/
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega

lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d] := by
  cases s with
  | nil => simp at he; omega
  | cons c t =>
    have hc := small c (by simp)
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at he
    simp [he]

/-- The first pair of width-six blocks is the unique surviving state of
@yantisj2's two-ended prefix constraints in PR #116127. The lists are high-first. -/
lemma first_blocks (s : List ℕ) (hs : 6 ≤ s.length) (small : ∀ x ∈ s, x < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*(Nat.ofDigits 10 s.reverse)*(Nat.ofDigits 10 s)+2 = 2*10^(2*s.length)) :
    s.take 6 = [7,7,7,0,0,0] ∧ s.reverse.take 6 = [8,5,8,0,0,0] := by
  let branch (k : ℕ) (states : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
    let B := 10^k
    let target := 2*(10*B)^2
    states.flatMap fun (u,v,a,b) =>
      let carry := (3*a*b+2)/B
      (List.range 10).filterMap fun c =>
        let d := (9*(carry+4*c))%10
        let U := 10*u+c
        let V := 10*v+d
        if 3*U*V < target && target ≤ 3*(U+1)*(V+1)
        then some (U,V,a+B*c,b+B*d) else none

  let pool (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range' 1 (k-1)).foldl (fun states j => branch j states) [(7,8,7,8)]

  have prefix_mem :
      ∀ i, i+1 ≤ s.length →
        (Nat.ofDigits 10 (s.take (i+1)).reverse, Nat.ofDigits 10 (s.reverse.take (i+1)).reverse,
          Nat.ofDigits 10 (s.take (i+1)), Nat.ofDigits 10 (s.reverse.take (i+1))) ∈ pool (i+1) := by
    let x := Nat.ofDigits 10 s.reverse
    let y := Nat.ofDigits 10 s
    let l := s.length
    let block (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
      (Nat.ofDigits 10 (s.take j).reverse, Nat.ofDigits 10 (s.reverse.take j).reverse,
       Nat.ofDigits 10 (s.take j), Nat.ofDigits 10 (s.reverse.take j))
    have bounds (k : ℕ) (hk : k ≤ l) :
        let (u,v,a,b) := block k
        let P := 10^(l-k)
        u*P ≤ x ∧ x < (u+1)*P ∧ v*P ≤ y ∧ y < (v+1)*P ∧
        y ≡ a [MOD 10^k] ∧ x ≡ b [MOD 10^k] := by
      have one := ends s small k hk
      have other := ends s.reverse (fun i hi => small i (List.mem_reverse.mp hi)) k
        (by simpa [l] using hk)
      simp only [List.reverse_reverse, List.length_reverse] at other
      exact ⟨one.2.1, one.2.2, other.2.1, other.2.2, one.1, other.1⟩
    have tests (k : ℕ) (hk : k ≤ l) :
        let (u,v,a,b) := block k
        3*u*v < 2*(10^k)^2 ∧ 2*(10^k)^2 ≤ 3*(u+1)*(v+1) ∧
        (3*a*b+2) % (10^k) = 0 := by
      obtain ⟨hu,hu',hv,hv',ha,hb⟩ := bounds k hk
      apply prefix_tests (10^k) (10^(l-k)) x y _ _ _ _ (by positivity) _ hu hu' hv hv' ha hb
      rw [← pow_add, Nat.add_sub_of_le hk, ← pow_mul]
      simpa only [Nat.mul_comm l 2] using product
    have mem : ∀ i : ℕ, i+1 ≤ l → block (i+1) ∈ pool (i+1) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h := first_digit small (by decide : 0 < 7) h7
        have h' := first_digit (fun z hz => small z (List.mem_reverse.mp hz)) (by decide : 0 < 8) h8
        simp [block, pool, h, h']
      | succ i ih =>
        intro hkl
        let k := i+1
        have hk : k < s.length := hkl
        have hkr : k < s.reverse.length := by simpa using hk
        let c := s[k]
        let d := s.reverse[k]
        have hc : c < 10 := small c (List.getElem_mem ..)
        have hd : d < 10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
        let u := (block k).1
        let v := (block k).2.1
        let a := (block k).2.2.1
        let b := (block k).2.2.2
        have extend : block (k+1) = (10*u+c,10*v+d,a+10^k*c,b+10^k*d) := by
          obtain ⟨h₁,h₂⟩ := prefix_extend s k hk
          obtain ⟨h₃,h₄⟩ := prefix_extend s.reverse k hkr
          simp only [block, h₁, h₂, h₃, h₄, u, v, a, b, c, d]
        have ht := tests (k+1) hkl
        rw [extend] at ht
        simp only [pow_succ' (10 : ℕ) k] at ht
        have base : 10 ∣ 10^k := dvd_pow_self _ (by dsimp [k]; omega)
        obtain ⟨_,_,_,_,ha,hb⟩ := bounds k hk.le
        have lowA : a % 10 = 7 := Eq.trans (show a % 10 = y % 10 from (ha.of_dvd base).symm) h7
        have lowB : b % 10 = 8 := Eq.trans (show b % 10 = x % 10 from (hb.of_dvd base).symm) h8
        have determined := forced_digit (by positivity : 0 < 10^k) base lowA lowB hd ht.2.2
        have parent := ih (show k ≤ l from hk.le)
        have fold : pool (k+1) = branch k (pool k) := by
          simp [pool, k, List.range'_concat, List.foldl_append]
          rw [Nat.add_comm 1 i]
        change block (k+1) ∈ pool (k+1)
        rw [fold, extend]
        dsimp only [branch]
        apply List.mem_flatMap.mpr
        refine ⟨block k, parent, List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩⟩
        change (if decide (3*(10*u+c)*(10*v+_) < _) && decide (_ ≤ 3*(10*u+c+1)*(10*v+_+1))
          then some (10*u+c,10*v+_,a+10^k*c,b+10^k*_) else none) = some _
        rw [← determined]
        simp [ht.1, ht.2.1]
    exact mem
  have cert : pool 6 = [(777000,858000,777,858)] := by
    dsimp only [pool, branch]
    decide +kernel
  have state := prefix_mem 5 hs
  change (_, _, _, _) ∈ pool 6 at state
  rw [cert, List.mem_singleton] at state
  have hleft := congrArg (fun (p : ℕ × ℕ × ℕ × ℕ) => p.2.2.1) state
  have hright := congrArg (fun (p : ℕ × ℕ × ℕ × ℕ) => p.2.2.2) state
  constructor
  · apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10)
    · exact List.length_take_of_le hs
    · intro d hd
      exact small d (List.mem_of_mem_take hd)
    · simp
    · exact hleft
  · apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10)
    · exact List.length_take_of_le (by simpa using hs)
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_take hd))
    · simp
    · exact hright

/-- The first two blocks force an impossible twelve-digit trailing residue. -/

lemma high_fold (s : List ℕ) (r : ℕ) (hr : 6*r ≤ s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r-1-i)) =
      ((Nat.ofDigits (10:ℕ) ((s.take (6*r)).reverse) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ]
    have prev : 6*r ≤ s.length := by omega
    have eq : (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r+1-1-i)) =
        1000000 * ∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000:ℤ)^(r-1-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have ilt : i < r := mem_range.mp hi
      rw [show r+1-1-i = (r-1-i)+1 by omega, pow_succ]
      ring
    rw [eq, ih prev]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, List.reverse_append, Nat.ofDigits_append]
    have blockLen : (((s.drop (6*r)).take 6).reverse).length = 6 := by
      simp only [List.length_reverse, List.length_take, List.length_drop]
      omega
    rw [blockLen]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- Read the complete six-digit blocks as a base-million trailing value. -/
lemma low_fold (s : List ℕ) (r : ℕ) (hr : 6*r ≤ s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) ((s.drop (6*i)).take 6) : ℕ) : ℤ) *
        (1000000:ℤ)^i) =
      ((Nat.ofDigits (10:ℕ) (s.take (6*r)) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, Nat.ofDigits_append,
      List.length_take_of_le (by omega : 6*r ≤ s.length)]
    push_cast
    rw [pow_mul]
    ring

lemma prefix_constraints (s : List ℕ) (small : ∀ d ∈ s, d < 10)
    (product : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 = 2 * 10^(2*s.length))
    (r : ℕ) (hr : 6*r ≤ s.length) :
    3 * Nat.ofDigits (10:ℕ) (s.take (6*r)).reverse * Nat.ofDigits (10:ℕ) (s.reverse.take (6*r)).reverse <
      2*(10^(6*r))^2 ∧
      10^(6*r) ∣ 3*Nat.ofDigits (10:ℕ) (s.take (6*r))*Nat.ofDigits (10:ℕ) (s.reverse.take (6*r))+2 := by
  let k := 6*r
  let P := 10^(s.length-k)
  have one := ends s small k hr
  have two := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) k
    (by simpa using hr)
  simp only [List.reverse_reverse,List.length_reverse] at two
  have exactProd : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 = 2*(10^k*P)^2 := by
    rw [show 10^k*P=(10:ℕ)^s.length by dsimp [P]; rw [← pow_add,Nat.add_sub_of_le hr]]
    simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
  have test := prefix_tests (10^k) P (Nat.ofDigits (10:ℕ) s.reverse) (Nat.ofDigits (10:ℕ) s)
    (Nat.ofDigits (10:ℕ) (s.take k).reverse) (Nat.ofDigits (10:ℕ) (s.reverse.take k).reverse)
    (Nat.ofDigits (10:ℕ) (s.take k)) (Nat.ofDigits (10:ℕ) (s.reverse.take k)) (by positivity) exactProd
    one.2.1 one.2.2 two.2.1 two.2.2 one.1 two.1
  exact ⟨test.1, Nat.dvd_of_mod_eq_zero test.2.2⟩

open Finset

/-- The indicated values of a six-digit block fix its width-preserving reversal. -/
lemma reversed_block_values (xs : List ℕ) (hlen : xs.length = 6)
    (hsmall : ∀ d ∈ xs, d < 10) :
    (Nat.ofDigits 10 xs = 0 → xs = [0,0,0,0,0,0]) ∧
    (Nat.ofDigits 10 xs = 777000 → xs = [0,0,0,7,7,7]) ∧
    (Nat.ofDigits 10 xs = 858000 → xs = [0,0,0,8,5,8]) := by
  constructor
  · intro hz
    exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
  · constructor
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz


lemma leading_unit (w : List ℕ) (small : ∀ d ∈ w,d<10) (h : 0<w.length) :
    Nat.ofDigits 10 w % 10 = Nat.ofDigits 10 w.reverse / 10^(w.length-1) := by
  have z := ends w small 1 (by omega)
  dsimp only at z
  have q := Nat.div_eq_of_lt_le z.2.1 z.2.2
  rw [q]
  cases w with
  | nil => simp at h
  | cons a t =>
    have aa := small a (by simp)
    simp [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt aa]


end OMA.R_oeis_a401895_R1_H3_R1_H1_R1

open Finset

private lemma geom_sum_rev (n : ℕ) :
    (999999 : ℤ) * ∑ i ∈ range n, (1000000 : ℤ) ^ (n - 1 - i) = (1000000 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hshift : ∑ i ∈ range n, (1000000 : ℤ) ^ (n + 1 - 1 - i) =
        1000000 * ∑ i ∈ range n, (1000000 : ℤ) ^ (n - 1 - i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_succ]
    linear_combination 1000000 * ih

private lemma geom_sum_fwd (n : ℕ) :
    (999999 : ℤ) * ∑ i ∈ range n, (1000000 : ℤ) ^ i = (1000000 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linear_combination ih

private lemma comb_hf_bound (r : ℕ) (a b : ℕ → ℤ)
    (ha01 : ∀ i < r, a i = 0 ∨ a i = 1)
    (hb01 : ∀ i < r, b i = 0 ∨ b i = 1)
    (hones : ∀ k < r,
      (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k), a p.1 * b p.2) = 1)
    (hzero :
      (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r), a p.1 * b p.2) = 0) :
    let m := ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r + 1), a p.1 * b p.2
    m * (m - 1) ≤ 2 * (r : ℤ) := by
  intro m
  let S := (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r + 1 ∧ a p.1 = 1 ∧ b p.2 = 1)
  have hm_eq : m = (S.card : ℤ) := by
    dsimp only [m]
    rw [← sum_filter_of_ne (p := fun p : ℕ × ℕ => a p.1 = 1 ∧ b p.2 = 1)]
    · rw [filter_filter]
      have h1 : ∀ p ∈ S, a p.1 * b p.2 = 1 := by
        intro p hp
        simp only [S, mem_filter] at hp
        rw [hp.2.2.1, hp.2.2.2]; norm_num
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    · intro p hp hne
      simp only [mem_filter, mem_product, mem_range] at hp
      rcases ha01 p.1 hp.1.1 with ha0 | ha1 <;> rcases hb01 p.2 hp.1.2 with hb0 | hb1
      · simp [ha0] at hne
      · simp [ha0] at hne
      · simp [hb0] at hne
      · exact ⟨ha1, hb1⟩
  let T := (S ×ˢ S).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 < q.2.1)
  let T' := (S ×ˢ S).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 < q.1.1)
  let D := (S ×ˢ S).filter (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 = q.2.1)
  have hTT' : T'.card = T.card := by
    apply card_bij (fun q _ => (q.2, q.1))
    · intro q hq
      simp only [T', T, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q1 _ q2 _ heq
      cases q1; cases q2; simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2, heq.1⟩
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [T', T, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hDS : D.card = S.card := by
    apply card_bij (fun q _ => q.1)
    · intro q hq
      simp only [D, mem_filter, mem_product] at hq
      exact hq.1.1
    · intro q1 hq1 q2 hq2 heq
      simp only [D, S, mem_filter, mem_product] at hq1 hq2
      have h1 : q1.1 = q2.1 := heq
      have hfst : q1.1.1 = q2.1.1 := congrArg Prod.fst h1
      have h2 : q1.2 = q2.2 := Prod.ext (by omega) (by omega)
      exact Prod.ext h1 h2
    · intro p hp
      refine ⟨(p, p), ?_, rfl⟩
      simp only [D, mem_filter, mem_product]
      exact ⟨⟨hp, hp⟩, trivial⟩
  have hunion : T ∪ T' ∪ D = S ×ˢ S := by
    ext q
    simp only [T, T', D, mem_union, mem_filter, mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy q.1.1 q.2.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have hd1 : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [T, T', mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (T ∪ T') D := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [T, T', D, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hcard_eq : 2 * T.card + S.card = S.card * S.card := by
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hTT', hDS, card_product] at h
    omega
  have hnonneg : ∀ p ∈ range r ×ˢ range r, 0 ≤ a p.1 * b p.2 := by
    intro p hp
    simp only [mem_product, mem_range] at hp
    rcases ha01 p.1 hp.1 with h | h <;> rcases hb01 p.2 hp.2 with h' | h' <;> simp [h, h']
  have hT_le : T.card ≤ r := by
    rw [← card_range r]
    apply card_le_card_of_injOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.2.2)
    · intro q hq
      simp only [mem_coe, T, S, mem_filter, mem_product, mem_range] at hq ⊢
      have hle : q.1.1 + q.2.2 ≤ r := by omega
      by_contra hlt
      have heq : q.1.1 + q.2.2 = r := by omega
      have hmem : (q.1.1, q.2.2) ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r) := by
        simp only [mem_filter, mem_product, mem_range]
        exact ⟨⟨hq.1.1.1.1, hq.1.2.1.2⟩, heq⟩
      have h1 : a q.1.1 * b q.2.2 ≤
          ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r), a p.1 * b p.2 :=
        single_le_sum (fun p hp => hnonneg p (mem_filter.mp hp).1) hmem
      rw [hq.1.1.2.2.1, hq.1.2.2.2.2, hzero] at h1
      norm_num at h1
    · intro q1 hq1 q2 hq2 heq
      simp only [mem_coe, T, S, mem_filter, mem_product, mem_range] at hq1 hq2
      have heq' : q1.1.1 + q1.2.2 = q2.1.1 + q2.2.2 := heq
      have hk : q1.1.1 + q1.2.2 < r := by
        have hle : q1.1.1 + q1.2.2 ≤ r := by omega
        by_contra hlt
        have hr_eq : q1.1.1 + q1.2.2 = r := by omega
        have hmem : (q1.1.1, q1.2.2) ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r) := by
          simp only [mem_filter, mem_product, mem_range]
          exact ⟨⟨hq1.1.1.1.1, hq1.1.2.1.2⟩, hr_eq⟩
        have h1 : a q1.1.1 * b q1.2.2 ≤
            ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r), a p.1 * b p.2 :=
          single_le_sum (fun p hp => hnonneg p (mem_filter.mp hp).1) hmem
        rw [hq1.1.1.2.2.1, hq1.1.2.2.2.2, hzero] at h1
        norm_num at h1
      have hpair : (q1.1.1, q1.2.2) = (q2.1.1, q2.2.2) := by
        by_contra hne
        let F := (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = q1.1.1 + q1.2.2)
        have hm1 : (q1.1.1, q1.2.2) ∈ F := by
          simp only [F, mem_filter, mem_product, mem_range]
          exact ⟨⟨hq1.1.1.1.1, hq1.1.2.1.2⟩, trivial⟩
        have hm2 : (q2.1.1, q2.2.2) ∈ F := by
          simp only [F, mem_filter, mem_product, mem_range]
          exact ⟨⟨hq2.1.1.1.1, hq2.1.2.1.2⟩, heq'.symm⟩
        have hsub : ({(q1.1.1, q1.2.2), (q2.1.1, q2.2.2)} : Finset (ℕ × ℕ)) ⊆ F := by
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> assumption
        have hsum := sum_le_sum_of_subset_of_nonneg hsub
          (fun p hp _ => hnonneg p (mem_filter.mp hp).1)
        rw [sum_pair hne, hq1.1.1.2.2.1, hq1.1.2.2.2.2, hq2.1.1.2.2.1, hq2.1.2.2.2.2, hones _ hk] at hsum
        norm_num at hsum
      have ⟨hp1, hp2⟩ := Prod.mk.inj hpair
      exact Prod.ext (Prod.ext hp1 (by omega)) (Prod.ext (by omega) hp2)
  rw [hm_eq]
  have h1 : (2 : ℤ) * (T.card : ℤ) + (S.card : ℤ) = (S.card : ℤ) * (S.card : ℤ) := by
    exact_mod_cast hcard_eq
  have h2 : (T.card : ℤ) ≤ (r : ℤ) := by exact_mod_cast hT_le
  nlinarith

private lemma head_gt_2000 (xs ys : List ℕ) (k : ℕ)
    (hxlen : xs.length = 6) (hylen : ys.length = 6)
    (hxs : ∀ d ∈ xs, d < 10) (hys : ∀ d ∈ ys, d < 10)
    (hhead : (k, Nat.ofDigits 10 (xs.take k).reverse, Nat.ofDigits 10 (ys.take k).reverse) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ))) :
    2000 < 2574 * ((Nat.ofDigits (10 : ℕ) xs.reverse : ℕ) : ℤ) +
      2331 * ((Nat.ofDigits (10 : ℕ) ys.reverse : ℕ) : ℤ) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hxlen <;> try omega
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hylen <;> try omega
  have hx0 : x0 < 10 := hxs x0 (by simp)
  have hx1 : x1 < 10 := hxs x1 (by simp)
  have hx2 : x2 < 10 := hxs x2 (by simp)
  have hx3 : x3 < 10 := hxs x3 (by simp)
  have hx4 : x4 < 10 := hxs x4 (by simp)
  have hx5 : x5 < 10 := hxs x5 (by simp)
  have hy0 : y0 < 10 := hys y0 (by simp)
  have hy1 : y1 < 10 := hys y1 (by simp)
  have hy2 : y2 < 10 := hys y2 (by simp)
  have hy3 : y3 < 10 := hys y3 (by simp)
  have hy4 : y4 < 10 := hys y4 (by simp)
  have hy5 : y5 < 10 := hys y5 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hhead
  suffices hnat : 2000 < 2574 * Nat.ofDigits 10 [x0, x1, x2, x3, x4, x5].reverse +
      2331 * Nat.ofDigits 10 [y0, y1, y2, y3, y4, y5].reverse by
    exact_mod_cast hnat
  rcases hhead with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ |
    ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ <;>
    (simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega)

private lemma head_upper (xs ys : List ℕ) (k : ℕ)
    (hxlen : xs.length = 6) (hylen : ys.length = 6)
    (hxs : ∀ d ∈ xs, d < 10) (hys : ∀ d ∈ ys, d < 10)
    (hhead : (k, Nat.ofDigits 10 (xs.take k).reverse, Nat.ofDigits 10 (ys.take k).reverse) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)))
    (hcong : (1000000 : ℤ) ∣
      2574 * ((Nat.ofDigits (10 : ℕ) xs : ℕ) : ℤ) + 2331 * ((Nat.ofDigits (10 : ℕ) ys : ℕ) : ℤ) + 2) :
    2574 * (((Nat.ofDigits (10 : ℕ) xs.reverse : ℕ) : ℤ) + 1) +
      2331 * (((Nat.ofDigits (10 : ℕ) ys.reverse : ℕ) : ℤ) + 1) ≤ 1998153000 := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hxlen <;> try omega
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hylen <;> try omega
  have hx0 : x0 < 10 := hxs x0 (by simp)
  have hx1 : x1 < 10 := hxs x1 (by simp)
  have hx2 : x2 < 10 := hxs x2 (by simp)
  have hx3 : x3 < 10 := hxs x3 (by simp)
  have hx4 : x4 < 10 := hxs x4 (by simp)
  have hx5 : x5 < 10 := hxs x5 (by simp)
  have hy0 : y0 < 10 := hys y0 (by simp)
  have hy1 : y1 < 10 := hys y1 (by simp)
  have hy2 : y2 < 10 := hys y2 (by simp)
  have hy3 : y3 < 10 := hys y3 (by simp)
  have hy4 : y4 < 10 := hys y4 (by simp)
  have hy5 : y5 < 10 := hys y5 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hhead
  suffices hnat : 2574 * (Nat.ofDigits (10 : ℕ) [x0, x1, x2, x3, x4, x5].reverse + 1) +
      2331 * (Nat.ofDigits (10 : ℕ) [y0, y1, y2, y3, y4, y5].reverse + 1) ≤ 1998153000 by
    exact_mod_cast hnat
  clear hxs hys hxlen hylen
  rcases hhead with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ |
    ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩
  · clear hcong; simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega
  · clear hcong; simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega
  · clear hcong; simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega
  · clear hcong; simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega
  · clear hcong; simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy ⊢; omega
  · simp only [List.take, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      Nat.ofDigits, Nat.cast_id] at hx hy hcong ⊢
    have hx012 : x0 = 7 ∧ x1 = 7 ∧ x2 = 1 := by clear hcong; omega
    have hy012 : y0 = 0 ∧ y1 = 0 ∧ y2 = 4 := by clear hcong; omega
    rcases hx012 with ⟨rfl, rfl, rfl⟩
    rcases hy012 with ⟨rfl, rfl, rfl⟩
    obtain ⟨q, hq⟩ := hcong
    push_cast at hq
    have h10 : ∃ t : ℤ, (4 * (x3 : ℤ) + (y3 : ℤ) + 8) = 10 * t :=
      ⟨100 * q - 257 * (x3 : ℤ) - 2574 * (x4 : ℤ) - 25740 * (x5 : ℤ) -
        233 * (y3 : ℤ) - 2331 * (y4 : ℤ) - 23310 * (y5 : ℤ) - 138, by linarith⟩
    obtain ⟨t, ht⟩ := h10
    clear hq
    interval_cases x3 <;> omega

private lemma prod_upper_bound (r : ℕ) (hr : 0 < r) (a b : ℕ → ℤ) (u v X Y : ℤ)
    (ha01 : ∀ i < r, a i = 0 ∨ a i = 1)
    (hb01 : ∀ i < r, b i = 0 ∨ b i = 1)
    (hones : ∀ k < r,
      (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k), a p.1 * b p.2) = 1)
    (hzero :
      (∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r), a p.1 * b p.2) = 0)
    (hu : u = 777000 * ∑ i ∈ range r, a i * (1000000 : ℤ) ^ (r - 1 - i))
    (hv : v = 858000 * ∑ i ∈ range r, b i * (1000000 : ℤ) ^ (r - 1 - i))
    (hX0 : 0 ≤ X) (hX1 : X < 1000000) (hY0 : 0 ≤ Y) (hY1 : Y < 1000000) :
    let B : ℤ := 1000000
    let m := ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = r + 1), a p.1 * b p.2
    3 * (B * u + X + 1) * (B * v + Y + 1) ≤
      2 * B ^ (2 * r + 2) - 2 * B ^ (r + 2) +
        (1000 * (2574 * (X + 1) + 2331 * (Y + 1)) + 2 * (B - 1) * m + 2 * (r : ℤ) + 12810000) * B ^ r := by
  intro B m
  let hf (k : ℕ) : ℤ :=
    ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k), a p.1 * b p.2
  have hBpos : (0 : ℤ) < B := by norm_num [B]
  have hpow_pos (n : ℕ) : (0 : ℤ) < B ^ n := by positivity
  have hconv : B ^ 2 * (∑ i ∈ range r, a i * B ^ (r - 1 - i)) *
      (∑ j ∈ range r, b j * B ^ (r - 1 - j)) =
      ∑ k ∈ range (2 * r), hf k * B ^ (2 * r - k) := by
    have hfiber := sum_fiberwise_of_maps_to
      (s := range r ×ˢ range r) (t := range (2 * r))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (by intro p hp; simp only [mem_product, mem_range] at hp ⊢; omega)
      (fun p : ℕ × ℕ => a p.1 * b p.2 * B ^ (2 * r - (p.1 + p.2)))
    symm
    calc
      _ = ∑ k ∈ range (2 * r), ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k),
            a p.1 * b p.2 * B ^ (2 * r - (p.1 + p.2)) := by
        apply sum_congr rfl
        intro k _
        dsimp only [hf]
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ range r ×ˢ range r, a p.1 * b p.2 * B ^ (2 * r - (p.1 + p.2)) := hfiber
      _ = ∑ p ∈ range r ×ˢ range r, B ^ 2 * ((a p.1 * B ^ (r - 1 - p.1)) * (b p.2 * B ^ (r - 1 - p.2))) := by
        apply sum_congr rfl
        intro p hp
        simp only [mem_product, mem_range] at hp
        have hexp : 2 + (r - 1 - p.1) + (r - 1 - p.2) = 2 * r - (p.1 + p.2) := by omega
        calc
          a p.1 * b p.2 * B ^ (2 * r - (p.1 + p.2))
            = a p.1 * b p.2 * B ^ (2 + (r - 1 - p.1) + (r - 1 - p.2)) := by rw [hexp]
          _ = B ^ 2 * ((a p.1 * B ^ (r - 1 - p.1)) * (b p.2 * B ^ (r - 1 - p.2))) := by
            rw [pow_add, pow_add]; ring
      _ = B ^ 2 * (∑ i ∈ range r, a i * B ^ (r - 1 - i)) *
            (∑ j ∈ range r, b j * B ^ (r - 1 - j)) := by
        rw [← mul_sum, sum_product]
        dsimp only
        rw [← sum_mul_sum]; ring
  have huv_eq : 3 * B ^ 2 * u * v =
      2 * (B - 1) * B * ∑ k ∈ range (2 * r), hf k * B ^ (2 * r - k) := by
    rw [← hconv, hu, hv]
    dsimp only [B]
    ring
  have hlow : ∑ k ∈ range r, hf k * B ^ (2 * r - k) =
      B ^ (r + 1) * ∑ k ∈ range r, B ^ (r - 1 - k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkr := mem_range.mp hk
    dsimp only [hf]
    rw [hones k hkr, one_mul, ← pow_add]
    congr 1; omega
  have hlow_val : 2 * (B - 1) * B * ∑ k ∈ range r, hf k * B ^ (2 * r - k) =
      2 * B ^ (2 * r + 2) - 2 * B ^ (r + 2) := by
    rw [hlow]
    have hg := geom_sum_rev r
    have hB1 : B - 1 = 999999 := by norm_num [B]
    have h1 : (B - 1) * ∑ k ∈ range r, B ^ (r - 1 - k) = B ^ r - 1 := by
      simpa only [hB1, B] using hg
    have hpow1 : B * B ^ (r + 1) * B ^ r = B ^ (2 * r + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hpow2 : B * B ^ (r + 1) = B ^ (r + 2) := by
      rw [← pow_succ']
    calc
      2 * (B - 1) * B * (B ^ (r + 1) * ∑ k ∈ range r, B ^ (r - 1 - k))
        = 2 * (B * B ^ (r + 1)) * ((B - 1) * ∑ k ∈ range r, B ^ (r - 1 - k)) := by ring
      _ = 2 * (B * B ^ (r + 1)) * (B ^ r - 1) := by rw [h1]
      _ = 2 * (B * B ^ (r + 1) * B ^ r) - 2 * (B * B ^ (r + 1)) := by ring
      _ = 2 * B ^ (2 * r + 2) - 2 * B ^ (r + 2) := by rw [hpow1, hpow2]
  have hhf_le (k : ℕ) : hf k ≤ (r : ℤ) := by
    dsimp only [hf]
    have hle1 : ∀ p ∈ (range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k),
        a p.1 * b p.2 ≤ 1 := by
      intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      rcases ha01 p.1 hp.1.1 with h | h <;> rcases hb01 p.2 hp.1.2 with h' | h' <;> simp [h, h']
    have hsum1 := sum_le_sum hle1
    rw [sum_const, nsmul_eq_mul, mul_one] at hsum1
    have hcard : ((range r ×ˢ range r).filter (fun p : ℕ × ℕ => p.1 + p.2 = k)).card ≤ (range r).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp; simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢; exact hp.1.1
      · intro p1 hp1 p2 hp2 hfst
        simp only [mem_coe, mem_filter] at hp1 hp2
        exact Prod.ext hfst (by omega)
    rw [card_range] at hcard
    exact hsum1.trans (by exact_mod_cast hcard)
  have hhf_zero : hf r = 0 := hzero
  have huv_bound : 3 * B ^ 2 * u * v ≤
      2 * B ^ (2 * r + 2) - 2 * B ^ (r + 2) + 2 * (B - 1) * m * B ^ r + 2 * (r : ℤ) * B ^ r := by
    rw [huv_eq]
    by_cases hr1 : r = 1
    · subst hr1
      have hm0 : m = 0 := by
        dsimp only [m]
        have hemp : (range 1 ×ˢ range 1).filter (fun p : ℕ × ℕ => p.1 + p.2 = 2) = ∅ := by
          ext p; simp only [mem_filter, mem_product, mem_range, notMem_empty, iff_false]; omega
        rw [hemp, sum_empty]
      have hsplit : ∑ k ∈ range 2, hf k * B ^ (2 - k) =
          (∑ k ∈ range 1, hf k * B ^ (2 - k)) + hf 1 * B ^ 1 := by
        rw [sum_range_succ]
      rw [show 2 * 1 = 2 by omega, hsplit, hhf_zero, zero_mul, add_zero]
      have hlow1 := hlow_val
      simp only [show 2 * 1 = 2 by omega] at hlow1
      rw [hlow1, hm0]
      nlinarith [hpow_pos 1]
    · have hr2 : 2 ≤ r := by omega
      have hsplit1 : range (2 * r) = range r ∪ Ico r (2 * r) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj1 : Disjoint (range r) (Ico r (2 * r)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
      have hsplit2 : Ico r (2 * r) = insert r (insert (r + 1) (Ico (r + 2) (2 * r))) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hr_not : r ∉ insert (r + 1) (Ico (r + 2) (2 * r)) := by
        simp only [mem_insert, mem_Ico]; omega
      have hr1_not : r + 1 ∉ Ico (r + 2) (2 * r) := by
        simp only [mem_Ico]; omega
      rw [hsplit1, sum_union hdisj1, hsplit2, sum_insert hr_not, sum_insert hr1_not]
      rw [hhf_zero, zero_mul, zero_add]
      have htail : 2 * (B - 1) * B * ∑ k ∈ Ico (r + 2) (2 * r), hf k * B ^ (2 * r - k) ≤
          2 * (r : ℤ) * B ^ r := by
        have hstep1 : ∑ k ∈ Ico (r + 2) (2 * r), hf k * B ^ (2 * r - k) ≤
            (r : ℤ) * ∑ k ∈ Ico (r + 2) (2 * r), B ^ (2 * r - k) := by
          rw [mul_sum]
          apply sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_right (hhf_le k) (hpow_pos _).le
        have hstep2 : ∑ k ∈ Ico (r + 2) (2 * r), B ^ (2 * r - k) ≤
            ∑ j ∈ range (r - 1), B ^ j := by
          have hinj : ∑ k ∈ Ico (r + 2) (2 * r), B ^ (2 * r - k) =
              ∑ j ∈ (Ico (r + 2) (2 * r)).image (fun k => 2 * r - k), B ^ j := by
            symm
            apply sum_image
            intro k1 hk1 k2 hk2 heq
            simp only [mem_coe, mem_Ico] at hk1 hk2
            dsimp only at heq
            omega
          rw [hinj]
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [mem_image, mem_Ico] at hj
            obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hj
            simp only [mem_range]; omega
          · intro j _ _; exact (hpow_pos j).le
        have hg := geom_sum_fwd (r - 1)
        have hB1 : B - 1 = 999999 := by norm_num [B]
        have hg' : (B - 1) * ∑ j ∈ range (r - 1), B ^ j = B ^ (r - 1) - 1 := by
          simpa only [hB1, B] using hg
        have hpowr : B * B ^ (r - 1) = B ^ r := by
          rw [← pow_succ']; congr 1; omega
        have hcoeff : (0 : ℤ) ≤ 2 * (B - 1) * B := by norm_num [B]
        calc
          2 * (B - 1) * B * ∑ k ∈ Ico (r + 2) (2 * r), hf k * B ^ (2 * r - k)
            ≤ 2 * (B - 1) * B * ((r : ℤ) * ∑ k ∈ Ico (r + 2) (2 * r), B ^ (2 * r - k)) :=
              mul_le_mul_of_nonneg_left hstep1 hcoeff
          _ ≤ 2 * (B - 1) * B * ((r : ℤ) * ∑ j ∈ range (r - 1), B ^ j) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hstep2 (by positivity)) hcoeff
          _ = 2 * (r : ℤ) * B * ((B - 1) * ∑ j ∈ range (r - 1), B ^ j) := by ring
          _ = 2 * (r : ℤ) * B * (B ^ (r - 1) - 1) := by rw [hg']
          _ ≤ 2 * (r : ℤ) * (B * B ^ (r - 1)) := by
              nlinarith [show (0 : ℤ) ≤ 2 * (r : ℤ) * B by positivity]
          _ = 2 * (r : ℤ) * B ^ r := by rw [hpowr]
      have hm_term : 2 * (B - 1) * B * (hf (r + 1) * B ^ (2 * r - (r + 1))) =
          2 * (B - 1) * m * B ^ r := by
        have hpowr : B * B ^ (2 * r - (r + 1)) = B ^ r := by
          rw [← pow_succ']; congr 1; omega
        calc
          2 * (B - 1) * B * (hf (r + 1) * B ^ (2 * r - (r + 1)))
            = 2 * (B - 1) * m * (B * B ^ (2 * r - (r + 1))) := by dsimp only [hf, m]; ring
          _ = 2 * (B - 1) * m * B ^ r := by rw [hpowr]
      rw [mul_add, mul_add, hlow_val, hm_term]
      linarith
  have hsum_le (c : ℕ → ℤ) (hc : ∀ i < r, c i = 0 ∨ c i = 1) :
      (∑ i ∈ range r, c i * B ^ (r - 1 - i)) * B ≤ B ^ r + 2 * B ^ (r - 1) := by
    have h1 : ∑ i ∈ range r, c i * B ^ (r - 1 - i) ≤ ∑ i ∈ range r, B ^ (r - 1 - i) := by
      apply sum_le_sum
      intro i hi
      rcases hc i (mem_range.mp hi) with h0 | h1
      · rw [h0, zero_mul]; exact (hpow_pos _).le
      · rw [h1, one_mul]
    have hg := geom_sum_rev r
    have hB1 : B - 1 = 999999 := by norm_num [B]
    have hg' : (B - 1) * ∑ i ∈ range r, B ^ (r - 1 - i) = B ^ r - 1 := by
      simpa only [hB1, B] using hg
    have hpowr : B * B ^ (r - 1) = B ^ r := by rw [← pow_succ']; congr 1; omega
    have h2 : (∑ i ∈ range r, B ^ (r - 1 - i)) * B ≤ B ^ r + 2 * B ^ (r - 1) := by
      nlinarith [hg', hpowr, hpow_pos (r - 1), show B = 1000000 by rfl]
    nlinarith [h1, hBpos]
  have huB : u * B ≤ 777000 * (B ^ r + 2 * B ^ (r - 1)) := by
    rw [hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum_le a ha01) (by norm_num)
  have hvB : v * B ≤ 858000 * (B ^ r + 2 * B ^ (r - 1)) := by
    rw [hv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum_le b hb01) (by norm_num)
  have hpowr : B * B ^ (r - 1) = B ^ r := by rw [← pow_succ']; congr 1; omega
  have hlin : 3 * B * (u * (Y + 1) + v * (X + 1)) ≤
      (1000 * (2574 * (X + 1) + 2331 * (Y + 1)) + 9810000) * B ^ r := by
    have h1 : 3 * (u * B) * (Y + 1) ≤ 3 * (777000 * (B ^ r + 2 * B ^ (r - 1))) * (Y + 1) := by
      have : 0 ≤ 3 * (Y + 1) := by linarith
      nlinarith [huB]
    have h2 : 3 * (v * B) * (X + 1) ≤ 3 * (858000 * (B ^ r + 2 * B ^ (r - 1))) * (X + 1) := by
      have : 0 ≤ 3 * (X + 1) := by linarith
      nlinarith [hvB]
    have h3 : (4662000 * (Y + 1) + 5148000 * (X + 1)) * B ^ (r - 1) ≤ 9810000 * B ^ r := by
      have hxy : 4662000 * (Y + 1) + 5148000 * (X + 1) ≤ 9810000 * B := by
        dsimp only [B]; linarith
      calc
        (4662000 * (Y + 1) + 5148000 * (X + 1)) * B ^ (r - 1)
          ≤ (9810000 * B) * B ^ (r - 1) :=
            mul_le_mul_of_nonneg_right hxy (hpow_pos _).le
        _ = 9810000 * (B * B ^ (r - 1)) := by ring
        _ = 9810000 * B ^ r := by rw [hpowr]
    linarith
  have hconst : 3 * (X + 1) * (Y + 1) ≤ 3000000 * B ^ r := by
    have hge1 : (1 : ℤ) ≤ B ^ (r - 1) := one_le_pow₀ (by norm_num [B])
    have hBr : B ≤ B ^ r := by nlinarith [hpowr, hBpos]
    have hxy : (X + 1) * (Y + 1) ≤ B * B := by nlinarith
    nlinarith [show B = 1000000 by rfl]
  have hexp : 3 * (B * u + X + 1) * (B * v + Y + 1) =
      3 * B ^ 2 * u * v + 3 * B * (u * (Y + 1) + v * (X + 1)) + 3 * (X + 1) * (Y + 1) := by ring
  rw [hexp]
  linarith

theorem OMA.solution : OMA.R_oeis_a401895_R1_H3_R1_H1_R1.H1 := by
  intro s r k small rp room hl _ hlen_lt seed prev head prod
  let x := fun i => ((s.drop (6 * i)).take 6).reverse
  let y := fun i => ((s.reverse.drop (6 * i)).take 6).reverse
  let a : ℕ → ℤ := fun i => if Nat.ofDigits 10 (x i) = 777000 then 1 else 0
  let b : ℕ → ℤ := fun i => if Nat.ofDigits 10 (y i) = 858000 then 1 else 0
  let hf (n : ℕ) (t : ℕ) : ℤ :=
    ∑ p ∈ (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 + p.2 = t), a p.1 * b p.2
  have hlen_block (i : ℕ) (hi : i ≤ r) : (x i).length = 6 ∧ (y i).length = 6 := by
    simp only [x, y, List.length_reverse, List.length_take, List.length_drop]
    omega
  have hsmall_block (i : ℕ) : (∀ d ∈ x i, d < 10) ∧ (∀ d ∈ y i, d < 10) := by
    constructor
    · intro d hd
      exact small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  have ha01 (i : ℕ) : a i = 0 ∨ a i = 1 := by
    dsimp only [a]; split_ifs <;> simp
  have hb01 (i : ℕ) : b i = 0 ∨ b i = 1 := by
    dsimp only [b]; split_ifs <;> simp
  have hx_val (i : ℕ) (hi : i < r) :
      ((Nat.ofDigits 10 (x i) : ℕ) : ℤ) = 777000 * a i ∧
      ((Nat.ofDigits 10 (x i).reverse : ℕ) : ℤ) = 777 * a i := by
    obtain ⟨h0, h7, _⟩ := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.reversed_block_values
      (x i) (hlen_block i (by omega)).1 (hsmall_block i).1
    rcases (prev i hi).1 with hx0 | hx7
    · have ha0 : a i = 0 := by dsimp only [a, x]; rw [hx0]; decide
      rw [ha0]; simp only [mul_zero]
      have hrev : Nat.ofDigits 10 (x i).reverse = 0 := by rw [h0 hx0]; decide
      exact ⟨by exact_mod_cast hx0, by exact_mod_cast hrev⟩
    · have ha1 : a i = 1 := by dsimp only [a, x]; rw [hx7]; decide
      rw [ha1]; simp only [mul_one]
      have hrev : Nat.ofDigits 10 (x i).reverse = 777 := by rw [h7 hx7]; decide
      exact ⟨by exact_mod_cast hx7, by exact_mod_cast hrev⟩
  have hy_val (i : ℕ) (hi : i < r) :
      ((Nat.ofDigits 10 (y i) : ℕ) : ℤ) = 858000 * b i ∧
      ((Nat.ofDigits 10 (y i).reverse : ℕ) : ℤ) = 858 * b i := by
    obtain ⟨h0, _, h8⟩ := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.reversed_block_values
      (y i) (hlen_block i (by omega)).2 (hsmall_block i).2
    rcases (prev i hi).2 with hy0 | hy8
    · have hb0 : b i = 0 := by dsimp only [b, y]; rw [hy0]; decide
      rw [hb0]; simp only [mul_zero]
      have hrev : Nat.ofDigits 10 (y i).reverse = 0 := by rw [h0 hy0]; decide
      exact ⟨by exact_mod_cast hy0, by exact_mod_cast hrev⟩
    · have hb1 : b i = 1 := by dsimp only [b, y]; rw [hy8]; decide
      rw [hb1]; simp only [mul_one]
      have hrev : Nat.ofDigits 10 (y i).reverse = 858 := by rw [h8 hy8]; decide
      exact ⟨by exact_mod_cast hy8, by exact_mod_cast hrev⟩
  have hden : (10 : ℕ) ^ (s.length - 1) = 10 ^ (s.length - 18) * 10 ^ 17 := by
    rw [← pow_add]; congr 1; omega
  have hu_lead := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.leading_unit s small (by omega)
  have hv_lead := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.leading_unit s.reverse
    (fun d hd => small d (List.mem_reverse.mp hd)) (by simpa using (show 0 < s.length by omega))
  simp only [List.length_reverse, List.reverse_reverse] at hv_lead
  rw [hden, ← Nat.div_div_eq_div_mul] at hu_lead hv_lead
  have hendpts : Nat.ofDigits 10 s % 10 = 7 ∧ Nat.ofDigits 10 s.reverse % 10 = 8 := by
    have hs := seed
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx] at hu_lead <;> rw [hy] at hv_lead <;>
      exact ⟨hu_lead, hv_lead⟩
  obtain ⟨hfirstX, hfirstY⟩ := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.first_blocks
    s (by omega) small hendpts.1 hendpts.2 prod
  have ha0 : a 0 = 1 := by
    dsimp only [a, x]; simp only [Nat.mul_zero, List.drop_zero, hfirstX]; decide
  have hb0 : b 0 = 1 := by
    dsimp only [b, y]; simp only [Nat.mul_zero, List.drop_zero, hfirstY]; decide
  have hpow_eq (n : ℕ) : (1000000 : ℤ) ^ n = (10 : ℤ) ^ (6 * n) := by rw [pow_mul]; norm_num
  have hback_step (j : ℕ) (hj : j ≤ r) :
      (1000000 : ℤ) ^ (j + 1) ∣
        3 * (777 * (∑ i ∈ range j, a i * (1000000 : ℤ) ^ i) +
            (1000000 : ℤ) ^ j * ((Nat.ofDigits 10 (x j).reverse : ℕ) : ℤ)) *
          (858 * (∑ i ∈ range j, b i * (1000000 : ℤ) ^ i) +
            (1000000 : ℤ) ^ j * ((Nat.ofDigits 10 (y j).reverse : ℕ) : ℤ)) + 2 := by
    have hpc := (OMA.R_oeis_a401895_R1_H3_R1_H1_R1.prefix_constraints s small prod (j + 1) (by omega)).2
    have hpcZ : (1000000 : ℤ) ^ (j + 1) ∣
        3 * ((Nat.ofDigits 10 (s.take (6 * (j + 1))) : ℕ) : ℤ) *
          ((Nat.ofDigits 10 (s.reverse.take (6 * (j + 1))) : ℕ) : ℤ) + 2 := by
      rw [hpow_eq]; exact_mod_cast hpc
    rw [← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.low_fold s (j + 1) (by omega),
      ← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.low_fold s.reverse (j + 1) (by simp; omega)] at hpcZ
    rw [sum_range_succ, sum_range_succ] at hpcZ
    have hsx : ∑ i ∈ range j, ((Nat.ofDigits 10 ((s.drop (6 * i)).take 6) : ℕ) : ℤ) * (1000000 : ℤ) ^ i =
        777 * ∑ i ∈ range j, a i * (1000000 : ℤ) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < r := by have := mem_range.mp hi; omega
      have hrev := (hx_val i hlt).2
      simp only [x, List.reverse_reverse] at hrev
      rw [hrev]; ring
    have hsy : ∑ i ∈ range j, ((Nat.ofDigits 10 ((s.reverse.drop (6 * i)).take 6) : ℕ) : ℤ) * (1000000 : ℤ) ^ i =
        858 * ∑ i ∈ range j, b i * (1000000 : ℤ) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < r := by have := mem_range.mp hi; omega
      have hrev := (hy_val i hlt).2
      simp only [y, List.reverse_reverse] at hrev
      rw [hrev]; ring
    rw [hsx, hsy] at hpcZ
    simpa only [x, y, List.reverse_reverse, mul_comm ((1000000 : ℤ) ^ j)] using hpcZ
  have hfront_step (j : ℕ) (hj : j ≤ r) :
      3 * (1000000 * (777000 * ∑ i ∈ range j, a i * (1000000 : ℤ) ^ (j - 1 - i)) +
          ((Nat.ofDigits 10 (x j) : ℕ) : ℤ)) *
        (1000000 * (858000 * ∑ i ∈ range j, b i * (1000000 : ℤ) ^ (j - 1 - i)) +
          ((Nat.ofDigits 10 (y j) : ℕ) : ℤ)) <
        2 * (1000000 * (1000000 : ℤ) ^ j) ^ 2 := by
    have hpc := (OMA.R_oeis_a401895_R1_H3_R1_H1_R1.prefix_constraints s small prod (j + 1) (by omega)).1
    have hpcZ : 3 * ((Nat.ofDigits 10 (s.take (6 * (j + 1))).reverse : ℕ) : ℤ) *
        ((Nat.ofDigits 10 (s.reverse.take (6 * (j + 1))).reverse : ℕ) : ℤ) <
        2 * ((1000000 : ℤ) ^ (j + 1)) ^ 2 := by
      rw [hpow_eq]; exact_mod_cast hpc
    rw [← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.high_fold s (j + 1) (by omega),
      ← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.high_fold s.reverse (j + 1) (by simp; omega)] at hpcZ
    rw [sum_range_succ, sum_range_succ] at hpcZ
    have hsx : ∑ i ∈ range j, ((Nat.ofDigits 10 (((s.drop (6 * i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000 : ℤ) ^ (j + 1 - 1 - i) =
        1000000 * (777000 * ∑ i ∈ range j, a i * (1000000 : ℤ) ^ (j - 1 - i)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < j := mem_range.mp hi
      have hval := (hx_val i (by omega)).1
      dsimp only [x] at hval
      rw [hval, show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ]
      ring
    have hsy : ∑ i ∈ range j, ((Nat.ofDigits 10 (((s.reverse.drop (6 * i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000 : ℤ) ^ (j + 1 - 1 - i) =
        1000000 * (858000 * ∑ i ∈ range j, b i * (1000000 : ℤ) ^ (j - 1 - i)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < j := mem_range.mp hi
      have hval := (hy_val i (by omega)).1
      dsimp only [y] at hval
      rw [hval, show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [hsx, hsy] at hpcZ
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hpcZ
    rw [pow_succ' (1000000 : ℤ) j] at hpcZ
    exact hpcZ
  have hloU (j : ℕ) (hj : 0 < j) :
      777 * (1000000 : ℤ) ^ j ≤
        1000 * (777000 * ∑ i ∈ range j, a i * (1000000 : ℤ) ^ (j - 1 - i)) := by
    have h0 : a 0 * (1000000 : ℤ) ^ (j - 1 - 0) ≤
        ∑ i ∈ range j, a i * (1000000 : ℤ) ^ (j - 1 - i) :=
      single_le_sum (f := fun i => a i * (1000000 : ℤ) ^ (j - 1 - i))
        (fun i _ => by rcases ha01 i with h | h <;> rw [h] <;> positivity)
        (mem_range.mpr hj)
    rw [ha0, one_mul, Nat.sub_zero] at h0
    have hpow : (1000000 : ℤ) ^ j = 1000000 * (1000000 : ℤ) ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]; linarith
  have hloV (j : ℕ) (hj : 0 < j) :
      858 * (1000000 : ℤ) ^ j ≤
        1000 * (858000 * ∑ i ∈ range j, b i * (1000000 : ℤ) ^ (j - 1 - i)) := by
    have h0 : b 0 * (1000000 : ℤ) ^ (j - 1 - 0) ≤
        ∑ i ∈ range j, b i * (1000000 : ℤ) ^ (j - 1 - i) :=
      single_le_sum (f := fun i => b i * (1000000 : ℤ) ^ (j - 1 - i))
        (fun i _ => by rcases hb01 i with h | h <;> rw [h] <;> positivity)
        (mem_range.mpr hj)
    rw [hb0, one_mul, Nat.sub_zero] at h0
    have hpow : (1000000 : ℤ) ^ j = 1000000 * (1000000 : ℤ) ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]; linarith
  have hones_ind : ∀ j, 1 ≤ j → j ≤ r → ∀ t < j, hf j t = 1 := by
    intro j hj1 hjr
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        have hf0 : (range 1 ×ˢ range 1).filter (fun p : ℕ × ℕ => p.1 + p.2 = 0) = {(0, 0)} := by
          ext p; simp only [mem_filter, mem_product, mem_range, mem_singleton, Prod.ext_iff]; omega
        dsimp only [hf]; rw [hf0, sum_singleton, ha0, hb0]; norm_num
      · have ih' := ih (by omega) (by omega)
        have hback := hback_step j (by omega)
        have hfront := hfront_step j (by omega)
        have hxj := hx_val j (by omega)
        have hyj := hy_val j (by omega)
        have harith := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.arithmetic_port
          j a b ((Nat.ofDigits 10 (x j).reverse : ℕ) : ℤ) ((Nat.ofDigits 10 (y j).reverse : ℕ) : ℤ)
          ((Nat.ofDigits 10 (x j) : ℕ) : ℤ) ((Nat.ofDigits 10 (y j) : ℕ) : ℤ)
          (777000 * ∑ i ∈ range j, a i * (1000000 : ℤ) ^ (j - 1 - i))
          (858000 * ∑ i ∈ range j, b i * (1000000 : ℤ) ^ (j - 1 - i))
          (by omega) ha0 hb0
          (fun i _ => by rcases ha01 i with h | h <;> omega)
          (fun i _ => by rcases hb01 i with h | h <;> omega)
          ih' hback rfl rfl (by positivity) (by positivity)
          (hloU j (by omega)) (hloV j (by omega)) hfront
        obtain ⟨hH01, hcong, _, hnext⟩ := harith
        rw [hxj.2, hyj.2] at hcong
        have hsum1 : hf j j + a j + b j = 1 := by
          obtain ⟨q, hq⟩ := hcong
          dsimp only [hf]
          rcases hH01 with hH | hH <;> rcases ha01 j with ha | ha <;> rcases hb01 j with hb | hb <;>
            (rw [hH, ha, hb] at hq ⊢; omega)
        exact hnext hsum1
  have hones : ∀ t < r, hf r t = 1 := hones_ind r rp (le_refl r)
  have harith_r := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.arithmetic_port
    r a b ((Nat.ofDigits 10 (x r).reverse : ℕ) : ℤ) ((Nat.ofDigits 10 (y r).reverse : ℕ) : ℤ)
    ((Nat.ofDigits 10 (x r) : ℕ) : ℤ) ((Nat.ofDigits 10 (y r) : ℕ) : ℤ)
    (777000 * ∑ i ∈ range r, a i * (1000000 : ℤ) ^ (r - 1 - i))
    (858000 * ∑ i ∈ range r, b i * (1000000 : ℤ) ^ (r - 1 - i))
    rp ha0 hb0
    (fun i _ => by rcases ha01 i with h | h <;> omega)
    (fun i _ => by rcases hb01 i with h | h <;> omega)
    hones (hback_step r (le_refl r)) rfl rfl (by positivity) (by positivity)
    (hloU r rp) (hloV r rp) (hfront_step r (le_refl r))
  obtain ⟨hH01, hcong_r, hlin_r, _⟩ := harith_r
  have hX_gt : 2000 < 2574 * ((Nat.ofDigits (10 : ℕ) (x r) : ℕ) : ℤ) +
      2331 * ((Nat.ofDigits (10 : ℕ) (y r) : ℕ) : ℤ) :=
    head_gt_2000 ((s.drop (6 * r)).take 6) ((s.reverse.drop (6 * r)).take 6) k
      (by simp; omega) (by simp; omega)
      (fun d hd => small d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      head
  have hH0 : hf r r = 0 := by
    rcases hH01 with h0 | h1
    · exact h0
    · rw [h1] at hlin_r; simp only [one_ne_zero, ↓reduceIte] at hlin_r; linarith
  dsimp only [hf] at hH0
  rw [hH0] at hcong_r
  simp only [sub_zero, mul_one] at hcong_r
  have hlin_ub : 2574 * (((Nat.ofDigits (10 : ℕ) (x r) : ℕ) : ℤ) + 1) +
      2331 * (((Nat.ofDigits (10 : ℕ) (y r) : ℕ) : ℤ) + 1) ≤ 1998153000 :=
    head_upper ((s.drop (6 * r)).take 6) ((s.reverse.drop (6 * r)).take 6) k
      (by simp; omega) (by simp; omega)
      (fun d hd => small d (List.mem_of_mem_drop (List.mem_of_mem_take hd)))
      (fun d hd => small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take hd))))
      head (by simpa only [x, y, List.reverse_reverse] using hcong_r)
  have hlower_nat : 2 * (10 ^ (6 * (r + 1))) ^ 2 ≤
      3 * (Nat.ofDigits 10 (s.take (6 * (r + 1))).reverse + 1) *
        (Nat.ofDigits 10 (s.reverse.take (6 * (r + 1))).reverse + 1) := by
    let kk := 6 * (r + 1)
    let P := 10 ^ (s.length - kk)
    have one := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.ends s small kk room
    have two := OMA.R_oeis_a401895_R1_H3_R1_H1_R1.ends s.reverse
      (fun d hd => small d (List.mem_reverse.mp hd)) kk (by simpa using room)
    simp only [List.reverse_reverse, List.length_reverse] at two
    have exactProd : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * (10 ^ kk * P) ^ 2 := by
      rw [show 10 ^ kk * P = (10 : ℕ) ^ s.length by dsimp [P]; rw [← pow_add, Nat.add_sub_of_le room]]
      simpa only [← pow_mul, Nat.mul_comm s.length 2] using prod
    exact (OMA.R_oeis_a401895_R1_H3_R1_H1_R1.prefix_tests (10 ^ kk) P
      (Nat.ofDigits 10 s.reverse) (Nat.ofDigits 10 s)
      (Nat.ofDigits 10 (s.take kk).reverse) (Nat.ofDigits 10 (s.reverse.take kk).reverse)
      (Nat.ofDigits 10 (s.take kk)) (Nat.ofDigits 10 (s.reverse.take kk)) (by positivity) exactProd
      one.2.1 one.2.2 two.2.1 two.2.2 one.1 two.1).2.1
  let B : ℤ := 1000000
  let u : ℤ := 777000 * ∑ i ∈ range r, a i * B ^ (r - 1 - i)
  let v : ℤ := 858000 * ∑ i ∈ range r, b i * B ^ (r - 1 - i)
  let X : ℤ := ((Nat.ofDigits (10 : ℕ) (x r) : ℕ) : ℤ)
  let Y : ℤ := ((Nat.ofDigits (10 : ℕ) (y r) : ℕ) : ℤ)
  have hlower : 2 * B ^ (2 * r + 2) ≤ 3 * (B * u + X + 1) * (B * v + Y + 1) := by
    have hZ : 2 * ((1000000 : ℤ) ^ (r + 1)) ^ 2 ≤
        3 * (((Nat.ofDigits 10 (s.take (6 * (r + 1))).reverse : ℕ) : ℤ) + 1) *
          (((Nat.ofDigits 10 (s.reverse.take (6 * (r + 1))).reverse : ℕ) : ℤ) + 1) := by
      rw [hpow_eq]; exact_mod_cast hlower_nat
    rw [← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.high_fold s (r + 1) room,
      ← OMA.R_oeis_a401895_R1_H3_R1_H1_R1.high_fold s.reverse (r + 1) (by simpa using room)] at hZ
    rw [sum_range_succ, sum_range_succ] at hZ
    have hsx : ∑ i ∈ range r, ((Nat.ofDigits 10 (((s.drop (6 * i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000 : ℤ) ^ (r + 1 - 1 - i) = B * u := by
      dsimp only [B, u]; rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < r := mem_range.mp hi
      have hval := (hx_val i hlt).1
      dsimp only [x] at hval
      rw [hval, show r + 1 - 1 - i = (r - 1 - i) + 1 by omega, pow_succ]; ring
    have hsy : ∑ i ∈ range r, ((Nat.ofDigits 10 (((s.reverse.drop (6 * i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000 : ℤ) ^ (r + 1 - 1 - i) = B * v := by
      dsimp only [B, v]; rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlt : i < r := mem_range.mp hi
      have hval := (hy_val i hlt).1
      dsimp only [y] at hval
      rw [hval, show r + 1 - 1 - i = (r - 1 - i) + 1 by omega, pow_succ]; ring
    rw [hsx, hsy] at hZ
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hZ
    have hpow2 : ((1000000 : ℤ) ^ (r + 1)) ^ 2 = B ^ (2 * r + 2) := by
      dsimp only [B]; rw [← pow_mul]; congr 1; omega
    rw [hpow2] at hZ
    exact hZ
  have hX_lt : X < 1000000 := by
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := x r) (by decide) (hsmall_block r).1
    rw [(hlen_block r (le_refl r)).1] at h
    dsimp only [X]; omega
  have hY_lt : Y < 1000000 := by
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := y r) (by decide) (hsmall_block r).2
    rw [(hlen_block r (le_refl r)).2] at h
    dsimp only [Y]; omega
  have hupper := prod_upper_bound r rp a b u v X Y
    (fun i _ => ha01 i) (fun i _ => hb01 i) hones hH0 rfl rfl
    (by positivity) hX_lt (by positivity) hY_lt
  have hcomb : 2 * B ^ (r + 2) ≤
      (1000 * (2574 * (X + 1) + 2331 * (Y + 1)) + 2 * (B - 1) * hf r (r + 1) +
        2 * (r : ℤ) + 12810000) * B ^ r := by
    linarith [hlower, hupper]
  have hBpow : B ^ (r + 2) = B ^ 2 * B ^ r := by rw [pow_add]; ring
  rw [hBpow] at hcomb
  have hBr_pos : (0 : ℤ) < B ^ r := by positivity
  have hdiv : 2 * B ^ 2 ≤
      1000 * (2574 * (X + 1) + 2331 * (Y + 1)) + 2 * (B - 1) * hf r (r + 1) +
        2 * (r : ℤ) + 12810000 :=
    le_of_mul_le_mul_right (by linarith) hBr_pos
  have hr_ub : (r : ℤ) ≤ 340008 := by omega
  have hm_lb : 917 ≤ hf r (r + 1) := by
    dsimp only [B] at hdiv
    linarith [hlin_ub, hr_ub]
  have hcomb_ub := comb_hf_bound r a b (fun i _ => ha01 i) (fun i _ => hb01 i) hones hH0
  dsimp only [hf] at hm_lb
  nlinarith

#print axioms OMA.solution
