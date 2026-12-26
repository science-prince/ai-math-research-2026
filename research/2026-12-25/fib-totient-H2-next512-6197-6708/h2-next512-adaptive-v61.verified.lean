import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Fib.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.List.Perm
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Init.Data.Nat.Lcm
import Init.Data.Nat.Coprime

namespace WiderFibRankResidue

private abbrev QA (K : Type) [CommRing K] :=
  QuadraticAlgebra K (1 : K) (1 : K)

private def w0 (K : Type) [CommRing K] : QA K := ⟨0,1⟩

private instance qaZmodCharP (p : Nat) : CharP (QA (ZMod p)) p where
  cast_eq_zero_iff n := by
    change ((⟨↑n,0⟩ : QA (ZMod p)) = ⟨0,0⟩) ↔ p ∣ n
    simp [QuadraticAlgebra.ext_iff,ZMod.natCast_eq_zero_iff]

private theorem nat_frobenius (p : Nat) [Fact p.Prime] (n : Nat) :
    ((n : ZMod p)^p) = (n : ZMod p) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n ih => rw [Nat.cast_succ,add_pow_char (n:ZMod p) 1 p,ih,one_pow]

private theorem omega_fib_pair (K : Type) [CommRing K] (n : Nat) :
    (w0 K ^ (n + 1)) = ⟨(Nat.fib n : K), (Nat.fib (n+1) : K)⟩ := by
  induction n with
  | zero => simp [w0]
  | succ n ih =>
    change w0 K ^ ((n+1)+1) =
      ⟨(Nat.fib (n+1) : K), (Nat.fib (n+2) : K)⟩
    rw [pow_succ', ih]
    ext <;> simp [w0,Nat.fib_add_two,Nat.cast_add]

/-- Frobenius dichotomy for neighboring Fibonacci values at p-1 and p+1. -/
theorem fib_prime_neighbors (p : Nat) (hp : p.Prime) (hp5 : 5<p) :
    p∣Nat.fib (p-1) ∨ p∣Nat.fib (p+1) := by
  have : Fact p.Prime := ⟨hp⟩
  let C : ZMod p →+* QA (ZMod p) := algebraMap _ _
  let w : QA (ZMod p) := w0 (ZMod p)
  let δ : QA (ZMod p) := 2*w-1
  let χ : ZMod p := 5^(p/2)
  have hpodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have e : p=2*(p/2)+1 := by omega
  have hpSub : p-1+1=p := by omega
  have h2 : (2:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have hh := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have h5 : (5:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp he
    have hh := Nat.le_of_dvd (by decide : 0<5) hd
    omega
  have hmul : χ*χ=1 := by
    dsimp [χ]
    rw [← pow_add, show p/2+p/2=p-1 by omega]
    apply mul_right_cancel₀ h5
    rw [← pow_succ,hpSub,show (5:ZMod p)^p=5 from nat_frobenius p 5,one_mul]
  have hw2 : w^2=w+1 := by
    ext <;> simp [w,w0,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have hδsq : δ^2=C 5 := by
    calc
      δ^2 = 4*w^2-4*w+1 := by dsimp [δ];ring
      _ = C 5 := by rw [hw2];simp only [C,map_ofNat];ring
  have hδp : δ^p=C χ*δ := by
    calc
      δ^p = δ^(2*(p/2)+1) := congrArg (fun n=>δ^n) e
      _ = (δ^2)^(p/2)*δ := by rw [pow_succ,pow_mul]
      _ = C χ*δ := by dsimp [χ];rw [hδsq,map_pow]
  have h2p : ((2:QA (ZMod p))^p) = 2 := by
    have hh := congrArg C (nat_frobenius p 2)
    rw [map_pow,map_natCast] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hpower : (2:QA (ZMod p))*w^p=1+C χ*δ := by
    calc
      (2:QA (ZMod p))*w^p = (2*w)^p := by rw [mul_pow,h2p]
      _ = (1+δ)^p := by congr 1; dsimp [δ]; ring
      _ = 1+C χ*δ := by rw [add_pow_char (1:QA (ZMod p)) δ p,one_pow,hδp]
  have hwp : w^p = ⟨(Nat.fib (p-1):ZMod p),(Nat.fib p:ZMod p)⟩ := by
    calc
      w^p = w^(p-1+1) := congrArg (fun n=>w^n) hpSub.symm
      _ = _ := by dsimp [w]; rw [omega_fib_pair,hpSub]
  rw [hwp] at hpower
  have hleft : ((2 : QA (ZMod p)) * ⟨↑(Nat.fib (p-1)), ↑(Nat.fib p)⟩) =
      ⟨2*(Nat.fib (p-1):ZMod p),2*(Nat.fib p:ZMod p)⟩ := by
    ext <;> simp [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have hright : (1 : QA (ZMod p)) + C χ*δ = ⟨1-χ,2*χ⟩ := by
    ext <;> simp [C,δ,w,w0,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
  have hpair := hleft.symm.trans (hpower.trans hright)
  have hRe : (2:ZMod p)*(Nat.fib (p-1):ZMod p)=1-χ := congrArg QuadraticAlgebra.re hpair
  have hIm : (2:ZMod p)*(Nat.fib p:ZMod p)=2*χ := congrArg QuadraticAlgebra.im hpair
  rcases mul_self_eq_one_iff.mp hmul with hchi | hchi
  · left
    apply (ZMod.natCast_eq_zero_iff (Nat.fib (p-1)) p).mp
    have he : (2:ZMod p)*(Nat.fib (p-1):ZMod p)=0 := by rw [hRe,hchi,sub_self]
    exact (mul_eq_zero.mp he).resolve_left h2
  · right
    have hF : Nat.fib (p+1)=Nat.fib (p-1)+Nat.fib p := by
      have hh := @Nat.fib_add_two (p-1)
      simpa only [show p-1+2=p+1 by omega,hpSub] using hh
    apply (ZMod.natCast_eq_zero_iff (Nat.fib (p+1)) p).mp
    have he : (2:ZMod p)*(Nat.fib (p+1):ZMod p)=0 := by
      rw [hF,Nat.cast_add,mul_add,hRe,hIm,hchi]
      ring
    exact (mul_eq_zero.mp he).resolve_left h2

/-- A gcd witness covers every large prime divisor without constructing a least rank. -/
theorem fib_prime_divisor_index {m p : Nat} (hm : 0<m) (hp : p.Prime)
    (hp5 : 5<p) (h : p∣Nat.fib m) :
    ∃ r : Nat, 0<r ∧ r∣m ∧ p∣Nat.fib r ∧ (r∣p-1 ∨ r∣p+1) := by
  rcases fib_prime_neighbors p hp hp5 with hs | hs
  · refine ⟨m.gcd (p-1),Nat.gcd_pos_of_pos_left _ hm,Nat.gcd_dvd_left _ _,?_,Or.inl (Nat.gcd_dvd_right _ _)⟩
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h hs
  · refine ⟨m.gcd (p+1),Nat.gcd_pos_of_pos_left _ hm,Nat.gcd_dvd_left _ _,?_,Or.inr (Nat.gcd_dvd_right _ _)⟩
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h hs

end WiderFibRankResidue


namespace WiderFibRankResidue

/-- Prime divisors newly introduced by multiplying an index by an odd prime. -/
theorem fib_new_p_AP {k q p : Nat} (hk : 0<k) (hq : q.Prime) (hq7 : 7≤q) (hp : p.Prime)
    (hd : p∣Nat.fib (k*q)) (hnot : ¬p∣Nat.fib k) :
    ∃ j, 0<j ∧ (p=2*q*j+1 ∨ p=2*q*j-1) := by
  have smallImpossible (z : Nat) (hz : 0<z) (hzq : z<q) (hzp : p∣Nat.fib z) : False := by
    have hn : ¬q∣z := fun h => (Nat.not_le_of_gt hzq) (Nat.le_of_dvd hz h)
    have H := Nat.dvd_gcd hd hzp
    rw [← Nat.fib_gcd, Nat.Coprime.gcd_mul_right_cancel k (hq.coprime_iff_not_dvd.mpr hn)] at H
    exact hnot (Nat.dvd_trans H (Nat.fib_dvd _ _ (Nat.gcd_dvd_left k z)))
  have hp5 : 5<p := by
    by_contra ht
    have hcase : p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by have := hp.two_le;omega
    rcases hcase with h | h | h | h <;> subst p
    · exact smallImpossible 3 (by decide) (by omega) (by decide)
    · exact smallImpossible 4 (by decide) (by omega) (by decide)
    · exact (show ¬ Nat.Prime 4 by decide) hp
    · exact smallImpossible 5 (by decide) (by omega) (by decide)
  have po : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => (by omega : 2≠q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h))
  obtain ⟨r,hr0,hr,hrf,hs⟩ := fib_prime_divisor_index (Nat.mul_pos hk hq.pos) hp hp5 hd
  have hqr : q∣r := by
    by_contra hn
    have hnq := (hq.coprime_iff_not_dvd.mpr hn).symm
    have hkr : r∣k := hnq.dvd_of_dvd_mul_right hr
    exact hnot (Nat.dvd_trans hrf (Nat.fib_dvd _ _ hkr))
  rcases hs with h | h
  · have h2 : 2∣p-1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j,e⟩:= hc.mul_dvd_of_dvd_of_dvd h2 (hqr.trans h)
    have jpos : 0<j := by
      by_contra hz
      have z : j=0 := by omega
      simp [z] at e
      omega
    exact ⟨j,jpos,Or.inl (by omega)⟩
  · have h2 : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j,e⟩:= hc.mul_dvd_of_dvd_of_dvd h2 (hqr.trans h)
    have jpos : 0<j := by
      by_contra hz
      have z : j=0 := by omega
      simp [z] at e
    exact ⟨j,jpos,Or.inr (by omega)⟩

end WiderFibRankResidue



namespace WiderSmallDivisor

def addFactorPair (m d : Nat) : List Nat :=
  if d*d≤m ∧ m%d=0 then
    if m/d=d then [d] else [d,m/d]
  else []

def divs178 (m : Nat) : List Nat :=
  (List.range 178).flatMap (fun i=>addFactorPair m (i+1))

theorem addFactorPair_sound {m d q : Nat} (hd : 0<d) (hm : 0<m)
    (h : q∈addFactorPair m d) : 0<q ∧ q∣m := by
  unfold addFactorPair at h
  by_cases hc : d*d≤m ∧ m%d=0
  · rw [if_pos hc] at h
    have hdiv : d∣m := Nat.dvd_of_mod_eq_zero hc.2
    by_cases he : m/d=d
    · rw [if_pos he] at h
      have e : q=d := List.mem_singleton.mp h
      subst q;exact ⟨hd,hdiv⟩
    · rw [if_neg he] at h
      rcases List.mem_cons.mp h with e | got
      · subst q;exact ⟨hd,hdiv⟩
      · have eq : q=m/d := List.mem_singleton.mp got
        subst q
        have hmul : m/d*d=m := Nat.div_mul_cancel hdiv
        have hpos : 0 < m/d := Nat.pos_of_ne_zero (fun hzero => by
          rw [hzero,Nat.zero_mul] at hmul
          exact (Nat.ne_of_gt hm) hmul.symm)
        exact ⟨hpos,⟨d,hmul.symm⟩⟩
  · simp [hc] at h

theorem divs178_sound {m q : Nat} (hm : 0<m) (h : q∈divs178 m) : 0<q ∧ q∣m := by
  obtain ⟨i,_,hp⟩:=List.mem_flatMap.mp h
  exact addFactorPair_sound (Nat.succ_pos i) hm hp

private theorem pair_insert {m d : Nat} (hd : 0<d) (hu : d≤178)
    (hb : d*d≤m) (hdiv : d∣m) : d∈divs178 m ∧ m/d∈divs178 m := by
  have hs : d-1+1=d := Nat.sub_add_cancel (Nat.one_le_of_lt hd)
  have hi : d-1∈List.range 178 := List.mem_range.mpr (by omega)
  have htest : d*d≤m ∧ m%d=0 := ⟨hb,Nat.mod_eq_zero_of_dvd hdiv⟩
  by_cases he : m/d=d
  · constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨d-1,hi,?_⟩ <;>
      simp [hs,addFactorPair,htest,he]
  · constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨d-1,hi,?_⟩ <;>
      simp [hs,addFactorPair,htest,he]

private theorem little_of_square {m d : Nat} (hm : m<179*179) (hs : d*d≤m) : d≤178 := by
  have nh : ¬179≤d := by
    intro h
    exact (Nat.not_le_of_gt hm) (Nat.le_trans (Nat.mul_le_mul h h) hs)
  omega

theorem divs178_complete {m q : Nat} (hm : 0<m) (hcap : m<179*179)
    (hq : 0<q) (hdiv : q∣m) : q∈divs178 m := by
  by_cases hs : q*q≤m
  · exact (pair_insert hq (little_of_square hcap hs) hs hdiv).1
  · let d:=m/q
    have hmE : d*q=m := Nat.div_mul_cancel hdiv
    have DH : d∣m := ⟨q,hmE.symm⟩
    have dP : 0 < d := Nat.pos_of_ne_zero (fun ee => by
      rw [ee,Nat.zero_mul] at hmE
      exact (Nat.ne_of_gt hm) hmE.symm)
    have dlt : d<q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=q)
      rw [hmE]
      exact Nat.lt_of_not_ge hs
    have dS : d*d≤m := by
      rw [←hmE]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt dlt)
    have hqD : m/d=q := by
      calc
        m/d=(d*q)/d := congrArg (fun k:Nat=>k/d) hmE.symm
        _=q := Nat.mul_div_cancel_left q dP
    have H := (pair_insert dP (little_of_square hcap dS) dS DH).2
    rwa [hqD] at H

theorem divs178_spec {m q : Nat} (hm : 0<m) (hcap : m<179*179) :
    q∈divs178 m ↔ 0<q ∧ q∣m := by
  constructor
  · exact divs178_sound hm
  · rintro ⟨hp,hq⟩;exact divs178_complete hm hcap hp hq

def minimalCover (ds : List Nat) : List Nat :=
  ds.filter (fun r => !ds.any (fun q => decide (q<r ∧ q∣r)))

theorem minimalCover_sound {ds : List Nat} {q : Nat} (h : q∈minimalCover ds) :
    q∈ds := (List.mem_filter.mp h).1

theorem minimalCover_complete (ds : List Nat) (r : Nat) (h : r∈ds) :
    ∃ q∈minimalCover ds, q∣r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hh : ds.any (fun q => decide (q<r ∧ q∣r))=true
    · obtain ⟨z,hz,ht⟩:=List.any_eq_true.mp hh
      obtain ⟨hlt,hd⟩:=of_decide_eq_true ht
      obtain ⟨q,hq,hqd⟩:=ih z hlt hz
      exact ⟨q,hq,Nat.dvd_trans hqd hd⟩
    · refine ⟨r,List.mem_filter.mpr ⟨h,?_⟩,Nat.dvd_refl r⟩
      cases e : ds.any (fun q => decide (q<r ∧ q∣r)) with
      | false => rfl
      | true => exact (hh e).elim

end WiderSmallDivisor



namespace WiderRankAPCount

def before (a s x : Nat) : Nat := if a≤x then (x-a)/s+1 else 0

theorem before_spec {a s x j : Nat} (hs : 0<s) :
    j<before a s x ↔ a+s*j≤x := by
  unfold before
  by_cases h : a≤x
  · rw [if_pos h,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs,Nat.mul_comm j s]
    omega
  · rw [if_neg h]
    omega

def apWindow (a s l h : Nat) : List Nat :=
  List.range' (a+s*before a s l) (before a s h-before a s l) s

theorem apWindow_length (a s l h : Nat) :
    (apWindow a s l h).length=before a s h-before a s l :=
  List.length_range'

theorem apWindow_mem {a s l h p : Nat} (hs : 0<s) (hl : l<p) (hh : p≤h)
    (hP : ∃ j,p=a+s*j) : p∈apWindow a s l h := by
  obtain ⟨j,hj⟩:=hP
  have hleft : before a s l≤j := by
    apply Nat.le_of_not_gt
    intro lt
    have hle := (before_spec hs).mp lt
    omega
  have hright : j<before a s h := by
    apply (before_spec hs).mpr
    omega
  let t:=j-before a s l
  have ht : t<before a s h-before a s l := by dsimp [t];omega
  apply List.mem_range'.mpr
  refine ⟨t,ht,?_⟩
  have he : before a s l+t=j := by dsimp [t];omega
  calc
    p=a+s*j := hj
    _=a+s*(before a s l+t) := by rw [he]
    _=a+s*before a s l+s*t := by rw [Nat.mul_add,Nat.add_assoc]

/-- A verified arithmetic progression supplies an exact upper count of a duplicate-free subset. -/
theorem apWindow_count {ps : List Nat} (hnd : ps.Nodup) {a s l h : Nat}
    (hs : 0<s)
    (hP : ∀ p∈ps,l<p ∧ p≤h ∧ ∃ j,p=a+s*j) :
    ps.length≤before a s h-before a s l := by
  rw [← apWindow_length]
  apply hnd.length_le_of_subset
  intro p hp
  obtain ⟨hl,hh,hJ⟩:=hP p hp
  exact apWindow_mem hs hl hh hJ

end WiderRankAPCount



namespace WiderRankAPWheel

def apTerm (step base i : Nat) : Nat := step*i+base

def bucketFactor (W lo hi step base i : Nat) : Nat :=
  let p:=apTerm step base i
  if lo<p ∧ p≤hi ∧ p.gcd W=1 then p else 1

def apWheelTree (W lo hi step base : Nat) : Nat → Nat → Nat
  | 0,a => bucketFactor W lo hi step base a
  | k+1,a => apWheelTree W lo hi step base k a *
      apWheelTree W lo hi step base k (a+2^k)

theorem dvd_apWheelTree {W lo hi step base : Nat} (k : Nat) :
    ∀ (a j : Nat), a ≤ j → j < a + 2^k →
      lo < apTerm step base j → apTerm step base j ≤ hi →
      Nat.gcd (apTerm step base j) W = 1 →
      apTerm step base j ∣ apWheelTree W lo hi step base k a := by
  induction k with
  | zero =>
    intro a i h1 h2 h3 h4 h5
    have e : i=a := by simp at h2; omega
    subst i
    simp [apWheelTree,bucketFactor,h3,h4,h5]
  | succ k ih =>
    intro a i h1 h2 h3 h4 h5
    simp only [apWheelTree]
    by_cases b : i<a+2^k
    · exact Nat.dvd_trans (ih a i h1 b h3 h4 h5) (Nat.dvd_mul_right _ _)
    · have h : i<(a+2^k)+2^k := by simpa only [Nat.pow_succ,Nat.mul_two,Nat.add_assoc] using h2
      exact Nat.dvd_trans (ih _ i (Nat.le_of_not_gt b) h h3 h4 h5)
        (Nat.dvd_mul_left _ _)

theorem no_factor_in_checked_bucket {C p W lo hi step base a k j : Nat}
    (hp : 1<p) (hC : p∣C) (hW : p.gcd W=1)
    (fe : p=apTerm step base j) (hl : lo<p) (hh : p≤hi)
    (ja : a≤j) (jb : j<a+2^k)
    (checked : C.gcd (apWheelTree W lo hi step base k a)=1) : False := by
  have hd : p∣apWheelTree W lo hi step base k a := by
    rw [fe]
    exact dvd_apWheelTree k a j ja jb (fe ▸ hl) (fe ▸ hh) (fe ▸ hW)
  have hdiv : p ∣ 1 := checked ▸ Nat.dvd_gcd hC hd
  have e : p ≤ 1 := Nat.le_of_dvd (by decide) hdiv
  omega

end WiderRankAPWheel

set_option maxRecDepth 20000 in
theorem actualDivs29204 : WiderSmallDivisor.divs178 29204 =
  [1,29204,2,14602,4,7301,7,4172,14,2086,28,1043,49,596,98,298,149,196] := rfl

theorem actualAPCount29204 :
    (WiderRankAPCount.before 1 98 2000001 - WiderRankAPCount.before 1 98 4001) +
    (WiderRankAPCount.before 97 98 2000001 - WiderRankAPCount.before 97 98 4001) +
    (WiderRankAPCount.before 1 298 2000001 - WiderRankAPCount.before 1 298 4001) +
    (WiderRankAPCount.before 297 298 2000001 - WiderRankAPCount.before 297 298 4001) = 54132 := rfl

theorem actualWheelSample : WiderRankAPWheel.apWheelTree 30 10 40 2 1 3 5 =
    11*13*17*19*23 := rfl




namespace WiderFibFiniteGap

/-- Convert an externally proved Fibonacci-ratio inequality and front-product certificate
    into a genuine inequality of the two totients without evaluating the Fibonacci values. -/
theorem ratioSeparated {fu fv nu nv du dv eu ev Q budget alpha beta : Nat}
    (hfu : 0<fu) (hr : alpha*fu≤beta*fv)
    (hu : eu*du≤fu*nu)
    (hv : Q*(fv*nv)≤Q*(ev*dv)+budget*(fv*nv))
    (hg : Q*(beta*nu*dv)+budget*(alpha*nv*du)<Q*(alpha*nv*du)) :
    eu≠ev := by
  intro he
  let V := alpha*nv*du
  have hb : budget≤Q := by
    apply Nat.le_of_not_gt
    intro hq
    have t : Q*V≤budget*V := Nat.mul_le_mul_right V (Nat.le_of_lt hq)
    have h : Q*V≤Q*(beta*nu*dv)+budget*V := Nat.le_trans t (Nat.le_add_left _ _)
    exact (Nat.not_lt_of_ge h) hg
  let d:=Q-budget
  have hd : d+budget=Q := Nat.sub_add_cancel hb
  have hvl : d*(fv*nv)≤Q*(ev*dv) := by
    apply Nat.le_of_add_le_add_right (b:=budget*(fv*nv))
    rw [← Nat.add_mul,hd]
    exact hv
  have hcross : d*fv*nv*du≤Q*fu*nu*dv := by
    calc
      d*fv*nv*du = (d*(fv*nv))*du := by ac_rfl
      _ ≤ (Q*(ev*dv))*du := Nat.mul_le_mul_right _ hvl
      _ = Q*(eu*du)*dv := by rw [←he]; ac_rfl
      _ ≤ Q*(fu*nu)*dv := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = Q*fu*nu*dv := by ac_rfl
  have hj : d*V≤Q*(beta*nu*dv) := by
    apply Nat.le_of_mul_le_mul_right ?_ hfu
    calc
      (d*V)*fu = (d*nv*du)*(alpha*fu) := by unfold V; ac_rfl
      _ ≤ (d*nv*du)*(beta*fv) := Nat.mul_le_mul_left _ hr
      _ = beta*(d*fv*nv*du) := by ac_rfl
      _ ≤ beta*(Q*fu*nu*dv) := Nat.mul_le_mul_left _ hcross
      _ = (Q*(beta*nu*dv))*fu := by ac_rfl
  have hHH : Q*V≤Q*(beta*nu*dv)+budget*V := by
    calc
      Q*V=(d+budget)*V := by rw [hd]
      _=d*V+budget*V := Nat.add_mul _ _ _
      _≤Q*(beta*nu*dv)+budget*V := Nat.add_le_add_right hj _
  exact (Nat.not_lt_of_ge hHH) hg

end WiderFibFiniteGap

namespace WiderRankPositiveAP

def step (m r : Nat) : Nat :=
  (if m % 2 = 1 then 4 else if r % 2 = 1 then 2 else 1) * r

def minusAnchor (m r : Nat) : Nat :=
  if m % 2 = 1 then 2 * r - 1 else step m r - 1

private theorem coefficient2 {r j : Nat} (ro : r % 2 = 1)
    (he : (r * j) % 2 = 0) : j % 2 = 0 := by
  rw [Nat.mul_mod,ro] at he
  simpa only [Nat.one_mul,Nat.mod_mod] using he

private theorem coefficient4 {r j t : Nat} (ro : r % 2 = 1)
    (ht : t = 0 ∨ t = 2) (he : (r * j) % 4 = t) : j % 4 = t := by
  have er : r % 4 = 1 ∨ r % 4 = 3 := by omega
  have ej : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rw [Nat.mul_mod] at he
  rcases er with er | er <;> rcases ej with ej | ej | ej | ej <;>
    rw [er,ej] at he <;> omega

private theorem odd_divisor {m r : Nat} (hm : m % 2 = 1) (hd : r ∣ m) :
    r % 2 = 1 := by
  by_cases h : r % 2 = 0
  · have hd2 : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hd
    have he := Nat.mod_eq_zero_of_dvd hd2
    omega
  · omega

private theorem plus_shape {r j d p : Nat} (hp : 1 < p)
    (he : p - 1 = r*j) (hd : d ∣ j) : ∃ k, p = 1 + (d*r)*k := by
  obtain ⟨q,hq⟩ := hd
  have H : r*j = (d*r)*q := by rw [hq]; ac_rfl
  rw [H] at he
  exact ⟨q,by omega⟩

private theorem minus_zero_shape {r j d p : Nat} (hr : 0 < r) (hd0 : 0 < d)
    (he : p + 1 = r*j) (hd : d ∣ j) : ∃ k, p = (d*r-1) + (d*r)*k := by
  obtain ⟨q,hq⟩ := hd
  have H : r*j = (d*r)*q := by rw [hq]; ac_rfl
  rw [H] at he
  have hq0 : q ≠ 0 := by
    intro h
    rw [h,Nat.mul_zero] at he
    omega
  have hp0 : 0 < d*r := Nat.mul_pos hd0 hr
  have hQ : q = (q-1)+1 := by omega
  have hR : (d*r)*q = (d*r)*(q-1)+d*r := by
    calc
      (d*r)*q = (d*r)*((q-1)+1) := congrArg (fun u => (d*r)*u) hQ
      _ = (d*r)*(q-1)+d*r := by rw [Nat.mul_add,Nat.mul_one]
  exact ⟨q-1,by omega⟩

private theorem minus_two_shape {r j p : Nat} (hr : 0 < r)
    (he : p + 1 = r*j) (hj : j % 4 = 2) : ∃ k, p = (2*r-1) + (4*r)*k := by
  have hq : j = 4*(j/4)+2 := by omega
  have hR : r*j = (4*r)*(j/4)+2*r := by
    calc
      r*j = r*(4*(j/4)+2) := congrArg (fun u => r*u) hq
      _ = (4*r)*(j/4)+2*r := by rw [Nat.mul_add]; ac_rfl
  have h2 : 0 < 2*r := by omega
  exact ⟨j/4,by omega⟩

theorem step_pos {m r : Nat} (hr : 0 < r) : 0 < step m r := by
  unfold step
  split <;> (first | exact Nat.mul_pos (by decide) hr | split <;> exact Nat.mul_pos (by decide) hr)

/-- Each rank residue is one of two positive-anchor APs.
For odd m the additional mod-4 condition is used; for even m parity suffices. -/
theorem in_two_APs {m r p : Nat} (hr : 0 < r) (hrm : r ∣ m)
    (hp : 1 < p) (hp2 : p % 2 = 1)
    (hp4 : m % 2 = 1 → p % 4 = 1)
    (hc : r ∣ p-1 ∨ r ∣ p+1) :
    (∃ j,p=1+step m r*j) ∨ (∃ j,p=minusAnchor m r+step m r*j) := by
  by_cases hm : m % 2 = 1
  · have ro := odd_divisor hm hrm
    have pp := hp4 hm
    rcases hc with h | h
    · obtain ⟨j,he⟩ := h
      have hj : (r*j) % 4 = 0 := by rw [← he]; omega
      have hjd : 4 ∣ j := Nat.dvd_of_mod_eq_zero (coefficient4 ro (Or.inl rfl) hj)
      exact Or.inl (by simpa only [step,if_pos hm] using plus_shape hp he hjd)
    · obtain ⟨j,he⟩ := h
      have hj : (r*j) % 4 = 2 := by rw [← he]; omega
      have hjd := coefficient4 ro (Or.inr rfl) hj
      exact Or.inr (by simpa only [step,minusAnchor,if_pos hm] using minus_two_shape hr he hjd)
  · by_cases ro : r % 2 = 1
    · rcases hc with h | h
      · obtain ⟨j,he⟩ := h
        have hj : (r*j) % 2 = 0 := by rw [← he]; omega
        have hjd : 2 ∣ j := Nat.dvd_of_mod_eq_zero (coefficient2 ro hj)
        exact Or.inl (by simpa only [step,if_neg hm,if_pos ro] using plus_shape hp he hjd)
      · obtain ⟨j,he⟩ := h
        have hj : (r*j) % 2 = 0 := by rw [← he]; omega
        have hjd : 2 ∣ j := Nat.dvd_of_mod_eq_zero (coefficient2 ro hj)
        exact Or.inr (by
          simpa only [step,minusAnchor,if_neg hm,if_pos ro]
            using minus_zero_shape hr (by decide : 0 < 2) he hjd)
    · rcases hc with h | h
      · obtain ⟨j,he⟩ := h
        exact Or.inl (by simpa only [step,if_neg hm,if_neg ro] using plus_shape hp he (Nat.one_dvd j))
      · obtain ⟨j,he⟩ := h
        exact Or.inr (by
          simpa only [step,minusAnchor,if_neg hm,if_neg ro]
            using minus_zero_shape hr (by decide : 0 < 1) he (Nat.one_dvd j))


end WiderRankPositiveAP

namespace WiderRankStripped

def stripOne (q : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    if 0 < x ∧ x % q = 0 then stripOne q n (x / q) else x

def stripMany (fuel : Nat) : List Nat → Nat → Nat
  | [], x => x
  | q::qs, x => stripMany fuel qs (stripOne q fuel x)

theorem survivesOne {p q fuel x : Nat} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hx : p ∣ x) : p ∣ stripOne q fuel x := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [stripOne]
    split
    · rename_i hc
      apply ih
      have dq : q ∣ x := Nat.dvd_of_mod_eq_zero hc.2
      have dy : p ∣ (x/q)*q := by rw [Nat.div_mul_cancel dq]; exact hx
      have hnq : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      exact (hp.dvd_mul.mp dy).resolve_right hnq
    · exact hx

theorem survivesMany {p x fuel : Nat} {L : List Nat} (hp : p.Prime) (hx : p ∣ x)
    (hL : ∀ q ∈ L, q.Prime ∧ p ≠ q) : p ∣ stripMany fuel L x := by
  induction L generalizing x with
  | nil => exact hx
  | cons q qs ih =>
    have hq := hL q List.mem_cons_self
    exact ih (survivesOne hp hq.1 hq.2 hx)
      (fun v hv => hL v (List.mem_cons_of_mem q hv))

def survivingDivisors (F : Nat → Nat) (C : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun r => decide (1 < C.gcd (F r)))

theorem divisor_survives {F : Nat → Nat} {xs : List Nat} {C p r : Nat}
    (hp : 1 < p) (hFr : 0 < F r) (hr : r ∈ xs)
    (hc : p ∣ C) (hf : p ∣ F r) : r ∈ survivingDivisors F C xs := by
  apply List.mem_filter.mpr
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right C hFr) (Nat.dvd_gcd hc hf)
  exact ⟨hr,decide_eq_true_eq.mpr (Nat.lt_of_lt_of_le hp hle)⟩


end WiderRankStripped

namespace WiderRankExceptionalCover

def eligible (m fuel : Nat) (L : List Nat) : List Nat :=
  WiderSmallDivisor.minimalCover
    (WiderRankStripped.survivingDivisors Nat.fib
      (WiderRankStripped.stripMany fuel L (Nat.fib m)) (WiderSmallDivisor.divs178 m))

theorem eligible_divisor {m fuel r : Nat} {L : List Nat} (hm : 0 < m)
    (hr : r ∈ eligible m fuel L) : 0 < r ∧ r ∣ m := by
  have h := WiderSmallDivisor.minimalCover_sound hr
  exact WiderSmallDivisor.divs178_sound hm (List.mem_filter.mp h).1

/-- Any omitted prime of the lower term lies in one of the two canonical
progressions indexed by a minimal surviving rank divisor. -/
theorem eligible_two_APs {m p fuel : Nat} {L : List Nat} (hm : 0 < m)
    (hmmax : m < 179*179) (hp : p.Prime) (hbig : 5 < p)
    (hf : p ∣ Nat.fib m) (hp4 : m % 2 = 1 → p % 4 = 1)
    (hL : ∀ q ∈ L, q.Prime ∧ p ≠ q) :
    ∃ r ∈ eligible m fuel L,
      (∃ j, p = 1 + WiderRankPositiveAP.step m r * j) ∨
      (∃ j, p = WiderRankPositiveAP.minusAnchor m r + WiderRankPositiveAP.step m r * j) := by
  let cofactor := WiderRankStripped.stripMany fuel L (Nat.fib m)
  let raw := WiderRankStripped.survivingDivisors Nat.fib cofactor (WiderSmallDivisor.divs178 m)
  have hco : p ∣ cofactor := WiderRankStripped.survivesMany hp hf hL
  obtain ⟨q,hq0,hqm,hqf,hqres⟩ := WiderFibRankResidue.fib_prime_divisor_index hm hp hbig hf
  have hqDiv := (WiderSmallDivisor.divs178_spec hm hmmax).mpr ⟨hq0,hqm⟩
  have hq : q ∈ raw :=
    WiderRankStripped.divisor_survives (by omega) (Nat.fib_pos.mpr hq0) hqDiv hco hqf
  obtain ⟨r,hr,hd⟩ := WiderSmallDivisor.minimalCover_complete raw q hq
  have hrE : r ∈ eligible m fuel L := hr
  have hrD := eligible_divisor hm hrE
  have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hclass : r ∣ p-1 ∨ r ∣ p+1 :=
    hqres.elim (fun h => Or.inl (Nat.dvd_trans hd h)) (fun h => Or.inr (Nat.dvd_trans hd h))
  exact ⟨r,hrE,WiderRankPositiveAP.in_two_APs hrD.1 hrD.2 (by omega) hp2 hp4 hclass⟩

theorem below_cutoff_in_AP_window {m p fuel B hi : Nat} {L : List Nat} (hm : 0 < m)
    (hmmax : m < 179*179) (hp : p.Prime) (hbig : 5 < p)
    (hf : p ∣ Nat.fib m) (hp4 : m % 2 = 1 → p % 4 = 1)
    (hL : ∀ q ∈ L, q.Prime ∧ p ≠ q) (hB : B < p) (hhi : p ≤ hi) :
    ∃ r∈eligible m fuel L,
      p ∈ WiderRankAPCount.apWindow 1 (WiderRankPositiveAP.step m r) B hi ∨
      p ∈ WiderRankAPCount.apWindow (WiderRankPositiveAP.minusAnchor m r)
        (WiderRankPositiveAP.step m r) B hi := by
  obtain ⟨r,hr,hpA⟩ := eligible_two_APs hm hmmax hp hbig hf hp4 hL (fuel:=fuel)
  have hs := WiderRankPositiveAP.step_pos (m:=m) (eligible_divisor hm hr).1
  exact ⟨r,hr,hpA.elim (fun h => Or.inl (WiderRankAPCount.apWindow_mem hs hB hhi h))
                       (fun h => Or.inr (WiderRankAPCount.apWindow_mem hs hB hhi h))⟩

set_option maxRecDepth 20000 in
theorem actual_fib9_eligible : eligible 9 16 [2] = [9] := by decide +kernel


end WiderRankExceptionalCover

namespace WiderRankCutoffWheel

private def start (a s B : Nat) : Nat := WiderRankAPCount.before a s B

private def height (a s B cut : Nat) : Nat :=
  (WiderRankAPCount.before a s cut - start a s B).log2 + 1

def checkProgression (C W B cut a s : Nat) : Bool :=
  C.gcd (WiderRankAPWheel.apWheelTree W B cut s a
    (height a s B cut) (start a s B)) == 1

theorem checked_progression_empty {C W B cut a s p : Nat}
    (hs : 0 < s) (hp : 1 < p) (hC : p ∣ C) (hW : p.gcd W = 1)
    (hlo : B < p) (hhi : p ≤ cut) (ha : ∃ j,p=a+s*j)
    (hg : checkProgression C W B cut a s = true) : False := by
  obtain ⟨j,hj⟩ := ha
  have first : start a s B ≤ j := by
    apply Nat.le_of_not_gt
    intro h
    have h' := (WiderRankAPCount.before_spec hs).mp h
    omega
  have last : j < WiderRankAPCount.before a s cut := by
    apply (WiderRankAPCount.before_spec hs).mpr
    omega
  have span : j < start a s B + 2^(height a s B cut) := by
    have h := Nat.lt_log2_self (n:=WiderRankAPCount.before a s cut - start a s B)
    unfold height
    omega
  have hgate : C.gcd (WiderRankAPWheel.apWheelTree W B cut s a
      (height a s B cut) (start a s B)) = 1 := beq_iff_eq.mp hg
  have hform : p = WiderRankAPWheel.apTerm s a j := by
    rw [WiderRankAPWheel.apTerm,hj,Nat.add_comm a (s*j)]
  exact WiderRankAPWheel.no_factor_in_checked_bucket hp hC hW hform hlo hhi first span hgate

def checks (m fuel B cut W : Nat) (L : List Nat) : Bool :=
  let C := WiderRankStripped.stripMany fuel L (Nat.fib m)
  (WiderRankExceptionalCover.eligible m fuel L).all (fun r =>
    checkProgression C W B cut 1 (WiderRankPositiveAP.step m r) &&
    checkProgression C W B cut (WiderRankPositiveAP.minusAnchor m r) (WiderRankPositiveAP.step m r))

/-- A cutoff certificate protects every omitted prime, without factoring
the remaining cofactor or requiring primality of the wheel cells. -/
theorem no_missing {m fuel B cut W Q p : Nat} {L : List Nat}
    (hm : 0 < m) (hmmax : m < 179*179) (hB : 5 ≤ B)
    (hQ : ∀ j, 1 ≤ j → j ≤ B → j ∣ Q) (hWQ : W ∣ Q)
    (hL : ∀ q ∈ L, q.Prime)
    (hsmall : (WiderRankStripped.stripMany fuel L (Nat.fib m)).Coprime Q)
    (hchecks : checks m fuel B cut W L = true)
    (hp : p.Prime) (hpf : p ∣ Nat.fib m) (hcut : p ≤ cut)
    (hp4 : m % 2 = 1 → p % 4 = 1) (hnot : p ∉ L) : False := by
  let C := WiderRankStripped.stripMany fuel L (Nat.fib m)
  have hL' : ∀ q ∈ L, q.Prime ∧ p ≠ q := fun q hq =>
    ⟨hL q hq,fun he => hnot (he ▸ hq)⟩
  have hpC : p ∣ C := WiderRankStripped.survivesMany hp hpf hL'
  have hnQ : ¬ p ∣ Q := fun hpQ => hp.ne_one (Nat.eq_one_of_dvd_coprimes hsmall hpC hpQ)
  by_cases h0 : p ≤ B
  · exact hnQ (hQ p hp.one_lt.le h0)
  · have hbig : 5 < p := by omega
    have hpW : p.gcd W = 1 := hp.coprime_iff_not_dvd.mpr (fun h => hnQ (h.trans hWQ))
    obtain ⟨r,hr,hAP⟩ := WiderRankExceptionalCover.eligible_two_APs hm hmmax hp hbig hpf hp4 hL'
      (fuel:=fuel)
    have hstep := WiderRankPositiveAP.step_pos (m:=m) (WiderRankExceptionalCover.eligible_divisor hm hr).1
    have gates := (List.all_eq_true.mp hchecks) r hr
    simp only [Bool.and_eq_true] at gates
    rcases hAP with ha | ha
    · exact checked_progression_empty hstep hp.one_lt hpC hpW (Nat.lt_of_not_ge h0) hcut ha gates.1
    · exact checked_progression_empty hstep hp.one_lt hpC hpW (Nat.lt_of_not_ge h0) hcut ha gates.2

open Finset in
theorem exact_small_support {m fuel B cut W Q : Nat} {L : List Nat}
    (hm : 0 < m) (hmmax : m < 179*179) (hB : 5 ≤ B)
    (hQ : ∀ j, 1 ≤ j → j ≤ B → j ∣ Q) (hWQ : W ∣ Q)
    (hL : ∀ q ∈ L, q.Prime ∧ q ∣ Nat.fib m ∧ q ≤ cut)
    (hsmall : (WiderRankStripped.stripMany fuel L (Nat.fib m)).Coprime Q)
    (hchecks : checks m fuel B cut W L = true)
    (hp4 : ∀ p, p.Prime → p ∣ Nat.fib m → m % 2 = 1 → p % 4 = 1) :
    ((Nat.fib m).primeFactors.filter (fun p => p ≤ cut)) = L.toFinset := by
  ext p
  simp only [Finset.mem_filter,Nat.mem_primeFactors,List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp,hpf,_⟩,hcut⟩
    by_contra hnot
    exact no_missing hm hmmax hB hQ hWQ (fun q hq => (hL q hq).1) hsmall hchecks
      hp hpf hcut (hp4 p hp hpf) hnot
  · intro h
    obtain ⟨hp,hpf,hcut⟩ := hL p h
    exact ⟨⟨hp,hpf,Nat.ne_of_gt (Nat.fib_pos.mpr hm)⟩,hcut⟩

set_option maxRecDepth 20000 in
theorem exact_F21_wheels : checks 21 16 5 400 30 [2,13] = true := by decide +kernel


end WiderRankCutoffWheel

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

end WiderFibCore


namespace WiderRankFastCutoff

private theorem seq_eq : ∀ n : Nat, WiderFibCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFibCore.fib_add_two,Nat.fib_add_two,seq_eq n,seq_eq (n+1)]

def fastFib (n : Nat) : Nat :=
  (List.foldl WiderFibCore.step (0,1) (WiderFibCore.bits 15 n)).1

theorem fastFib_eq {n : Nat} (hn : n < 2^15) : fastFib n = Nat.fib n := by
  change ((WiderFibCore.bits 15 n).foldl WiderFibCore.step (WiderFibCore.pair 0)).1 = Nat.fib n
  rw [WiderFibCore.fold_step_pair,WiderFibCore.index_bits _ _ hn]
  exact seq_eq n

def eligible (m fuel : Nat) (L : List Nat) : List Nat :=
  WiderSmallDivisor.minimalCover
    (WiderRankStripped.survivingDivisors fastFib
      (WiderRankStripped.stripMany fuel L (fastFib m)) (WiderSmallDivisor.divs178 m))

theorem eligible_eq {m fuel : Nat} {L : List Nat} (hm : 0 < m) (hb : m < 2^15) :
    eligible m fuel L = WiderRankExceptionalCover.eligible m fuel L := by
  let ds := WiderSmallDivisor.divs178 m
  let preserve := fun (F : Nat → Nat) (value : Nat) =>
    ds.filter (fun r => decide (1 < (WiderRankStripped.stripMany fuel L value).gcd (F r)))
  change WiderSmallDivisor.minimalCover (preserve fastFib (fastFib m)) =
    WiderSmallDivisor.minimalCover (preserve Nat.fib (Nat.fib m))
  apply congrArg WiderSmallDivisor.minimalCover
  calc
    preserve fastFib (fastFib m) = preserve fastFib (Nat.fib m) :=
      congrArg (preserve fastFib) (fastFib_eq hb)
    _ = preserve Nat.fib (Nat.fib m) := by
      apply List.filter_congr
      intro r hr
      have hle := Nat.le_of_dvd hm (WiderSmallDivisor.divs178_sound hm hr).2
      exact congrArg (fun t => decide (1 < (WiderRankStripped.stripMany fuel L (Nat.fib m)).gcd t))
        (fastFib_eq (Nat.lt_of_le_of_lt hle hb))

def checks (m fuel B cut W : Nat) (L : List Nat) : Bool :=
  let C := WiderRankStripped.stripMany fuel L (fastFib m)
  (eligible m fuel L).all (fun r =>
    WiderRankCutoffWheel.checkProgression C W B cut 1 (WiderRankPositiveAP.step m r) &&
    WiderRankCutoffWheel.checkProgression C W B cut
      (WiderRankPositiveAP.minusAnchor m r) (WiderRankPositiveAP.step m r))

theorem checks_eq {m fuel B cut W : Nat} {L : List Nat} (hm : 0 < m) (hb : m < 2^15) :
    checks m fuel B cut W L = WiderRankCutoffWheel.checks m fuel B cut W L := by
  let run := fun (ds : List Nat) (f : Nat) =>
    let C := WiderRankStripped.stripMany fuel L f
    ds.all (fun r =>
      WiderRankCutoffWheel.checkProgression C W B cut 1 (WiderRankPositiveAP.step m r) &&
      WiderRankCutoffWheel.checkProgression C W B cut
        (WiderRankPositiveAP.minusAnchor m r) (WiderRankPositiveAP.step m r))
  change run (eligible m fuel L) (fastFib m) =
    run (WiderRankExceptionalCover.eligible m fuel L) (Nat.fib m)
  exact congrArg₂ run (eligible_eq hm hb) (fastFib_eq hb)

def q1001 : Nat := 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000

private def lcmTree (B : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a ≤ B then a else 1
  | k + 1, a => Nat.lcm (lcmTree B k a) (lcmTree B k (a + 2 ^ k))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem dvd_lcmTree (B k : ℕ) : ∀ a d, a ≤ d → d < a + 2 ^ k → d ≤ B → d ∣ lcmTree B k a := by
  induction k with
  | zero =>
    intro a d h1 h2 h3
    have : d = a := by simp at h2; omega
    subst this
    simp [lcmTree, h3]
  | succ k ih =>
    intro a d h1 h2 h3
    rw [lcmTree]
    by_cases h : d < a + 2 ^ k
    · exact (ih a d h1 h h3).trans (Nat.dvd_lcm_left _ _)
    · have h2' : d < a + 2 ^ k + 2 ^ k := by rw [pow_succ] at h2; omega
      exact (ih (a + 2 ^ k) d (by omega) h2' h3).trans (Nat.dvd_lcm_right _ _)

set_option maxRecDepth 60000 in
theorem q1001_dvd (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 1001) : j ∣ q1001 :=
  (dvd_lcmTree 1001 10 1 j h1 (by omega) h2).trans (by decide +kernel)

end WiderRankFastCutoff

namespace WiderEulerCore

def numer (s : List Nat) : Nat := (s.map (fun p => p - 1)).prod

/-- Exact multiplication-only version of the Euler-factor / Bernoulli tail estimate. -/
theorem naturalTail (b : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) :
    b * s.prod ≤ b * numer s + s.length * s.prod := by
  induction s with
  | nil => simp [numer]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have hi := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    let D := s.prod
    let N := numer s
    let t := s.length
    change b * (a * D) ≤ b * ((a - 1) * N) + (t + 1) * (a * D)
    have le₀ : (a - 1) * (b * D) ≤ (a - 1) * (b * N + t * D) :=
      Nat.mul_le_mul_left _ hi
    have le₁ : (a - 1) * (t * D) + b * D ≤ (t + 1) * (a * D) := by
      calc
        _ ≤ a * (t * D) + a * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ha.2)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    calc
      b * (a * D) = (a - 1) * (b * D) + b * D := by
        calc
          _ = a * (b * D) := Nat.mul_left_comm b a D
          _ = ((a - 1) + 1) * (b * D) :=
            congrArg (fun c => c * (b * D)) (Nat.sub_add_cancel (Nat.one_le_of_lt ha.1)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a - 1) * (b * N + t * D) + b * D := Nat.add_le_add_right le₀ _
      _ = b * ((a - 1) * N) + ((a - 1) * (t * D) + b * D) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left le₁ _

theorem naturalTail_cap (b cap : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) (hcap : s.length ≤ cap) :
    b * s.prod ≤ b * numer s + cap * s.prod :=
  Nat.le_trans (naturalTail b s hs) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _)


end WiderEulerCore

namespace WiderEulerCore

def spacedFrom (d : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | b, p::s => b+d ≤ p ∧ spacedFrom d (b+d) s

theorem spacedFrom_of_pairwise {d b : Nat} {s : List Nat}
    (hl : ∀ p ∈ s, b+d ≤ p) (hp : s.Pairwise (fun p q => p+d ≤ q)) :
    spacedFrom d b s := by
  induction s generalizing b with
  | nil => trivial
  | cons p s ih =>
    obtain ⟨hps,ht⟩ := List.pairwise_cons.mp hp
    have hp0 := hl p List.mem_cons_self
    exact ⟨hp0,ih (fun q hq => Nat.le_trans (Nat.add_le_add_right hp0 _) (hps q hq)) ht⟩

theorem bernoulliNatScaled {p d : Nat} (hp : 0 < p) (hd : d ≤ p) :
    (p-d)*p^d ≤ p*(p-1)^d := by
  have h := naturalTail p (List.replicate d p) (fun q hq => by
    have e := List.eq_of_mem_replicate hq
    subst q
    exact ⟨hp,Nat.le_refl _⟩)
  simp only [numer,List.map_replicate,List.prod_replicate_nat,List.length_replicate] at h
  have he : (p-d)*p^d + d*p^d = p*p^d := by
    rw [← Nat.add_mul,Nat.sub_add_cancel hd]
  omega

theorem spacedEulerPoint {b d p : Nat} (hb : 0 < b) (hp : b+d ≤ p) :
    b*p^d ≤ (b+d)*(p-1)^d := by
  have hp0 : 0 < p := by omega
  have hd : d ≤ p := by omega
  have hm : (b+d)*d ≤ d*p := by
    rw [Nat.mul_comm (b+d) d]
    exact Nat.mul_le_mul_left _ hp
  have had : (b+d)*(p-d) + (b+d)*d = b*p + d*p := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hd,Nat.add_mul]
  have ht : b*p ≤ (b+d)*(p-d) := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hp0
  calc
    p*(b*p^d) = (b*p)*p^d := by ac_rfl
    _ ≤ ((b+d)*(p-d))*p^d := Nat.mul_le_mul_right _ ht
    _ = (b+d)*((p-d)*p^d) := Nat.mul_assoc _ _ _
    _ ≤ (b+d)*(p*(p-1)^d) := Nat.mul_le_mul_left _ (bernoulliNatScaled hp0 hd)
    _ = p*((b+d)*(p-1)^d) := by ac_rfl

theorem spacedEuler {b d : Nat} {s : List Nat} (hb : 0 < b)
    (hs : spacedFrom d b s) : b*(s.prod)^d ≤ (b+d*s.length)*(numer s)^d := by
  induction s generalizing b with
  | nil => simp [numer]
  | cons p s ih =>
    obtain ⟨hp,ht⟩ : b+d ≤ p ∧ spacedFrom d (b+d) s := hs
    have hp' := spacedEulerPoint hb hp
    have H := ih (by omega : 0 < b+d) ht
    have heg : b+d+d*s.length = b+d*(s.length+1) := by rw [Nat.mul_succ]; omega
    simp only [numer,List.map_cons,List.prod_cons,List.length_cons,Nat.mul_pow]
    change b*(p^d*(s.prod)^d) ≤ (b+d*(s.length+1))*((p-1)^d*(numer s)^d)
    calc
      _ = (b*p^d)*(s.prod)^d := (Nat.mul_assoc _ _ _).symm
      _ ≤ ((b+d)*(p-1)^d)*(s.prod)^d := Nat.mul_le_mul_right _ hp'
      _ = (p-1)^d*((b+d)*(s.prod)^d) := by ac_rfl
      _ ≤ (p-1)^d*((b+d+d*s.length)*(numer s)^d) := Nat.mul_le_mul_left _ H
      _ = (b+d*(s.length+1))*((p-1)^d*(numer s)^d) := by rw [heg]; ac_rfl

theorem spacedEulerCap {b d c : Nat} {s : List Nat} (hb : 0 < b)
    (hs : spacedFrom d b s) (hc : s.length ≤ c) :
    b*(s.prod)^d ≤ (b+d*c)*(numer s)^d :=
  Nat.le_trans (spacedEuler hb hs) (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))

theorem eulerPowerLower {b c d A N P phiD : Nat} (hp : 0 < P) (he : phiD*P=A*N)
    (hl : b*P^d ≤ (b+d*c)*N^d) : b*A^d ≤ (b+d*c)*phiD^d := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < P^d from Nat.pow_pos hp)
  calc
    (b*A^d)*P^d = A^d*(b*P^d) := by ac_rfl
    _ ≤ A^d*((b+d*c)*N^d) := Nat.mul_le_mul_left _ hl
    _ = (b+d*c)*(A*N)^d := by rw [Nat.mul_pow]; ac_rfl
    _ = (b+d*c)*(phiD*P)^d := by rw [← he]
    _ = ((b+d*c)*phiD^d)*P^d := by rw [Nat.mul_pow,Nat.mul_assoc]

end WiderEulerCore

namespace WiderEulerCore

theorem positive_same_remainder_jump {a b d : Nat}
    (hh : a % d = b % d) (hab : a < b) : a+d ≤ b := by
  have ha := Nat.mod_add_div a d
  have hb := Nat.mod_add_div b d
  have hq : a/d < b/d := by
    apply Nat.lt_of_not_ge
    intro nq
    have hc := Nat.mul_le_mul_left d nq
    omega
  have hz := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at hz
  omega

theorem pairwise_same_remainder_gaps {d v : Nat} {s : List Nat}
    (hr : ∀ p ∈ s, p % d = v) (ht : s.Pairwise (· < ·)) :
    s.Pairwise (fun p q => p+d ≤ q) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    obtain ⟨H,K⟩ := List.pairwise_cons.mp ht
    have hv := hr p List.mem_cons_self
    have rest : ∀ q ∈ s, q % d = v := fun q hq => hr q (List.mem_cons_of_mem _ hq)
    exact List.pairwise_cons.mpr ⟨fun q hq =>
      positive_same_remainder_jump (hv.trans (rest q hq).symm) (H q hq),ih rest K⟩

theorem spacedEulerCap_of_same_remainder {b d c : Nat} {s : List Nat} (hb : 0 < b)
    (hr : ∀ p ∈ s, b < p ∧ p % d = b % d)
    (ht : s.Pairwise (· < ·)) (hc : s.length ≤ c) :
    b*s.prod^d ≤ (b+d*c)*(numer s)^d := by
  have h0 : ∀ p ∈ s, b+d ≤ p :=
    fun p hp => positive_same_remainder_jump (hr p hp).2.symm (hr p hp).1
  have h1 := pairwise_same_remainder_gaps (fun p hp => (hr p hp).2) ht
  exact spacedEulerCap hb (spacedFrom_of_pairwise h0 h1) hc

end WiderEulerCore

namespace WiderPivotEuler

open Finset

def rest (f : Nat) (L : List Nat) : Finset Nat :=
  f.primeFactors.filter (fun p => p ∉ L.toFinset)

private def thirdProduct (f : Nat) (L : List Nat) : Nat := ∏ p ∈ rest f L,p

private def thirdNumer (f : Nat) (L : List Nat) : Nat := ∏ p ∈ rest f L,(p-1)

private theorem rest_pos (f : Nat) (L : List Nat) : 0 < thirdProduct f L := by
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

theorem euler_identity {f : Nat} {L : List Nat}
    (hnd : L.Nodup) (hs : L.toFinset ⊆ f.primeFactors) :
    (f.totient * L.prod) * thirdProduct f L =
      (f * WiderEulerCore.numer L) * thirdNumer f L := by
  let front := f.primeFactors.filter (fun p => p ∈ L.toFinset)
  have hf : front = L.toFinset := by
    ext p
    simp only [front,Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
  have hp : (∏ p ∈ front,p) = L.prod := by
    rw [hf,List.prod_toFinset _ hnd]
    simp
  have hn : (∏ p ∈ front,(p-1)) = WiderEulerCore.numer L := by
    rw [hf]
    exact List.prod_toFinset (fun p : Nat => p-1) hnd
  have hP : L.prod * thirdProduct f L = ∏ p ∈ f.primeFactors,p := by
    rw [← hp]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ∈ L.toFinset) id
  have hN : WiderEulerCore.numer L * thirdNumer f L = ∏ p ∈ f.primeFactors,(p-1) := by
    rw [← hn]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ∈ L.toFinset) (fun p => p-1)
  calc
    (f.totient*L.prod)*thirdProduct f L =
        f.totient*(L.prod*thirdProduct f L) := Nat.mul_assoc _ _ _
    _ = f.totient*(∏ p ∈ f.primeFactors,p) := congrArg _ hP
    _ = f*(∏ p ∈ f.primeFactors,(p-1)) := Nat.totient_mul_prod_primeFactors _
    _ = f*(WiderEulerCore.numer L*thirdNumer f L) := congrArg _ hN.symm
    _ = (f*WiderEulerCore.numer L)*thirdNumer f L := (Nat.mul_assoc _ _ _).symm

theorem upper_from_subset {f : Nat} {L : List Nat}
    (hnd : L.Nodup) (hs : L.toFinset ⊆ f.primeFactors) :
    f.totient*L.prod ≤ f*WiderEulerCore.numer L := by
  apply Nat.le_of_mul_le_mul_right _ (rest_pos f L)
  rw [euler_identity hnd hs]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _))

theorem spaced_lower {f B d cap : Nat} {L : List Nat}
    (hf : 0 < f) (hB : 0 < B) (hPow : f < (B+1)^(cap+1)) (hnd : L.Nodup)
    (hs : f.primeFactors.filter (fun p => p ≤ B) = L.toFinset)
    (hmod : ∀ p ∈ f.primeFactors, B < p → p % d = B % d) :
    B * (f * WiderEulerCore.numer L)^d ≤ (B+d*cap) * (f.totient*L.prod)^d := by
  let S := rest f L
  let t := S.sort (· ≤ ·)
  have hsub : L.toFinset ⊆ f.primeFactors := by
    rw [← hs]
    exact Finset.filter_subset _ _
  have hSt : S = f.primeFactors.filter (fun p => ¬ p ≤ B) := by
    change rest f L = _
    unfold rest
    rw [← hs]
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp,hq⟩ => ⟨hp,fun he => hq ⟨hp,he⟩⟩,
      fun ⟨hp,hq⟩ => ⟨hp,fun he => hq he.2⟩⟩
  have hLo (p : Nat) (hp : p ∈ S) : p ∈ f.primeFactors ∧ B < p := by
    rw [hSt] at hp
    have h := Finset.mem_filter.mp hp
    exact ⟨h.1,Nat.lt_of_not_ge h.2⟩
  have prodLE : (B+1)^S.card ≤ thirdProduct f L :=
    Finset.pow_card_le_prod S id (B+1) (fun p hp => Nat.succ_le_of_lt (hLo p hp).2)
  have hDvd : thirdProduct f L ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd f)
  have hlt := prodLE.trans_lt ((Nat.le_of_dvd hf hDvd).trans_lt hPow)
  have hc : S.card ≤ cap :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega : 1 < B+1)).mp hlt)
  have hndt : t.Nodup := S.sort_nodup _
  have hlet : t.Pairwise (· ≤ ·) := S.pairwise_sort _
  have hltt : t.Pairwise (· < ·) :=
    (hlet.and hndt).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hr : ∀ p ∈ t, B < p ∧ p % d = B % d := by
    intro p hp
    have hs' : p ∈ S := by simpa only [t,Finset.mem_sort] using hp
    exact ⟨(hLo p hs').2,hmod p (hLo p hs').1 (hLo p hs').2⟩
  have htCap : t.length ≤ cap := (S.length_sort _).trans_le hc
  have hgap := WiderEulerCore.spacedEulerCap_of_same_remainder hB hr hltt htCap
  have htS : t.toFinset = S := S.sort_toFinset _
  have hTP : thirdProduct f L = t.prod := by
    change (∏ p ∈ S,p) = t.prod
    have pp := List.prod_toFinset id hndt
    simpa only [htS,List.map_id,id_eq] using pp
  have hTN : thirdNumer f L = WiderEulerCore.numer t := by
    change (∏ p ∈ S,(p-1)) = (t.map (fun p:Nat => p-1)).prod
    have pp := List.prod_toFinset (fun p : Nat => p-1) hndt
    simpa only [htS] using pp
  rw [← hTP,← hTN] at hgap
  exact WiderEulerCore.eulerPowerLower (rest_pos f L) (euler_identity hnd hsub) hgap


/-- A lower bound for g and an upper bound for f with independently
verified front Euler products separate their totients. -/
theorem scaled_gap_not_equal {f g B d cap A P N Q : Nat}
    (hu : f.totient*P ≤ f*A)
    (hl : B*(g*N)^d ≤ (B+d*cap)*(g.totient*Q)^d)
    (hs : (B+d*cap)*(f*A*Q)^d < B*(g*N*P)^d) :
    f.totient ≠ g.totient := by
  intro he
  have hY : (g.totient*Q)*P ≤ (f*A)*Q := by
    rw [← he]
    calc
      (f.totient*Q)*P = (f.totient*P)*Q := by ac_rfl
      _ ≤ (f*A)*Q := Nat.mul_le_mul_right Q hu
  have hL : B*(g*N*P)^d ≤ (B+d*cap)*((g.totient*Q)*P)^d := by
    calc
      B*(g*N*P)^d = (B*(g*N)^d)*P^d := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ ((B+d*cap)*(g.totient*Q)^d)*P^d := Nat.mul_le_mul_right _ hl
      _ = (B+d*cap)*((g.totient*Q)*P)^d := by simp only [Nat.mul_pow,Nat.mul_assoc]
  have hU := Nat.mul_le_mul_left (B+d*cap) (Nat.pow_le_pow_left hY d)
  exact Nat.not_lt_of_ge (hL.trans hU) hs

end WiderPivotEuler

namespace WiderResidualData

open Finset

structure Row where
  n : Nat
  cutoff : Nat
  forward : Bool
  lowerPrimes : List Nat
  upperPrimes : List Nat

def Row.lower (r : Row) : Nat := if r.forward then r.n+1 else r.n
def Row.upper (r : Row) : Nat := if r.forward then r.n else r.n+1
def Row.gapStep (r : Row) : Nat := if r.lower % 2 = 1 then 4 else 2
def Row.cap (r : Row) : Nat := (100*(7*r.lower/10))/((r.cutoff+1)^100).log2

def listOK (f cut : Nat) (L : List Nat) : Prop :=
  L.Nodup ∧ L.all (fun p => decide (p.Prime ∧ p ∣ f ∧ p ≤ cut)) = true

instance listOKDecidable (f cut : Nat) (L : List Nat) : Decidable (listOK f cut L) := by
  unfold listOK
  infer_instance

theorem listOK_sound {f cut : Nat} {L : List Nat} (h : listOK f cut L) :
    L.Nodup ∧ ∀ p ∈ L, p.Prime ∧ p ∣ f ∧ p ≤ cut := by
  exact ⟨h.1,fun p hp => of_decide_eq_true ((List.all_eq_true.mp h.2) p hp)⟩

def Row.gates (r : Row) : Prop :=
  let g := WiderRankFastCutoff.fastFib r.lower
  let f := WiderRankFastCutoff.fastFib r.upper
  (4501 ≤ r.n ∧ r.n ≤ 31504) ∧ 1001 ≤ r.cutoff ∧ r.cutoff % 4 = 1 ∧
  listOK g r.cutoff r.lowerPrimes ∧ listOK f r.cutoff r.upperPrimes ∧
  (WiderRankStripped.stripMany 64 r.lowerPrimes g).Coprime WiderRankFastCutoff.q1001 ∧
  WiderRankFastCutoff.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes = true ∧
  g < (r.cutoff+1)^(r.cap+1) ∧
  (r.cutoff+r.gapStep*r.cap)*(f*WiderEulerCore.numer r.upperPrimes*r.lowerPrimes.prod)^r.gapStep <
    r.cutoff*(g*WiderEulerCore.numer r.lowerPrimes*r.upperPrimes.prod)^r.gapStep

instance Row.gatesDecidable (r : Row) : Decidable r.gates := by
  unfold Row.gates
  infer_instance

def Row.accepted (r : Row) : Bool := decide r.gates

private theorem lower_range (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504) :
    0 < r.lower ∧ r.lower < 179*179 := by
  unfold Row.lower
  split <;> omega

private theorem upper_range (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504) :
    0 < r.upper ∧ r.upper < 2^15 := by
  unfold Row.upper
  split <;> omega

private theorem wheel_q1001 : (30030 : Nat) ∣ WiderRankFastCutoff.q1001 := by decide +kernel


private theorem exact_small_support_large_only {m fuel B cut W Q : Nat} {L : List Nat}
    (hm : 0 < m) (hmmax : m < 179*179) (hB : 5 ≤ B)
    (hQ : ∀ j, 1 ≤ j → j ≤ B → j ∣ Q) (hWQ : W ∣ Q)
    (hL : ∀ q ∈ L, q.Prime ∧ q ∣ Nat.fib m ∧ q ≤ cut)
    (hsmall : (WiderRankStripped.stripMany fuel L (Nat.fib m)).Coprime Q)
    (hchecks : WiderRankCutoffWheel.checks m fuel B cut W L = true)
    (hp4 : ∀ p, p.Prime → p ∣ Nat.fib m → 5 < p → m % 2 = 1 → p % 4 = 1) :
    ((Nat.fib m).primeFactors.filter (fun p => p ≤ cut)) = L.toFinset := by
  ext p
  simp only [Finset.mem_filter,Nat.mem_primeFactors,List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp,hpf,_⟩,hcut⟩
    by_contra hnot
    by_cases h0 : p ≤ B
    · have hLa : ∀ q ∈ L, q.Prime ∧ p ≠ q := fun q hq =>
        ⟨(hL q hq).1, fun h => hnot (h.symm ▸ hq)⟩
      have hC := WiderRankStripped.survivesMany hp hpf hLa (fuel:=fuel)
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hsmall hC (hQ p hp.one_lt.le h0))
    · have hb : 5 < p := by omega
      exact WiderRankCutoffWheel.no_missing hm hmmax hB hQ hWQ
        (fun q hq => (hL q hq).1) hsmall hchecks hp hpf hcut (hp4 p hp hpf hb) hnot
  · intro h
    have hh := hL p h
    exact ⟨⟨hh.1,hh.2.1,Nat.ne_of_gt (Nat.fib_pos.mpr hm)⟩,hh.2.2⟩

/-- The ancestor's odd-index parity lemma, stated only for p>5.
This local form uses Mathlib SumTwoSquares and the original Binet-free Fibonacci identity. -/
private theorem large_prime_fib_mod4 (m p : Nat) (hp : p.Prime)
    (hdiv : p ∣ Nat.fib m) (hp5 : 5 < p) (hm : m % 2 = 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let X := Nat.fib (m/2+1)
  let Y := Nat.fib (m/2)
  let A := (X : ZMod p)
  let B := (Y : ZMod p)
  have hF : Nat.fib m = X^2 + Y^2 := by
    conv_lhs => rw [show m = 2*(m/2)+1 by omega,Nat.fib_two_mul_add_one]
  have h0 := (ZMod.natCast_eq_zero_iff (Nat.fib m) p).mpr hdiv
  have hSum : A^2+B^2 = 0 := by
    have hh := (congrArg (fun n:Nat => (n:ZMod p)) hF).symm.trans h0
    simpa only [A,B,Nat.cast_add,Nat.cast_pow] using hh
  have hN : ¬ (A=0 ∧ B=0) := by
    intro h
    have hdX := (ZMod.natCast_eq_zero_iff X p).mp h.1
    have hdY := (ZMod.natCast_eq_zero_iff Y p).mp h.2
    have hXY : X.Coprime Y := (Nat.fib_coprime_fib_succ (m/2)).symm
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hXY hdX hdY)
  have ha : A ≠ 0 := by
    intro h
    have z : B*B=0 := by simpa only [h,pow_two,zero_mul,zero_add] using hSum
    exact hN ⟨h,(mul_eq_zero.mp z).elim id id⟩
  have hb : B ≠ 0 := by
    intro h
    have z : A*A=0 := by simpa only [h,pow_two,zero_mul,add_zero] using hSum
    exact hN ⟨(mul_eq_zero.mp z).elim id id,h⟩
  by_contra h4
  have h3 : p % 4 = 3 := by omega
  let k := p/2
  have e : 2*k+1 = p := by dsimp [k]; omega
  have hk : k = 2*(k/2)+1 := by dsimp [k]; omega
  have powPre (q : Nat) (hq : (q:ZMod p) ≠ 0) : ((q:ZMod p)^2)^k = 1 := by
    apply mul_right_cancel₀ hq
    calc
      ((q:ZMod p)^2)^k*(q:ZMod p) = (q:ZMod p)^(2*k)*(q:ZMod p) :=
        congrArg (fun t : ZMod p => t*(q:ZMod p)) (pow_mul (q:ZMod p) 2 k).symm
      _ = (q:ZMod p)^(2*k+1) := (pow_succ (q:ZMod p) (2*k)).symm
      _ = (q:ZMod p)^p := congrArg (fun i => (q:ZMod p)^i) e
      _ = (q:ZMod p) := WiderFibRankResidue.nat_frobenius p q
      _ = 1*(q:ZMod p) := (one_mul _).symm
  have hA : (A^2)^k=1 := powPre X ha
  have hB : (B^2)^k=1 := powPre Y hb
  have hsq : A^2= -(B^2) := eq_neg_iff_add_eq_zero.mpr hSum
  have sign : (-1:ZMod p)^k= -1 := by
    calc
      (-1:ZMod p)^k = (-1:ZMod p)^(2*(k/2)+1) := congrArg (fun i => (-1:ZMod p)^i) hk
      _ = (-1:ZMod p)^(2*(k/2))*(-1) := pow_succ _ _
      _ = (((-1:ZMod p)^2)^(k/2))*(-1) :=
        congrArg (fun t : ZMod p => t*(-1)) (pow_mul (-1:ZMod p) 2 (k/2))
      _ = -1 := by simp only [neg_one_sq,one_pow,one_mul]
  have impossible : (1:ZMod p)= -1 := by
    calc
      (1:ZMod p) = (A^2)^k := hA.symm
      _ = (((-1:ZMod p))*(B^2))^k := by rw [neg_one_mul,hsq]
      _ = (-1:ZMod p)^k*(B^2)^k := mul_pow _ _ _
      _ = -1 := by rw [sign,hB,mul_one]
  have two0 : (2:ZMod p) = 0 := by
    calc
      (2:ZMod p) = 1+1 := (one_add_one_eq_two).symm
      _ = (-1)+1 := congrArg (fun q:ZMod p => q+1) impossible
      _ = 0 := neg_add_cancel 1
  have hD := (ZMod.natCast_eq_zero_iff 2 p).mp two0
  have hLe := Nat.le_of_dvd (by decide : 0 < 2) hD
  omega

theorem row_sound (r : Row) (hc : r.accepted = true)
    (p4 : ∀ m p, p.Prime → p ∣ Nat.fib m → 5 < p → m % 2 = 1 → p % 4 = 1) :
    (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient := by
  have proof : r.gates := of_decide_eq_true hc
  obtain ⟨hn,hB,hB4,hl0,hu0,hC,hW,hPow,hGap⟩ := proof
  have hm := lower_range r hn
  have hu := upper_range r hn
  have hm15 : r.lower < 2^15 := by omega
  have eg := WiderRankFastCutoff.fastFib_eq hm15
  have ef := WiderRankFastCutoff.fastFib_eq hu.2
  obtain ⟨hlN,hlList⟩ := listOK_sound hl0
  obtain ⟨huN,huList⟩ := listOK_sound hu0
  have hLower : ∀ q ∈ r.lowerPrimes, q.Prime ∧ q ∣ Nat.fib r.lower ∧ q ≤ r.cutoff := by
    intro q hq
    simpa only [eg] using hlList q hq
  have hUpper : r.upperPrimes.toFinset ⊆ (Nat.fib r.upper).primeFactors := by
    intro q hq
    have h := huList q (List.mem_toFinset.mp hq)
    rw [ef] at h
    exact Nat.mem_primeFactors.mpr ⟨h.1,h.2.1,Nat.ne_of_gt (Nat.fib_pos.mpr hu.1)⟩
  have hC' : (WiderRankStripped.stripMany 64 r.lowerPrimes (Nat.fib r.lower)).Coprime
      WiderRankFastCutoff.q1001 := by
    simpa only [eg] using hC
  have hW' : WiderRankCutoffWheel.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes = true := by
    rw [← WiderRankFastCutoff.checks_eq hm.1 hm15]
    exact hW
  have hS : ((Nat.fib r.lower).primeFactors.filter (fun p => p ≤ r.cutoff)) = r.lowerPrimes.toFinset :=
    exact_small_support_large_only hm.1 hm.2 (by decide)
      WiderRankFastCutoff.q1001_dvd wheel_q1001 hLower hC' hW' (p4 r.lower)
  have hM : ∀ p ∈ (Nat.fib r.lower).primeFactors, r.cutoff < p → p % r.gapStep = r.cutoff % r.gapStep := by
    intro p hp hbig
    have hPD := Nat.mem_primeFactors.mp hp
    by_cases odd : r.lower % 2 = 1
    · simp only [Row.gapStep,if_pos odd,hB4,p4 r.lower p hPD.1 hPD.2.1 (by omega : 5 < p) odd]
    · have hor := Nat.odd_iff.mp (hPD.1.odd_of_ne_two (by omega))
      have hB2 : r.cutoff % 2 = 1 := by omega
      simp only [Row.gapStep,if_neg odd,hor,hB2]
  have lb := WiderPivotEuler.spaced_lower (f:=Nat.fib r.lower) (B:=r.cutoff)
    (d:=r.gapStep) (cap:=r.cap) (L:=r.lowerPrimes) (Nat.fib_pos.mpr hm.1)
    (by omega) (by simpa only [eg] using hPow) hlN hS hM
  have ub := WiderPivotEuler.upper_from_subset huN hUpper
  have hne := WiderPivotEuler.scaled_gap_not_equal
    (f:=Nat.fib r.upper) (g:=Nat.fib r.lower) (B:=r.cutoff) (d:=r.gapStep)
    (cap:=r.cap) (A:=WiderEulerCore.numer r.upperPrimes) (P:=r.upperPrimes.prod)
    (N:=WiderEulerCore.numer r.lowerPrimes) (Q:=r.lowerPrimes.prod)
    ub lb (by simpa only [eg,ef] using hGap)
  cases e : r.forward with
  | false => simpa [Row.lower,Row.upper,e] using hne.symm
  | true => simpa [Row.lower,Row.upper,e] using hne

theorem certified_rows {rs : List Row} (h : rs.all Row.accepted = true)
    (p4 : ∀ m p, p.Prime → p ∣ Nat.fib m → 5 < p → m % 2 = 1 → p % 4 = 1) :
    ∀ r ∈ rs, (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient :=
  fun r hr => row_sound r ((List.all_eq_true.mp h) r hr) p4




end WiderResidualData

namespace WiderFibCore
/-- Small instances of the already proved fast-doubling recurrence. -/
def fibBit13 (n : Nat) : Nat := ((bits 13 n).foldl step (0,1)).1
theorem fibBit13_eq (n : Nat) (h : n < 8192) : fibBit13 n = fibN n := by
  change ((bits 13 n).foldl step (pair 0)).1 = fibN n
  rw [fold_step_pair, index_bits _ _ h]
  rfl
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


end WiderFibCore
namespace WiderFibCore

private theorem fibN_le_succ (n : Nat) : fibN n ≤ fibN (n+1) := by
  rw [fib_succ]
  exact Nat.le_add_right _ _

private theorem prev_le_fibN {n : Nat} (h : 0 < n) : prev n ≤ fibN n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact fibN_le_succ n

private theorem fib102_le_pow70 : fibN 102 ≤ 2 ^ 70 := by
  rw [← fibBit13_eq 102 (by decide)]
  decide +kernel

theorem fib_chunk100 {n : Nat} (hn : 0 < n) : fibN (n+100) ≤ (2^70) * fibN n := by
  have h : fibN (100+1) + fibN 100 ≤ 2^70 := by
    rw [Nat.add_comm, ← fib_add_two 100]
    exact fib102_le_pow70
  calc
    _ = fibN n * fibN (100+1) + prev n * fibN 100 := fib_add n 100
    _ ≤ fibN n * fibN (100+1) + fibN n * fibN 100 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (prev_le_fibN hn)) _
    _ = fibN n * (fibN (100+1) + fibN 100) := (Nat.mul_add _ _ _).symm
    _ ≤ fibN n * 2^70 := Nat.mul_le_mul_left _ h
    _ = _ := Nat.mul_comm _ _

/-- At most 70 binary exponents are needed for each block of 100 Fibonacci steps. -/
theorem chunk_iter (r k : Nat) (hr : 0 < r) :
    fibN (r + 100*k) ≤ (2^70)^k * fibN r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_succ]
    have hk : 0 < r+100*k := Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
    exact Nat.le_trans (fib_chunk100 hk) (by
      calc
        _ ≤ (2^70)*((2^70)^k * fibN r) := Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl)

def prefixBoundCheck (n a b : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (a ≤ 2 ^ (7*n/10)) && prefixBoundCheck (n+1) b (a+b) k

private theorem prefixBoundSound (t : Nat) :
    ∀ n, prefixBoundCheck n (fibN n) (fibN (n+1)) t = true →
      ∀ k, k < t → fibN (n+k) ≤ 2 ^ (7*(n+k)/10) := by
  induction t with
  | zero => intro n h k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ t ih =>
    intro n g k hk
    simp only [prefixBoundCheck, Bool.and_eq_true, decide_eq_true_eq] at g
    cases k with
    | zero => simpa only [Nat.add_zero] using g.1
    | succ k =>
      have hrec : fibN n + fibN (n+1) = fibN (n+1+1) := (fib_add_two n).symm
      have hr := g.2
      rw [hrec] at hr
      have h := ih (n+1) hr k (Nat.lt_of_succ_lt_succ hk)
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h

set_option maxRecDepth 10000 in
private theorem prefixBoundPass : prefixBoundCheck 0 0 1 101 = true := rfl

theorem fib_prefix100 (n : Nat) (h : n < 101) : fibN n ≤ 2^(7*n/10) := by
  have const : prefixBoundCheck 0 (fibN 0) (fibN (0+1)) 101 = true := prefixBoundPass
  simpa only [Nat.zero_add] using prefixBoundSound 101 0 const n h

def binaryExponent (n : Nat) : Nat :=
  70*((n - 1)/100) + 7*((n-1)%100 + 1)/10

theorem fib_binaryEnvelope (n : Nat) (hn : 0<n) : fibN n ≤ 2 ^ binaryExponent n := by
  let s := n-1
  let r := s%100 + 1
  let m := s/100
  have hrr : 0 < r := Nat.succ_pos _
  have hrl : r < 101 := Nat.succ_lt_succ (Nat.mod_lt s (by decide : 0 < 100))
  have e : r + 100*m = n := by
    calc
      _ = (s%100 + (s/100)*100)+1 := by dsimp only [r,m]; ac_rfl
      _ = s+1 := congrArg (fun a => a+1) (Nat.mod_add_div' s 100)
      _ = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn)
  have hn1 : fibN n ≤ (2^70)^m * fibN r := e ▸ chunk_iter r m hrr
  calc
    _ ≤ (2^70)^m * fibN r := hn1
    _ ≤ (2^70)^m * (2 ^ (7*r/10)) := Nat.mul_le_mul_left _ (fib_prefix100 r hrl)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; rfl

/-- A small cut-off log certificate converts the global binary envelope to a tail-factor count cap. -/
theorem cutoffPowerEnvelope {B times bits n : Nat}
    (hbits : 0 < bits)
    (hbase : 2 ^ bits ≤ (B+1)^times) (hn : 0 < n) :
    fibN n < (B+1) ^ (times * binaryExponent n / bits + 1) := by
  let k := times * binaryExponent n / bits + 1
  have hk : times * binaryExponent n < k * bits :=
    (Nat.div_lt_iff_lt_mul hbits).mp (Nat.lt_succ_self _)
  have phys : fibN n ^ times < ((B+1)^k) ^ times := by
    calc
      _ ≤ (2 ^ binaryExponent n)^times := Nat.pow_le_pow_left (fib_binaryEnvelope n hn) _
      _ = 2^(times*binaryExponent n) := by rw [← Nat.pow_mul, Nat.mul_comm (binaryExponent n)]
      _ < 2^(k*bits) := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
      _ = (2^bits)^k := by rw [← Nat.pow_mul, Nat.mul_comm k]
      _ ≤ ((B+1)^times)^k := Nat.pow_le_pow_left hbase _
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm times]
  apply Nat.lt_of_not_ge
  intro hbad
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left hbad times)) phys


end WiderFibCore
namespace WiderFibCore

theorem binaryExponent_eq {n : Nat} (hn : 0 < n) :
    binaryExponent n = 7*n/10 := by
  let s := n-1
  let r := s%100 + 1
  let m := s/100
  have e : r + 100*m = n := by
    calc
      _ = (s%100 + (s/100)*100)+1 := by dsimp only [r,m]; ac_rfl
      _ = s+1 := congrArg (fun a => a+1) (Nat.mod_add_div' s 100)
      _ = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn)
  change 70*m + 7*r/10 = 7*n/10
  calc
    _ = (7*r + (70*m)*10)/10 := by
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 10), Nat.add_comm]
    _ = (7*r + ((70*10)*m))/10 := by ac_rfl
    _ = (7*r + ((7*100)*m))/10 := rfl
    _ = (7*(r+100*m))/10 := congrArg (fun t => t/10) (by
      calc
        _ = 7*r + 7*(100*m) := congrArg (fun t => 7*r+t) (Nat.mul_assoc 7 100 m)
        _ = _ := (Nat.mul_add 7 r (100*m)).symm)
    _ = _ := by rw [e]

theorem cutoffIndexEnvelope {B times bits n : Nat}
    (hbits : 0 < bits) (hbase : 2 ^ bits ≤ (B+1)^times) (hn : 0 < n) :
    fibN n < (B+1) ^ (times * (7*n/10) / bits + 1) := by
  simpa only [binaryExponent_eq hn] using cutoffPowerEnvelope (n:=n) hbits hbase hn


end WiderFibCore
namespace WiderRatScale

/-- For a positive left Fibonacci value, a certified lower ratio bound permits testing only small scaled front Euler products. -/
theorem scaleGap {C B d X Y a R f g : Nat}
    (hF : 0 < f) (hBound : a * f ≤ R * g)
    (hSmall : C * (R * X) ^ d < B * (a * Y) ^ d) :
    C * (f * X) ^ d < B * (g * Y) ^ d := by
  apply Nat.lt_of_mul_lt_mul_left (a := R ^ d)
  have hs : (a * f) * Y ≤ (R * g) * Y := Nat.mul_le_mul_right Y hBound
  have hp := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hs d)
  calc
    R ^ d * (C * (f * X) ^ d) = f ^ d * (C * (R * X) ^ d) := by
      simp only [Nat.mul_pow]
      calc
        _ = C * (R^d * (f^d * X^d)) := Nat.mul_left_comm _ _ _
        _ = C * (f^d * (R^d * X^d)) := congrArg (fun t=>C*t) (Nat.mul_left_comm _ _ _)
        _ = _ := Nat.mul_left_comm _ _ _
    _ < f ^ d * (B * (a * Y) ^ d) := Nat.mul_lt_mul_of_pos_left hSmall (Nat.pow_pos hF)
    _ = B * ((a * f) * Y) ^ d := by
      simp only [Nat.mul_pow]
      calc
        _ = B * (f^d * (a^d * Y^d)) := Nat.mul_left_comm _ _ _
        _ = B * (a^d * (f^d * Y^d)) := congrArg (fun t=>B*t) (Nat.mul_left_comm _ _ _)
        _ = _ := congrArg (fun t=>B*t) (Nat.mul_assoc _ _ _).symm
    _ ≤ B * ((R * g) * Y) ^ d := hp
    _ = R ^ d * (B * (g * Y) ^ d) := by
      simp only [Nat.mul_pow]
      calc
        _ = B * (R^d * (g^d * Y^d)) := congrArg (fun t=>B*t) (Nat.mul_assoc _ _ _)
        _ = _ := Nat.mul_left_comm _ _ _

theorem contradictScale {B cap d X Y a R f g : Nat}
    (hF : 0 < f) (hBound : a * f ≤ R * g)
    (hTrue : (B+d*cap) * (R * X) ^ d < B * (a * Y) ^ d)
    (hCompatible : B * (g * Y) ^ d ≤ (B+d*cap) * (f * X) ^ d) : False :=
  (Nat.not_lt_of_ge hCompatible) (scaleGap hF hBound hTrue)


end WiderRatScale

namespace WiderResidualData

def Row.smallHi (r : Row) : Nat := if r.forward then 1000000 else 1618034
def Row.smallLo (r : Row) : Nat := if r.forward then 1618033 else 1000000

def Row.cheapGap (r : Row) : Prop :=
  (r.cutoff+r.gapStep*r.cap) *
    (r.smallHi * (WiderEulerCore.numer r.upperPrimes*r.lowerPrimes.prod))^r.gapStep <
  r.cutoff *
    (r.smallLo * (WiderEulerCore.numer r.lowerPrimes*r.upperPrimes.prod))^r.gapStep

instance Row.cheapGapDecidable (r : Row) : Decidable r.cheapGap := by
  unfold Row.cheapGap
  infer_instance

theorem power_from_cutoff (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504)
    (hB : 1001 ≤ r.cutoff) :
    WiderRankFastCutoff.fastFib r.lower < (r.cutoff+1)^(r.cap+1) := by
  have hm := lower_range r hn
  have hm' : r.lower < 2^15 := by omega
  let K := (r.cutoff+1)^100
  have K2 : 2 ≤ K := by
    exact (show 2 ≤ r.cutoff+1 by omega).trans
      (Nat.le_self_pow (by decide : (100:Nat) ≠ 0) (r.cutoff+1))
  have K0 : K ≠ 0 := by omega
  have Klog : 0 < K.log2 := (Nat.le_log2 (k:=1) K0).2 (by simpa only [Nat.pow_one] using K2)
  have base := (Nat.le_log2 K0).1 (Nat.le_refl K.log2)
  have hh := WiderFibCore.cutoffIndexEnvelope (B:=r.cutoff) (times:=100)
    (bits:=K.log2) (n:=r.lower) Klog base hm.1
  rw [WiderRankFastCutoff.seq_eq] at hh
  rw [WiderRankFastCutoff.fastFib_eq hm']
  exact hh

theorem ratio_from_index (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504) :
    r.smallLo * Nat.fib r.upper ≤ r.smallHi * Nat.fib r.lower := by
  have hc := WiderFibCore.ratio24_all r.n (by omega)
  dsimp only [WiderFibCore.ratio24] at hc
  simp only [WiderRankFastCutoff.seq_eq] at hc
  cases e : r.forward with
  | false =>
    simpa only [Row.smallLo,Row.smallHi,Row.upper,Row.lower,e,if_false,Bool.false_eq_true] using hc.2
  | true =>
    simpa only [Row.smallLo,Row.smallHi,Row.upper,Row.lower,e,if_true] using hc.1

theorem gap_from_small (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504) (hg : r.cheapGap) :
    (r.cutoff+r.gapStep*r.cap)*
      (WiderRankFastCutoff.fastFib r.upper*WiderEulerCore.numer r.upperPrimes*r.lowerPrimes.prod)^r.gapStep <
    r.cutoff*
      (WiderRankFastCutoff.fastFib r.lower*WiderEulerCore.numer r.lowerPrimes*r.upperPrimes.prod)^r.gapStep := by
  have hm := lower_range r hn
  have hu := upper_range r hn
  have eg := WiderRankFastCutoff.fastFib_eq (show r.lower < 2^15 by omega)
  have ef := WiderRankFastCutoff.fastFib_eq hu.2
  rw [eg,ef]
  have h := WiderRatScale.scaleGap (C:=r.cutoff+r.gapStep*r.cap) (B:=r.cutoff)
    (d:=r.gapStep) (X:=WiderEulerCore.numer r.upperPrimes*r.lowerPrimes.prod)
    (Y:=WiderEulerCore.numer r.lowerPrimes*r.upperPrimes.prod) (Nat.fib_pos.mpr hu.1)
    (ratio_from_index r hn) hg
  simpa only [Nat.mul_assoc] using h

theorem accepted_of_cheap (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504)
    (hc : 1001 ≤ r.cutoff) (hc4 : r.cutoff % 4 = 1)
    (hl : listOK (WiderRankFastCutoff.fastFib r.lower) r.cutoff r.lowerPrimes)
    (hu : listOK (WiderRankFastCutoff.fastFib r.upper) r.cutoff r.upperPrimes)
    (hC : (WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower)).Coprime
      WiderRankFastCutoff.q1001)
    (hW : WiderRankFastCutoff.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes = true)
    (hg : r.cheapGap) : r.accepted = true := by
  exact decide_eq_true_eq.mpr ⟨hn,hc,hc4,hl,hu,hC,hW,power_from_cutoff r hn hc,gap_from_small r hn hg⟩


end WiderResidualData
namespace WiderFrontRankCore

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


end WiderFrontRankCore

namespace WiderFrontRankCoreAux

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


end WiderFrontRankCoreAux

namespace WiderFrontRankCore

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
  apply WiderFrontRankCoreAux.rank_of_proper_divisors fibN fib_gcd hr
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

end WiderFrontRankCore


namespace WiderFrontRankCore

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


end WiderFrontRankCore

namespace WiderFrontRankCore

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
  apply WiderFrontRankCoreAux.rank_of_factor_deletions fibN Atom fib_gcd exists_atom_dvd hr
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

end WiderFrontRankCore

namespace WiderFrontRankCore
abbrev FDRankRow := Nat × Nat × List (Nat × Nat)
def verifyRankFDBlock (w : Nat) (rows : List FDRankRow) : Bool :=
  rows.all (fun (p,r,L) => checkRankFD p w r L)
theorem verifyRankFDBlock_sound {w : Nat} {rows : List FDRankRow}
    (h : verifyRankFDBlock w rows = true)
    (row : FDRankRow) (hrow : row ∈ rows) (n : Nat) : (row.1 ∣ fibN n ↔ row.2.1 ∣ n) :=
  checkRankFD_sound ((List.all_eq_true.mp h) row hrow) n
end WiderFrontRankCore
namespace WiderFrontRankCore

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

end WiderFrontRankCore

namespace WiderFrontRankCore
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
end WiderFrontRankCore
namespace WiderFrontRankCore

def support1001 (n : Nat) : List Nat :=
  (ranksTo1001.filter (fun r => n % r.r == 0)).map PrimeRankEntry.p

theorem mem_support1001 (p n : Nat) :
    p ∈ support1001 n ↔ Atom p ∧ p ≤ 1001 ∧ p ∣ fibN n := by
  rw [primesTo1001_rank_table]
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    exact ⟨r,(List.mem_filter.mp hr).1,he,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.mem_filter.mp hr).2)⟩
  · rintro ⟨r,hr,he,hd⟩
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩,he⟩

private def ascendingFrom (a : Nat) : List Nat → Bool
  | [] => true
  | b :: l => decide (a < b) && ascendingFrom b l

private theorem ascending_has (l : List Nat) :
    ∀ a, ascendingFrom a l = true → ∀ p ∈ l, a < p := by
  induction l with
  | nil => intro a h p hp; exact False.elim (List.not_mem_nil hp)
  | cons b l ih =>
    intro a h p hp
    simp only [ascendingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact Nat.lt_trans h.1 (ih _ h.2 _ hp)

private theorem ascending_nodup (l : List Nat) :
    ∀ a, ascendingFrom a l = true → (a :: l).Nodup := by
  induction l with
  | nil => intro a h; simp
  | cons b l ih =>
    intro a h
    have H := ascending_has (b::l) a h
    simp only [ascendingFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun ha => (Nat.lt_irrefl _) (H _ ha), ih _ h.2⟩

set_option maxRecDepth 8000 in
private theorem rankAsc : ascendingFrom 0 (ranksTo1001.map PrimeRankEntry.p) = true := rfl

theorem support1001_nodup (n : Nat) : (support1001 n).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map _) (List.nodup_cons.mp (ascending_nodup _ 0 rankAsc)).2

end WiderFrontRankCore

namespace WiderFrontBridge

private theorem seq_eq : ∀ n : Nat, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seq_eq n,seq_eq (n+1)]

private theorem atom_prime (p : Nat) : WiderFrontRankCore.Atom p ↔ p.Prime :=
  Nat.prime_def_lt'.symm

def front (n : Nat) : List Nat := WiderFrontRankCore.support1001 n

theorem frontNodup (n : Nat) : (front n).Nodup :=
  WiderFrontRankCore.support1001_nodup n

theorem frontMem (p m : Nat) :
    p ∈ front m ↔ p.Prime ∧ p ≤ 1001 ∧ p ∣ Nat.fib m := by
  unfold front
  rw [WiderFrontRankCore.mem_support1001, atom_prime, seq_eq]

theorem front_eq (m : Nat) (hm : 0 < m) :
    (Nat.fib m).primeFactors.filter (fun p => p ≤ 1001) = (front m).toFinset := by
  ext p
  simp only [Finset.mem_filter,Nat.mem_primeFactors,List.mem_toFinset,frontMem]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hB⟩
    exact ⟨hp,hB,hd⟩
  · rintro ⟨hp,hB,hd⟩
    exact ⟨⟨hp,hd,Nat.ne_of_gt (Nat.fib_pos.mpr hm)⟩,hB⟩


end WiderFrontBridge

theorem front4501_test : WiderFrontBridge.front 4501 = [13] := by decide +kernel


theorem front4502_test : WiderFrontBridge.front 4502 = [] := by decide +kernel


theorem front4531_test : WiderFrontBridge.front 4531 = [] := by decide +kernel


theorem front4532_test : WiderFrontBridge.front 4532 = [3,43,89,199,307,619] := by decide +kernel

namespace WiderFrontBaseline

open WiderResidualData

def smallRow (n : Nat) (forward : Bool) : Row :=
  ⟨n,1001,forward,WiderFrontBridge.front (if forward then n+1 else n),
    WiderFrontBridge.front (if forward then n else n+1)⟩

def cheap (n : Nat) (forward : Bool) : Bool := decide (smallRow n forward).cheapGap

private theorem lower_mod (r : Row) (hB : r.cutoff = 1001) (p : Nat)
    (hp : p ∈ (Nat.fib r.lower).primeFactors) (hb : r.cutoff < p) :
    p % r.gapStep = r.cutoff % r.gapStep := by
  have hP := Nat.mem_primeFactors.mp hp
  have h5 : 5 < p := by omega
  by_cases hO : r.lower % 2 = 1
  · have h := WiderResidualData.large_prime_fib_mod4 r.lower p hP.1 hP.2.1 h5 hO
    simp only [Row.gapStep,if_pos hO,h,hB]
  · have h := Nat.odd_iff.mp (hP.1.odd_of_ne_two (by omega))
    simp only [Row.gapStep,if_neg hO,h,hB]

theorem cheap_sound {n : Nat} {v : Bool} (hn : 4501 ≤ n ∧ n ≤ 31504) (hh : cheap n v = true) :
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  let r := smallRow n v
  have hp : r.cheapGap := of_decide_eq_true hh
  have hm := WiderResidualData.lower_range r hn
  have hU := WiderResidualData.upper_range r hn
  have eg := WiderRankFastCutoff.fastFib_eq (show r.lower < 2^15 by omega)
  have ef := WiderRankFastCutoff.fastFib_eq hU.2
  have hF : (Nat.fib r.lower).primeFactors.filter (fun p => p ≤ r.cutoff) = r.lowerPrimes.toFinset :=
    WiderFrontBridge.front_eq _ hm.1
  have hE : (Nat.fib r.upper).primeFactors.filter (fun p => p ≤ r.cutoff) = r.upperPrimes.toFinset :=
    WiderFrontBridge.front_eq _ hU.1
  have hSub : r.upperPrimes.toFinset ⊆ (Nat.fib r.upper).primeFactors := by
    rw [← hE]
    exact Finset.filter_subset _ _
  have hB : r.cutoff = 1001 := rfl
  have hPow := WiderResidualData.power_from_cutoff r hn (Nat.le_of_eq hB.symm)
  have lb := WiderPivotEuler.spaced_lower (f:=Nat.fib r.lower) (B:=r.cutoff)
    (d:=r.gapStep) (cap:=r.cap) (L:=r.lowerPrimes) (Nat.fib_pos.mpr hm.1)
    (by omega) (by simpa only [eg] using hPow)
    (WiderFrontBridge.frontNodup _) hF (lower_mod r hB)
  have ub := WiderPivotEuler.upper_from_subset (WiderFrontBridge.frontNodup _) hSub
  have H := WiderPivotEuler.scaled_gap_not_equal
    (f:=Nat.fib r.upper) (g:=Nat.fib r.lower) (B:=r.cutoff) (d:=r.gapStep)
    (cap:=r.cap) (A:=WiderEulerCore.numer r.upperPrimes) (P:=r.upperPrimes.prod)
    (N:=WiderEulerCore.numer r.lowerPrimes) (Q:=r.lowerPrimes.prod)
    ub lb (by simpa only [eg,ef] using WiderResidualData.gap_from_small r hn hp)
  change (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient
  cases e : r.forward with
  | false => simpa [Row.lower,Row.upper,e] using H.symm
  | true => simpa [Row.lower,Row.upper,e] using H

theorem actual4501 : (Nat.fib 4501).totient ≠ (Nat.fib 4502).totient :=
  cheap_sound (v:=true) (by decide) (by decide +kernel)


end WiderFrontBaseline

namespace WiderRankTailCore

def eulerNumer (ps : List Nat) : Nat := (ps.map (fun p=>p-1)).prod
def mass (w : Nat→Nat) (ps : List Nat) : Nat := (ps.map w).sum

theorem weightedEuler (w : Nat→Nat) (Q : Nat) (ps : List Nat)
    (h : ∀ p∈ps,0<p ∧ Q≤w p*p) :
    Q*ps.prod ≤ Q*eulerNumer ps + mass w ps * ps.prod := by
  induction ps with
  | nil => simp [eulerNumer,mass]
  | cons p s ih =>
    have hp := h p List.mem_cons_self
    have g := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    let P:=s.prod
    let T:=eulerNumer s
    let W:=mass w s
    change Q*(p*P) ≤ Q*((p-1)*T)+(w p+W)*(p*P)
    have left : (p-1)*(Q*P) ≤ (p-1)*(Q*T+W*P) := Nat.mul_le_mul_left _ g
    have rem : Q*P ≤ w p*(p*P) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hp.2
    have right : (p-1)*(W*P) ≤ W*(p*P) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (p-1) W,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    calc
      Q*(p*P) = (p-1)*(Q*P)+Q*P := by
        have ep : (p-1).succ=p := by omega
        rw [← Nat.succ_mul,ep]
        ac_rfl
      _ ≤ (p-1)*(Q*T+W*P)+Q*P := Nat.add_le_add_right left _
      _ = Q*((p-1)*T)+(p-1)*(W*P)+Q*P := by rw [Nat.mul_add];ac_rfl
      _ ≤ Q*((p-1)*T)+W*(p*P)+w p*(p*P) :=
        Nat.add_le_add (Nat.add_le_add_left right _) rem
      _ = Q*((p-1)*T)+(w p+W)*(p*P) := by rw [Nat.add_mul];ac_rfl

def lowCount (ps : List Nat) (m : Nat) : Nat :=
  (ps.filter (fun p=>decide (p≤m))).length

def charge (p : Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => (if p≤m then w else 0) + charge p t

def bill (ps : List Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => w*lowCount ps m + bill ps t

def lowerBill (C : Nat→Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (m,w)::t => w*C m + lowerBill C t

theorem sum_add (ps : List Nat) (f g : Nat→Nat) :
    mass (fun p=>f p+g p) ps = mass f ps + mass g ps := by
  induction ps with
  | nil => rfl
  | cons a s ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rw [ih]
    ac_rfl

theorem mass_constant (ps : List Nat) (b : Nat) :
    mass (fun _=>b) ps = b*ps.length := by
  induction ps with
  | nil => simp [mass]
  | cons a s ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [ih,Nat.mul_succ,Nat.add_comm]

theorem mass_threshold (ps : List Nat) (m w : Nat) :
    mass (fun p=>if p≤m then w else 0) ps = w*lowCount ps m := by
  induction ps with
  | nil => simp [mass,lowCount]
  | cons a s ih =>
    by_cases ha : a≤m
    · simp [mass,lowCount,ha,Nat.mul_succ] at *
      rw [ih,Nat.add_comm]
    · simpa [mass,lowCount,ha] using ih

theorem mass_charge (bs : List (Nat×Nat)) (ps : List Nat) :
    mass (fun p=>charge p bs) ps = bill ps bs := by
  induction bs with
  | nil => simpa [charge,bill] using (mass_constant ps 0)
  | cons a t ih =>
    obtain ⟨m,w⟩:=a
    change mass (fun p=>(if p≤m then w else 0)+charge p t) ps =
      w*lowCount ps m+bill ps t
    rw [sum_add,mass_threshold,ih]

theorem bill_le {bs : List (Nat×Nat)} (C : Nat→Nat) (ps : List Nat)
    (h : ∀ m∈bs.map Prod.fst,lowCount ps m≤C m) :
    bill ps bs ≤ lowerBill C bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    obtain ⟨m,w⟩:=a
    have hm := h m (List.mem_map.mpr ⟨(m,w),List.mem_cons_self,rfl⟩)
    have ht : ∀ k∈t.map Prod.fst,lowCount ps k≤C k := by
      intro k hk
      exact h k (List.mem_cons_of_mem _ hk)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (ih ht)

def dyadicBins (b : Nat) : Nat → List (Nat×Nat)
  | 0 => []
  | k+1 => (b+b,2^k) :: dyadicBins (b+b) k

def dyadicWeight (b k p : Nat) : Nat := 1+charge p (dyadicBins b k)

/-- All bins contribute at a boundary point no larger than the first cutoff. -/
theorem dyadicWeight_full (k b p : Nat) (hp : p≤b) : dyadicWeight b k p=2^k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have hb : p≤b+b := Nat.le_trans hp (Nat.le_add_right _ _)
    have H := ih (b+b) hb
    have e : dyadicWeight b (k+1) p = 2^k+dyadicWeight (b+b) k p := by
      simp only [dyadicWeight,dyadicBins,charge,if_pos hb]
      ac_rfl
    rw [e,H,Nat.pow_succ,Nat.mul_two]

/-- Positive p in the tail carries an integer charge of at least Q/p, without any division. -/
theorem dyadicWeight_covers (k b p : Nat) (hp : b≤p) :
    b*2^k ≤ dyadicWeight b k p*p := by
  induction k generalizing b with
  | zero => simpa [dyadicWeight,dyadicBins,charge] using hp
  | succ k ih =>
    by_cases h : p≤b+b
    · have he : dyadicWeight b (k+1) p = 2^(k+1) := by
        have H := dyadicWeight_full k (b+b) p h
        have e : dyadicWeight b (k+1) p = 2^k+dyadicWeight (b+b) k p := by
          simp only [dyadicWeight,dyadicBins,charge,if_pos h]
          ac_rfl
        rw [e,H,Nat.pow_succ,Nat.mul_two]
      rw [he,Nat.mul_comm b]
      exact Nat.mul_le_mul_left _ hp
    · have he : dyadicWeight b (k+1) p = dyadicWeight (b+b) k p := by
        simp [dyadicWeight,dyadicBins,charge,h]
      have hb : b*2^(k+1)=(b+b)*2^k := by rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.mul_add]
      rw [he,hb]
      exact ih (b+b) (Nat.le_of_lt (Nat.lt_of_not_ge h))

theorem dyadicEuler (k b c : Nat) (ps : List Nat) (C : Nat→Nat)
    (hp : ∀ p∈ps,0<p ∧ b≤p)
    (hc : ps.length≤c)
    (hB : ∀ m∈(dyadicBins b k).map Prod.fst,lowCount ps m≤C m) :
    (b*2^k)*ps.prod ≤ (b*2^k)*eulerNumer ps +
      (c+lowerBill C (dyadicBins b k))*ps.prod := by
  have S := weightedEuler (dyadicWeight b k) (b*2^k) ps
    (fun p hpm => ⟨(hp p hpm).1,dyadicWeight_covers k b p (hp p hpm).2⟩)
  have hwt : mass (dyadicWeight b k) ps ≤ c+lowerBill C (dyadicBins b k) := by
    unfold dyadicWeight
    rw [sum_add,mass_constant,mass_charge,Nat.one_mul]
    exact Nat.add_le_add hc (bill_le C ps hB)
  exact Nat.le_trans S (Nat.add_le_add_left (Nat.mul_le_mul_right _ hwt) _)

end WiderRankTailCore



namespace WiderRankTailCore

def ceilCharge (M j : Nat) : Nat := (M+j-1)/j

theorem ceilCharge_sound (M j : Nat) (hj : 0<j) : M≤ceilCharge M j*j := by
  have hmod := Nat.mod_lt (M+j-1) hj
  have hadd := Nat.mod_add_div (M+j-1) j
  unfold ceilCharge
  rw [Nat.mul_comm ((M+j-1)/j)]
  omega

theorem exactPaperTables :
    ((List.range 43).map (fun i => ceilCharge 1000000 (i+1))).sum = 4350018 ∧
    ceilCharge 1000000 44 = 22728 ∧
    2*((List.range 118).map (fun i => ceilCharge 1000000 (i+1))).sum = 10704372 ∧
    ceilCharge 1000000 119 = 8404 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exactK3Margin (q : Nat) (hq : 257≤q) :
    1618033*(90*4350018+21*q*22728) < 18033*(90*1000000*(2*q-1)) := by omega

theorem exactK6Margin (q : Nat) (hq : 572≤q) :
    1618033*(100*10704372+42*q*8404) < 18033*(100*1000000*(2*q-1)) := by omega

end WiderRankTailCore

namespace WiderWheeledAP

def period (s W : Nat) : Nat := W / s.gcd W

theorem period_pos {s W : Nat} (hW : 0 < W) : 0 < period s W :=
  Nat.div_pos (Nat.gcd_le_right s hW) (Nat.gcd_pos_of_pos_right s hW)

theorem step_dvd (s W : Nat) : W ∣ s * period s W := by
  unfold period
  rw [← Nat.mul_div_assoc s (Nat.gcd_dvd_right s W), ← Nat.lcm_eq_mul_div]
  exact Nat.dvd_lcm_right s W

def residues (a s W : Nat) : List Nat :=
  (List.range (period s W)).filter (fun j => (a+s*j).gcd W == 1)

def window (a s W low high : Nat) : List Nat :=
  (residues a s W).flatMap (fun j =>
    WiderRankAPCount.apWindow (a+s*j) (s*period s W) low high)

def count (a s W low high : Nat) : Nat :=
  ((residues a s W).map (fun j =>
    WiderRankAPCount.before (a+s*j) (s*period s W) high -
    WiderRankAPCount.before (a+s*j) (s*period s W) low)).sum

theorem window_length (a s W low high : Nat) :
    (window a s W low high).length = count a s W low high := by
  simp only [window,count,List.length_flatMap,WiderRankAPCount.apWindow_length]

theorem mem_window {a s W lo hi p : Nat} (hs : 0 < s) (hW : 0 < W)
    (hel : p.Coprime W) (hl : lo < p) (hh : p ≤ hi)
    (hAP : ∃ j, p=a+s*j) :
    p ∈ window a s W lo hi := by
  rcases hAP with ⟨j,hj⟩
  let T := period s W
  let i := j % T
  let k := j / T
  have hT : 0 < T := period_pos (s:=s) hW
  have hy : p = (a+s*i)+(s*T)*k := by
    calc
      _ = a+s*j := hj
      _ = a+s*(i+T*k) := congrArg (fun n=>a+s*n) (Nat.mod_add_div j T).symm
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  have hd : W ∣ (s*T)*k := Nat.dvd_trans (step_dvd s W) (Nat.dvd_mul_right (s*T) k)
  have hg : p.gcd W = (a+s*i).gcd W := by
    rw [hy]
    exact Nat.gcd_add_right_left_of_dvd _ hd
  have hi : i ∈ residues a s W := List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ hT),beq_iff_eq.mpr (hg.symm.trans hel)⟩
  exact List.mem_flatMap.mpr
    ⟨i,hi,WiderRankAPCount.apWindow_mem (Nat.mul_pos hs hT) hl hh ⟨k,hy⟩⟩

theorem large_prime_coprime {p W : Nat} (hp : p.Prime) (hb : 1001 < p)
    (hd : W ∣ 30030) : p.Coprime W := by
  refine Nat.Coprime.coprime_dvd_right hd (hp.coprime_iff_not_dvd.mpr ?_)
  intro hf
  change p ∣ (2*3*5*7*11*13 : Nat) at hf
  simp only [hp.dvd_mul] at hf
  rcases hf with (((((ht | ht) | ht) | ht) | ht) | ht) <;>
    have H := Nat.le_of_dvd (by decide) ht <;> omega


end WiderWheeledAP

namespace WiderOrdinaryWheelRankCounts

def ranks (m : Nat) (smooth : List Nat) : List Nat :=
  (WiderSmallDivisor.divs178 m).filter (fun r => decide (r ∉ smooth))

def windows (m r W B x : Nat) : List Nat :=
  let s := WiderRankPositiveAP.step m r
  WiderWheeledAP.window 1 s W B x ++
    WiderWheeledAP.window (WiderRankPositiveAP.minusAnchor m r) s W B x

def apCount (m r W B x : Nat) : Nat :=
  let s := WiderRankPositiveAP.step m r
  let a := WiderRankPositiveAP.minusAnchor m r
  WiderWheeledAP.count 1 s W B x + WiderWheeledAP.count a s W B x

theorem windows_length (m r W B x : Nat) : (windows m r W B x).length = apCount m r W B x := by
  simp only [windows,List.length_append,WiderWheeledAP.window_length,apCount]

theorem in_windows {m r W B x p : Nat} (hr : 0 < r) (hrm : r ∣ m)
    (hp : 1 < p) (hp2 : p % 2 = 1) (hp4 : m % 2 = 1 → p % 4 = 1)
    (hl : B < p) (hh : p ≤ x) (hc : r ∣ p-1 ∨ r ∣ p+1) (hW : 0 < W) (hpW : p.Coprime W) :
    p ∈ windows m r W B x := by
  have hs := WiderRankPositiveAP.step_pos (m:=m) hr
  apply List.mem_append.mpr
  rcases WiderRankPositiveAP.in_two_APs hr hrm hp hp2 hp4 hc with h | h
  · exact Or.inl (WiderWheeledAP.mem_window hs hW hpW hl hh h)
  · exact Or.inr (WiderWheeledAP.mem_window hs hW hpW hl hh h)

def chart (s : List Nat) (m r W B x : Nat) : List Nat :=
  s.filter (fun p => decide (p ∣ Nat.fib r ∧ p ∈ windows m r W B x))

theorem cover_sum {ds s : List Nat} {pool : Nat → List Nat} (hnd : s.Nodup)
    (hc : ∀ p ∈ s, ∃ r ∈ ds, p ∈ pool r) :
    s.length ≤ (ds.map (fun r => (pool r).length)).sum := by
  have hsub : s ⊆ ds.flatMap pool := by
    intro p hp
    exact List.mem_flatMap.mpr (hc p hp)
  have h : s.length ≤ (ds.flatMap pool).length := hnd.length_le_of_subset hsub
  simpa only [List.length_flatMap] using h

private theorem sum_mono {ds : List Nat} {f g : Nat → Nat}
    (h : ∀ r ∈ ds, f r ≤ g r) : (ds.map f).sum ≤ (ds.map g).sum := by
  induction ds with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h r List.mem_cons_self)
      (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

def bound (C : Nat → Nat) (m W B x : Nat) (ds : List Nat) : Nat :=
  min (C m) (min ((ds.map (fun r => min (C r) (apCount m r W B x))).sum)
    (((WiderSmallDivisor.minimalCover ds).map (fun r => apCount m r W B x)).sum))

/-- The min of global cardinality, per-divisor capped AP sum, and
divisibility-minimal AP sum bounds the actual prime list in a prefix window. -/
theorem actual_window_bound {m W B x : Nat} {smooth s : List Nat} {C : Nat → Nat}
    (hm : 0 < m) (hmmax : m < 179*179) (hB : 5 ≤ B) (hW : 0 < W)
    (hnd : s.Nodup)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ Nat.fib m ∧ B < p ∧ p ≤ x)
    (hsW : ∀ p ∈ s, p.Coprime W)
    (hsm : ∀ r ∈ smooth, ∀ p, p.Prime → p ∣ Nat.fib r → p ≤ B)
    (hp4 : ∀ p, p.Prime → p ∣ Nat.fib m → 5 < p → m % 2 = 1 → p % 4 = 1)
    (hcap : ∀ r, 0 < r → ∀ T : List Nat, T.Nodup →
      (∀ p ∈ T, p.Prime ∧ p ∣ Nat.fib r ∧ B < p) → T.length ≤ C r) :
    s.length ≤ bound C m W B x (ranks m smooth) := by
  let ds := ranks m smooth
  have dr : ∀ r ∈ ds, 0 < r ∧ r ∣ m := by
    intro r hr
    exact WiderSmallDivisor.divs178_sound hm (List.mem_filter.mp hr).1
  have hclass : ∀ p ∈ s, ∃ r ∈ ds, p ∣ Nat.fib r ∧ (r ∣ p-1 ∨ r ∣ p+1) := by
    intro p hp
    obtain ⟨hP,hF,hb,_⟩ := hs p hp
    have h5 : 5 < p := by omega
    obtain ⟨r,hr0,hrm,hrp,hres⟩ := WiderFibRankResidue.fib_prime_divisor_index hm hP h5 hF
    have hrN : r ∉ smooth := fun h => (Nat.not_le_of_gt hb) (hsm r h p hP hrp)
    have hrD := (WiderSmallDivisor.divs178_spec (q:=r) hm hmmax).mpr ⟨hr0,hrm⟩
    exact ⟨r,List.mem_filter.mpr ⟨hrD,decide_eq_true_eq.mpr hrN⟩,hrp,hres⟩
  have hw (p r : Nat) (hp : p ∈ s) (hr : r ∈ ds) (hc : r ∣ p-1 ∨ r ∣ p+1) :
      p ∈ windows m r W B x := by
    obtain ⟨hP,hF,hb,hh⟩ := hs p hp
    have h5 : 5 < p := by omega
    exact in_windows (dr r hr).1 (dr r hr).2 hP.one_lt
      (Nat.odd_iff.mp (hP.odd_of_ne_two (by omega))) (hp4 p hP hF h5) hb hh hc hW (hsW p hp)
  have hglobal := hcap m hm s hnd (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.1⟩)
  have hfull : s.length ≤ (ds.map (fun r => min (C r) (apCount m r W B x))).sum := by
    have hcover : ∀ p ∈ s, ∃ r ∈ ds, p ∈ chart s m r W B x := by
      intro p hp
      obtain ⟨r,hr,hd,hc⟩ := hclass p hp
      exact ⟨r,hr,List.mem_filter.mpr ⟨hp,decide_eq_true_eq.mpr ⟨hd,hw p r hp hr hc⟩⟩⟩
    refine (cover_sum hnd hcover).trans (sum_mono ?_)
    intro r hr
    have ht : (chart s m r W B x).Nodup := hnd.filter _
    have hq (p : Nat) (hp : p ∈ chart s m r W B x) :
        p ∈ s ∧ p ∣ Nat.fib r ∧ p ∈ windows m r W B x := by
      obtain ⟨hpM,hpT⟩ := List.mem_filter.mp hp
      exact ⟨hpM,(decide_eq_true_eq.mp hpT).1,(decide_eq_true_eq.mp hpT).2⟩
    have useCap := hcap r (dr r hr).1 (chart s m r W B x) ht (fun p hp =>
      ⟨(hs p (hq p hp).1).1,(hq p hp).2.1,(hs p (hq p hp).1).2.2.1⟩)
    have useWin := ht.length_le_of_subset (fun p hp => (hq p hp).2.2)
    rw [windows_length] at useWin
    exact Nat.le_min.mpr ⟨useCap,useWin⟩
  have hmCover : ∀ p ∈ s, ∃ r ∈ WiderSmallDivisor.minimalCover ds, p ∈ windows m r W B x := by
    intro p hp
    obtain ⟨r,hr,_,hc⟩ := hclass p hp
    obtain ⟨u,hu,hd⟩ := WiderSmallDivisor.minimalCover_complete ds r hr
    have hu0 := WiderSmallDivisor.minimalCover_sound hu
    exact ⟨u,hu,hw p u hp hu0 (hc.elim (fun h => Or.inl (hd.trans h)) (fun h => Or.inr (hd.trans h)))⟩
  have hmin := cover_sum hnd hmCover
  simp only [windows_length] at hmin
  exact Nat.le_min.mpr ⟨hglobal,Nat.le_min.mpr ⟨hfull,hmin⟩⟩


end WiderOrdinaryWheelRankCounts

namespace WiderWheeledDyadicEuler

open Finset WiderRankTailCore

def cap1001 (r : Nat) : Nat := (100*(7*r/10))/996

theorem fib_cap1001 {r : Nat} (hr : 0 < r) : Nat.fib r < 1002^(cap1001 r+1) := by
  have hh := WiderFibCore.cutoffIndexEnvelope (B:=1001) (times:=100) (bits:=996) (n:=r)
    (by decide) (by decide +kernel) hr
  rw [WiderRankFastCutoff.seq_eq] at hh
  exact hh

theorem list_cap1001 (r : Nat) (hr : 0 < r) (xs : List Nat) (hx : xs.Nodup)
    (h : ∀ p ∈ xs, p.Prime ∧ p ∣ Nat.fib r ∧ 1001 < p) : xs.length ≤ cap1001 r := by
  let U := xs.toFinset
  have hSub : U ⊆ (Nat.fib r).primeFactors := by
    intro p hp
    have q := h p (List.mem_toFinset.mp hp)
    exact Nat.mem_primeFactors.mpr ⟨q.1,q.2.1,Nat.ne_of_gt (Nat.fib_pos.mpr hr)⟩
  have hProdDvd : (∏ p ∈ U,p) ∣ Nat.fib r :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _)
  have hP : (1002:Nat)^U.card ≤ ∏ p ∈ U,p :=
    Finset.pow_card_le_prod U id 1002 (fun p hp => Nat.succ_le_of_lt (h p (List.mem_toFinset.mp hp)).2.2)
  have hL := hP.trans_lt ((Nat.le_of_dvd (Nat.fib_pos.mpr hr) hProdDvd).trans_lt (fib_cap1001 hr))
  have hC : U.card ≤ cap1001 r :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (1002:Nat))).mp hL)
  simpa only [U,List.toFinset_card_of_nodup hx] using hC

def smooth1001Entries : List (Nat×List Nat) :=
  [(1,[]),
   (2,[]),
   (3,[2]),
   (4,[3]),
   (5,[5]),
   (6,[2,2,2]),
   (7,[13]),
   (8,[3,7]),
   (9,[2,17]),
   (10,[5,11]),
   (11,[89]),
   (12,[2,2,2,2,3,3]),
   (13,[233]),
   (14,[13,29]),
   (15,[2,5,61]),
   (16,[3,7,47]),
   (18,[2,2,2,17,19]),
   (19,[37,113]),
   (20,[3,5,11,41]),
   (21,[2,13,421]),
   (22,[89,199]),
   (24,[2,2,2,2,2,3,3,7,23]),
   (26,[233,521]),
   (27,[2,17,53,109]),
   (28,[3,13,29,281]),
   (30,[2,2,2,5,11,31,61]),
   (36,[2,2,2,2,3,3,3,17,19,107]),
   (42,[2,2,2,13,29,211,421]),
   (44,[3,43,89,199,307]),
   (88,[3,7,43,89,199,263,307,881,967])]

def smooth1001 : List Nat := smooth1001Entries.map Prod.fst

private def dataOK (a : Nat × List Nat) : Bool :=
  decide (a.1 < 2^15) && (WiderRankFastCutoff.fastFib a.1 == a.2.prod) &&
    a.2.all (fun p => decide (0 < p ∧ p ≤ 1001))

set_option maxRecDepth 60000 in
private theorem all_smooth : smooth1001Entries.all dataOK = true := by decide +kernel


private theorem divisor_of_factor {p : Nat} (hp : p.Prime) (L : List Nat)
    (h : p ∣ L.prod) : ∃ q ∈ L, p ∣ q := by
  induction L with
  | nil =>
    rw [List.prod_nil] at h
    exact (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | cons a s ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hs
    · exact ⟨a,List.mem_cons_self,ha⟩
    · obtain ⟨q,hq,hd⟩ := ih hs
      exact ⟨q,List.mem_cons_of_mem _ hq,hd⟩

theorem smooth_safe (r : Nat) (hr : r ∈ smooth1001) (p : Nat)
    (hp : p.Prime) (hpf : p ∣ Nat.fib r) : p ≤ 1001 := by
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hr
  have hv := (List.all_eq_true.mp all_smooth) e he
  simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hF := (WiderRankFastCutoff.fastFib_eq hv.1.1).symm.trans hv.1.2
  have hDiv : p ∣ e.2.prod := by
    rw [← hF,eq]
    exact hpf
  obtain ⟨q,hq,hd⟩ := divisor_of_factor hp _ hDiv
  have hz := decide_eq_true_eq.mp ((List.all_eq_true.mp hv.2) q hq)
  exact (Nat.le_of_dvd hz.1 hd).trans hz.2

def prefixBudget (m W x : Nat) : Nat :=
  WiderOrdinaryWheelRankCounts.bound cap1001 m W 1001 x (WiderOrdinaryWheelRankCounts.ranks m smooth1001)

def totalBudget (m W k : Nat) : Nat :=
  cap1001 m + lowerBill (prefixBudget m W) (dyadicBins 1001 k)

private theorem eulerScaledLower {q cap A P T phiD : Nat} (hp : 0 < P)
    (he : phiD * P = A * T) (ht : q * P ≤ q * T + cap * P) :
    q * A ≤ q * phiD + cap * A := by
  apply Nat.le_of_mul_le_mul_right ?_ hp
  calc
    (q * A) * P = A * (q * P) := by ac_rfl
    _ ≤ A * (q * T + cap * P) := Nat.mul_le_mul_left _ ht
    _ = q * (A * T) + (cap * A) * P := by rw [Nat.mul_add]; ac_rfl
    _ = (q * phiD + cap * A) * P := by rw [← he, Nat.add_mul]; ac_rfl

theorem dyadic_lower {m W k : Nat} {L : List Nat} (hm : 0 < m) (hmmax : m < 179*179)
    (hW : 0 < W) (hWDiv : W ∣ 30030) (hnd : L.Nodup) (hFront : (Nat.fib m).primeFactors.filter (fun p => p ≤ 1001) = L.toFinset)
    (hp4 : ∀ p, p.Prime → p ∣ Nat.fib m → 5 < p → m % 2 = 1 → p % 4 = 1) :
    (1001*2^k)*(Nat.fib m*WiderEulerCore.numer L) ≤
      (1001*2^k)*((Nat.fib m).totient*L.prod) + totalBudget m W k*(Nat.fib m*WiderEulerCore.numer L) := by
  let f := Nat.fib m
  let S := WiderPivotEuler.rest f L
  let t := S.toList
  have hsub : L.toFinset ⊆ f.primeFactors := by
    rw [← hFront]
    exact Finset.filter_subset _ _
  have hRest : S = f.primeFactors.filter (fun p => ¬ p ≤ 1001) := by
    change WiderPivotEuler.rest f L = _
    unfold WiderPivotEuler.rest
    rw [← hFront]
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp,hq⟩ => ⟨hp,fun he => hq ⟨hp,he⟩⟩,fun ⟨hp,hq⟩ => ⟨hp,fun he => hq he.2⟩⟩
  have hpt (p : Nat) (hp : p ∈ t) : p.Prime ∧ p ∣ f ∧ 1001 < p := by
    have q : p ∈ S := Finset.mem_toList.mp hp
    rw [hRest] at q
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp q
    exact ⟨Nat.prime_of_mem_primeFactors h1,Nat.dvd_of_mem_primeFactors h1,Nat.lt_of_not_ge h2⟩
  have hndT : t.Nodup := S.nodup_toList
  have hLen := list_cap1001 m hm t hndT hpt
  have hPos : ∀ p ∈ t, 0 < p ∧ 1001 ≤ p := fun p hp => ⟨(hpt p hp).1.pos,(hpt p hp).2.2.le⟩
  have hBy (x : Nat) : lowCount t x ≤ prefixBudget m W x := by
    apply WiderOrdinaryWheelRankCounts.actual_window_bound hm hmmax (by decide) hW (hndT.filter _)
    · intro p hp
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hp
      obtain ⟨hP,hF,hLo⟩ := hpt p h1
      exact ⟨hP,hF,hLo,decide_eq_true_eq.mp h2⟩
    · intro p hp
      have h := hpt p (List.mem_filter.mp hp).1
      exact WiderWheeledAP.large_prime_coprime h.1 h.2.2 hWDiv
    · exact smooth_safe
    · exact hp4
    · exact list_cap1001
  have hEuler := dyadicEuler k 1001 (cap1001 m) t (prefixBudget m W) hPos hLen (fun x _ => hBy x)
  have eP : WiderPivotEuler.thirdProduct f L = t.prod := by
    change (∏ p ∈ S,p) = t.prod
    exact (Finset.prod_toList S).symm
  have eN : WiderPivotEuler.thirdNumer f L = WiderRankTailCore.eulerNumer t := by
    change (∏ p ∈ S,(p-1)) = (t.map (fun p : Nat => p-1)).prod
    exact (Finset.prod_map_toList S (fun p : Nat => p-1)).symm
  rw [← eP,← eN] at hEuler
  exact eulerScaledLower (WiderPivotEuler.rest_pos f L) (WiderPivotEuler.euler_identity hnd hsub) hEuler


end WiderWheeledDyadicEuler

namespace WiderWheeledComparison

open WiderResidualData

def finiteGap (r : Row) (W k : Nat) : Prop :=
  let Q := 1001*2^k
  let U := r.smallHi * WiderEulerCore.numer r.upperPrimes * r.lowerPrimes.prod
  let L := r.smallLo * WiderEulerCore.numer r.lowerPrimes * r.upperPrimes.prod
  Q*U + WiderWheeledDyadicEuler.totalBudget r.lower W k * L < Q*L

instance (r : Row) (W k : Nat) : Decidable (finiteGap r W k) := by
  unfold finiteGap
  infer_instance

def cheap (n : Nat) (v : Bool) (W k : Nat) : Bool :=
  decide (finiteGap (WiderFrontBaseline.smallRow n v) W k)

theorem sound {n W k : Nat} {v : Bool} (hn : 4501 ≤ n ∧ n ≤ 31504)
    (hW : 0 < W) (hDiv : W ∣ 30030) (h : cheap n v W k = true) :
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  let r := WiderFrontBaseline.smallRow n v
  have hm := WiderResidualData.lower_range r hn
  have hU := WiderResidualData.upper_range r hn
  have hFL : (Nat.fib r.lower).primeFactors.filter (fun p => p ≤ 1001) = r.lowerPrimes.toFinset :=
    WiderFrontBridge.front_eq _ hm.1
  have hFU : (Nat.fib r.upper).primeFactors.filter (fun p => p ≤ 1001) = r.upperPrimes.toFinset :=
    WiderFrontBridge.front_eq _ hU.1
  have hSub : r.upperPrimes.toFinset ⊆ (Nat.fib r.upper).primeFactors := by
    rw [← hFU]
    exact Finset.filter_subset _ _
  have hl := WiderWheeledDyadicEuler.dyadic_lower (m:=r.lower) (W:=W) (k:=k)
    (L:=r.lowerPrimes) hm.1 hm.2 hW hDiv (WiderFrontBridge.frontNodup _) hFL
    (WiderResidualData.large_prime_fib_mod4 r.lower)
  have hu := WiderPivotEuler.upper_from_subset (WiderFrontBridge.frontNodup _) hSub
  have hg : finiteGap r W k := of_decide_eq_true h
  have H := WiderFibFiniteGap.ratioSeparated
    (fu:=Nat.fib r.upper) (fv:=Nat.fib r.lower)
    (nu:=WiderEulerCore.numer r.upperPrimes) (nv:=WiderEulerCore.numer r.lowerPrimes)
    (du:=r.upperPrimes.prod) (dv:=r.lowerPrimes.prod)
    (eu:=(Nat.fib r.upper).totient) (ev:=(Nat.fib r.lower).totient)
    (Q:=1001*2^k) (budget:=WiderWheeledDyadicEuler.totalBudget r.lower W k)
    (alpha:=r.smallLo) (beta:=r.smallHi)
    (Nat.fib_pos.mpr hU.1) (WiderResidualData.ratio_from_index r hn) hu hl hg
  change (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient
  cases e : r.forward with
  | false => simpa [Row.lower,Row.upper,e] using H.symm
  | true => simpa [Row.lower,Row.upper,e] using H

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem wheel30_actual4531 : (Nat.fib 4531).totient ≠ (Nat.fib 4532).totient :=
  sound (v:=true) (W:=30) (k:=5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)


end WiderWheeledComparison

namespace WiderH2Route

def wheelOf : Nat → Nat
  | 0 => 1
  | 1 => 30
  | 2 => 210
  | 3 => 2310
  | 4 => 30030
  | _ => 0

private theorem wheel_valid (i : Nat) (h : wheelOf i ≠ 0) :
    0 < wheelOf i ∧ wheelOf i ∣ 30030 := by
  have hr : i < 5 := by
    by_contra hi
    have e : i = i-5+5 := by omega
    have zz : wheelOf (i-5+5) = 0 := rfl
    exact h ((congrArg wheelOf e).trans zz)
  have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def check (n route : Nat) : Bool :=
  if route < 2 then WiderFrontBaseline.cheap n (route==0)
  else
    let z := route-2
    let W := wheelOf (z/32)
    (W != 0) && WiderWheeledComparison.cheap n (z%2==0) W (z%32/2+1)

theorem check_sound {n route : Nat} (hn : 4501 ≤ n ∧ n ≤ 31504) (h : check n route = true) :
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  by_cases hB : route < 2
  · exact WiderFrontBaseline.cheap_sound hn (by simpa only [check,if_pos hB] using h)
  · rw [check,if_neg hB] at h
    have gates := Bool.and_eq_true_iff.mp h
    have W0 : wheelOf ((route-2)/32) ≠ 0 := bne_iff_ne.mp gates.1
    obtain ⟨hW,hDiv⟩ := wheel_valid ((route-2)/32) W0
    exact WiderWheeledComparison.sound hn hW hDiv gates.2

def checkOrResidual (n route : Nat) : Bool := (route==255) || check n route

theorem checkOrResidual_sound {n route : Nat} (hn : 4501 ≤ n ∧ n ≤ 31504)
    (h : checkOrResidual n route = true) :
    route=255 ∨ (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  unfold checkOrResidual at h
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · exact Or.inl (beq_iff_eq.mp hl)
  · exact Or.inr (check_sound hn hr)

def byteAt (packed i : Nat) : Nat := (packed / 256^i) % 256

def verifyBlock (base width packed : Nat) : Bool :=
  (List.range width).all (fun i => checkOrResidual (base+i) (byteAt packed i))

theorem block_sound {base width packed : Nat} (hl : 4501 ≤ base)
    (hu : base+width ≤ 31505) (h : verifyBlock base width packed = true) :
    ∀ i, i < width → byteAt packed i=255 ∨
      (Nat.fib (base+i)).totient ≠ (Nat.fib (base+i+1)).totient := by
  unfold verifyBlock at h
  intro i hi
  exact checkOrResidual_sound (by omega) ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))


end WiderH2Route

namespace WiderOneResidual

open WiderResidualData

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

private def quickList (f cut : Nat) (L : List Nat) : Bool :=
  decide L.Nodup && L.all (fun p => (isPrimeTD p && decide (p ≤ cut)) && (f % p == 0))

private theorem quickList_sound {f cut : Nat} {L : List Nat} (h : quickList f cut L = true) :
    WiderResidualData.listOK f cut L := by
  simp only [quickList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro p hp
  obtain ⟨⟨hP,hCut⟩,hD⟩ := h.2 p hp
  exact decide_eq_true_eq.mpr ⟨prime_of_td hP,Nat.dvd_of_mod_eq_zero hD,hCut⟩

end WiderOneResidual

namespace WiderResidualBatch

open WiderResidualData

private def primeLists (r : Row) : Bool :=
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.lower) r.cutoff r.lowerPrimes &&
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.upper) r.cutoff r.upperPrimes

private def smallCoprime (r : Row) : Prop :=
  (WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower)).Coprime
    WiderRankFastCutoff.q1001

private instance (r : Row) : Decidable (smallCoprime r) := by unfold smallCoprime; infer_instance

private def wheeled (r : Row) : Bool :=
  WiderRankFastCutoff.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes

theorem certifiedRow (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504)
    (hcut : 1001 ≤ r.cutoff) (hfour : r.cutoff % 4 = 1)
    (hP : primeLists r = true) (hC : smallCoprime r) (hW : wheeled r = true) (hG : r.cheapGap) :
    (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient := by
  unfold primeLists at hP
  obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp hP
  have hl := WiderOneResidual.quickList_sound hL
  have hu := WiderOneResidual.quickList_sound hU
  exact WiderResidualData.row_sound r
    (WiderResidualData.accepted_of_cheap r hn hcut hfour hl hu hC hW hG)
    WiderResidualData.large_prime_fib_mod4



private def staticBounds (r : Row) : Bool :=
  decide ((4501 ≤ r.n ∧ r.n ≤ 31504) ∧ 1001 ≤ r.cutoff ∧ r.cutoff % 4 = 1)

theorem allCertified (rs : List Row)
    (hB : rs.all staticBounds = true)
    (hP : rs.all primeLists = true)
    (hC : rs.all (fun r => decide (smallCoprime r)) = true)
    (hW : rs.all wheeled = true)
    (hG : rs.all (fun r => decide r.cheapGap) = true) :
    ∀ n ∈ rs.map Row.n, (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  intro n hn
  obtain ⟨r,hr,e⟩ := List.mem_map.mp hn
  subst n
  have b : (4501 ≤ r.n ∧ r.n ≤ 31504) ∧ 1001 ≤ r.cutoff ∧ r.cutoff % 4 = 1 :=
    of_decide_eq_true ((List.all_eq_true.mp hB) r hr)
  exact certifiedRow r b.1 b.2.1 b.2.2
    ((List.all_eq_true.mp hP) r hr)
    (of_decide_eq_true ((List.all_eq_true.mp hC) r hr))
    ((List.all_eq_true.mp hW) r hr)
    (of_decide_eq_true ((List.all_eq_true.mp hG) r hr))



structure Packet where
  indices : List Nat
  sound : ∀ n ∈ indices, (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient

def unite (A B : Packet) : Packet :=
  ⟨A.indices++B.indices, fun n hn =>
    (List.mem_append.mp hn).elim (A.sound n) (B.sound n)⟩

def emptyPacket : Packet := ⟨[], fun _n hn => (List.not_mem_nil hn).elim⟩

def rows0 : List Row := [
  ⟨6223,31237,false,[13, 97, 1777, 5333, 27941],[3, 7, 47, 2333]⟩,
  ⟨6229,12125,true,[5, 11, 13, 29, 71, 179, 911, 1069],[]⟩,
  ⟨6236,79581,true,[2, 13, 17, 53, 89, 109, 197, 421, 593, 2269, 4157, 4373, 12473, 19441, 19801, 38933],[3, 3119]⟩,
  ⟨6344,8365,true,[2, 5, 17, 53, 61, 109],[3, 7, 103, 233, 487, 521, 4513, 4759, 6343]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds0 : rows0.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes0 : rows0.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri0 : rows0.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0 : rows0.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap0 : rows0.all (fun r => decide r.cheapGap) = true := by decide +kernel

def packet0 : Packet :=
  ⟨rows0.map Row.n, allCertified rows0 bounds0 primes0 copri0 wheel0 gap0⟩
def rows1 : List Row := [
  ⟨6391,56353,false,[13, 89, 11621],[3, 7, 67, 563, 1597, 3571, 5641, 18049, 23971]⟩,
  ⟨6524,55513,true,[2, 5, 17, 61, 173, 2089, 3001, 6961, 20357, 36017, 40193],[3, 13, 29, 281, 13049]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds1 : rows1.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes1 : rows1.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri1 : rows1.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1 : rows1.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap1 : rows1.all (fun r => decide r.cheapGap) = true := by decide +kernel

def packet1 : Packet :=
  ⟨rows1.map Row.n, allCertified rows1 bounds1 primes1 copri1 wheel1 gap1⟩
def rows2 : List Row := [
  ⟨6644,104549,false,[3, 43, 89, 199, 307, 1511, 5737, 46507],[2, 5, 61, 2657, 8861, 104549]⟩,
  ⟨6665,65745,false,[5, 557, 2417, 21701],[2, 89, 199, 809, 7879, 9901, 19801]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds2 : rows2.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes2 : rows2.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri2 : rows2.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel2 : rows2.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap2 : rows2.all (fun r => decide r.cheapGap) = true := by decide +kernel

def packet2 : Packet :=
  ⟨rows2.map Row.n, allCertified rows2 bounds2 primes2 copri2 wheel2 gap2⟩

def residual : Packet := (unite packet0 (unite packet1 packet2))

end WiderResidualBatch

namespace WiderH2VerifiedChunk

def markerOK (base width packed : Nat) (later : List Nat) : Bool :=
  (List.range width).all (fun i =>
    if WiderH2Route.byteAt packed i = 255 then decide (base+i ∈ later) else true)

theorem sound {base width packed : Nat} {later : List Nat}
    (hl : 4501 ≤ base) (hu : base+width ≤ 31505)
    (hc : WiderH2Route.verifyBlock base width packed = true)
    (hm : markerOK base width packed later = true)
    (hR : ∀ n ∈ later, (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient) :
    ∀ i, i < width → (Nat.fib (base+i)).totient ≠ (Nat.fib (base+i+1)).totient := by
  intro i hi
  rcases WiderH2Route.block_sound hl hu hc i hi with hMark | hProof
  · unfold markerOK at hm
    have hM := (List.all_eq_true.mp hm) i (List.mem_range.mpr hi)
    rw [if_pos hMark] at hM
    exact hR (base+i) (of_decide_eq_true hM)
  · exact hProof


end WiderH2VerifiedChunk



namespace WiderH2WindowProd

def Claim (l h : Nat) : Prop := ∀ n, l ≤ n → n ≤ h →
  (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient

theorem glue {a b c : Nat} (L : Claim a b) (R : Claim (b+1) c) : Claim a c := by
  intro n hl hh
  by_cases h : n ≤ b
  · exact L n hl h
  · exact R n (by omega) hh


def word6197 : Nat := 1766847590928497918548728846478078926047064320542906161150183646049665029
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6197 : WiderH2Route.verifyBlock 6197 32 word6197 = true := by decide +kernel
private theorem marked6197 : WiderH2VerifiedChunk.markerOK 6197 32 word6197 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6197 : Claim 6197 6228 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6197 marked6197
    WiderResidualBatch.residual.sound (n-6197) (by omega)
  have hn : 6197+(n-6197)=n := by omega
  simpa only [hn] using h

def word6229 : Nat := 1766874024726658418363132129449171659167218360145608063196518939313046783
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6229 : WiderH2Route.verifyBlock 6229 32 word6229 = true := by decide +kernel
private theorem marked6229 : WiderH2VerifiedChunk.markerOK 6229 32 word6229 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6229 : Claim 6229 6260 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6229 marked6229
    WiderResidualBatch.residual.sound (n-6229) (by omega)
  have hn : 6229+(n-6229)=n := by omega
  simpa only [hn] using h

def word6261 : Nat := 55321810972369473443003399511909171033898872715977669249960806715555840
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6261 : WiderH2Route.verifyBlock 6261 32 word6261 = true := by decide +kernel
private theorem marked6261 : WiderH2VerifiedChunk.markerOK 6261 32 word6261 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6261 : Claim 6261 6292 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6261 marked6261
    WiderResidualBatch.residual.sound (n-6261) (by omega)
  have hn : 6261+(n-6261)=n := by omega
  simpa only [hn] using h

def word6293 : Nat := 1766847065189766746015708542403882108949902053818951325473608889140510725
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6293 : WiderH2Route.verifyBlock 6293 32 word6293 = true := by decide +kernel
private theorem marked6293 : WiderH2VerifiedChunk.markerOK 6293 32 word6293 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6293 : Claim 6293 6324 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6293 marked6293
    WiderResidualBatch.residual.sound (n-6293) (by omega)
  have hn : 6293+(n-6293)=n := by omega
  simpa only [hn] using h

def word6325 : Nat := 7067415219069871205741262585615938369051007094554738728115321864097628416
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6325 : WiderH2Route.verifyBlock 6325 32 word6325 = true := by decide +kernel
private theorem marked6325 : WiderH2VerifiedChunk.markerOK 6325 32 word6325 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6325 : Claim 6325 6356 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6325 marked6325
    WiderResidualBatch.residual.sound (n-6325) (by omega)
  have hn : 6325+(n-6325)=n := by omega
  simpa only [hn] using h

def word6357 : Nat := 34508732145328958363263568662519243354704935841237884414766184157741056
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6357 : WiderH2Route.verifyBlock 6357 32 word6357 = true := by decide +kernel
private theorem marked6357 : WiderH2VerifiedChunk.markerOK 6357 32 word6357 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6357 : Claim 6357 6388 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6357 marked6357
    WiderResidualBatch.residual.sound (n-6357) (by omega)
  have hn : 6357+(n-6357)=n := by omega
  simpa only [hn] using h

def word6389 : Nat := 1766847066423920272415431188845497219701808894193396494739158211101655041
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6389 : WiderH2Route.verifyBlock 6389 32 word6389 = true := by decide +kernel
private theorem marked6389 : WiderH2VerifiedChunk.markerOK 6389 32 word6389 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6389 : Claim 6389 6420 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6389 marked6389
    WiderResidualBatch.residual.sound (n-6389) (by omega)
  have hn : 6389+(n-6389)=n := by omega
  simpa only [hn] using h

def word6421 : Nat := 2724478200848220124182313098754748484812145648306597982509972406397552297216
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6421 : WiderH2Route.verifyBlock 6421 32 word6421 = true := by decide +kernel
private theorem marked6421 : WiderH2VerifiedChunk.markerOK 6421 32 word6421 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6421 : Claim 6421 6452 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6421 marked6421
    WiderResidualBatch.residual.sound (n-6421) (by omega)
  have hn : 6421+(n-6421)=n := by omega
  simpa only [hn] using h

def word6453 : Nat := 48312224838910183922066724500453322677410208926792289888323764744159232
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6453 : WiderH2Route.verifyBlock 6453 32 word6453 = true := by decide +kernel
private theorem marked6453 : WiderH2VerifiedChunk.markerOK 6453 32 word6453 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6453 : Claim 6453 6484 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6453 marked6453
    WiderResidualBatch.residual.sound (n-6453) (by omega)
  have hn : 6453+(n-6453)=n := by omega
  simpa only [hn] using h

def word6485 : Nat := 1794454052222433558487401896846272810268303100838900326631052143669739535
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6485 : WiderH2Route.verifyBlock 6485 32 word6485 = true := by decide +kernel
private theorem marked6485 : WiderH2VerifiedChunk.markerOK 6485 32 word6485 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6485 : Claim 6485 6516 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6485 marked6485
    WiderResidualBatch.residual.sound (n-6485) (by omega)
  have hn : 6485+(n-6485)=n := by omega
  simpa only [hn] using h

def word6517 : Nat := 1819852638481420683188863751709605743661887690828839167769161575052272207104
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6517 : WiderH2Route.verifyBlock 6517 32 word6517 = true := by decide +kernel
private theorem marked6517 : WiderH2VerifiedChunk.markerOK 6517 32 word6517 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6517 : Claim 6517 6548 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6517 marked6517
    WiderResidualBatch.residual.sound (n-6517) (by omega)
  have hn : 6517+(n-6517)=n := by omega
  simpa only [hn] using h

def word6549 : Nat := 34508732145329106153296444910649371391714113382475047653936855804608512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6549 : WiderH2Route.verifyBlock 6549 32 word6549 = true := by decide +kernel
private theorem marked6549 : WiderH2VerifiedChunk.markerOK 6549 32 word6549 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6549 : Claim 6549 6580 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6549 marked6549
    WiderResidualBatch.residual.sound (n-6549) (by omega)
  have hn : 6549+(n-6549)=n := by omega
  simpa only [hn] using h

def word6581 : Nat := 1766847066835308965948823482320061150821647071298357791569343041650491397
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6581 : WiderH2Route.verifyBlock 6581 32 word6581 = true := by decide +kernel
private theorem marked6581 : WiderH2VerifiedChunk.markerOK 6581 32 word6581 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6581 : Claim 6581 6612 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6581 marked6581
    WiderResidualBatch.residual.sound (n-6581) (by omega)
  have hn : 6581+(n-6581)=n := by omega
  simpa only [hn] using h

def word6613 : Nat := 115350377498083199547573440206711907442271068302580526177258146189938375262464
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6613 : WiderH2Route.verifyBlock 6613 32 word6613 = true := by decide +kernel
private theorem marked6613 : WiderH2VerifiedChunk.markerOK 6613 32 word6613 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6613 : Claim 6613 6644 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6613 marked6613
    WiderResidualBatch.residual.sound (n-6613) (by omega)
  have hn : 6613+(n-6613)=n := by omega
  simpa only [hn] using h

def word6645 : Nat := 6901746758166899852224007977456454523581383374995749745118828405260288
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6645 : WiderH2Route.verifyBlock 6645 32 word6645 = true := by decide +kernel
private theorem marked6645 : WiderH2VerifiedChunk.markerOK 6645 32 word6645 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6645 : Claim 6645 6676 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6645 marked6645
    WiderResidualBatch.residual.sound (n-6645) (by omega)
  have hn : 6645+(n-6645)=n := by omega
  simpa only [hn] using h

def word6677 : Nat := 1766847910156382038862701024542274561443590715122888888401079709579935745
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6677 : WiderH2Route.verifyBlock 6677 32 word6677 = true := by decide +kernel
private theorem marked6677 : WiderH2VerifiedChunk.markerOK 6677 32 word6677 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6677 : Claim 6677 6708 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6677 marked6677
    WiderResidualBatch.residual.sound (n-6677) (by omega)
  have hn : 6677+(n-6677)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 6197 6708 := (glue (glue (glue (glue interval6197 interval6229) (glue interval6261 interval6293)) (glue (glue interval6325 interval6357) (glue interval6389 interval6421))) (glue (glue (glue interval6453 interval6485) (glue interval6517 interval6549)) (glue (glue interval6581 interval6613) (glue interval6645 interval6677))))

#print axioms covered
end WiderH2WindowProd
