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
  | zero => simpa using (zero_pow (show p≠0 from (Fact.out : p.Prime).ne_zero) : (0 : ZMod p)^p=0)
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

#print axioms omega_fib_pair
#print axioms fib_prime_neighbors
#print axioms fib_prime_divisor_index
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

#print axioms fib_new_p_AP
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

#print axioms divs178_spec
#print axioms minimalCover_complete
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

#print axioms before_spec
#print axioms apWindow_mem
#print axioms apWindow_count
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

#print axioms dvd_apWheelTree
#print axioms no_factor_in_checked_bucket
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

#print axioms actualDivs29204
#print axioms actualAPCount29204
#print axioms actualWheelSample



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

#print axioms ratioSeparated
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

#print axioms in_two_APs
#print axioms step_pos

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

#print axioms survivesMany
#print axioms divisor_survives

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

#print axioms eligible_two_APs
#print axioms below_cutoff_in_AP_window
#print axioms actual_fib9_eligible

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

#print axioms checked_progression_empty
#print axioms no_missing
#print axioms exact_small_support
#print axioms exact_F21_wheels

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

def row4532 : List Nat := [3, 43, 89, 199, 307, 619, 1031]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem actual4532_wheel : checks 4532 64 1001 12001 30030 row4532 = true := by decide +kernel

set_option maxRecDepth 60000 in
theorem actual4532_lcm_coprime :
    (WiderRankStripped.stripMany 64 row4532 (fastFib 4532)).Coprime q1001 := by decide +kernel

set_option maxRecDepth 60000 in
theorem actual4532_prime_list :
    row4532.all (fun p => decide (p.Prime ∧ p ∣ fastFib 4532 ∧ p ≤ 12001)) = true := by decide +kernel

theorem actual4532_small_support :
    ((Nat.fib 4532).primeFactors.filter (fun p => p ≤ 12001)) = row4532.toFinset := by
  have hFast : fastFib 4532 = Nat.fib 4532 := fastFib_eq (by decide)
  have hOdd : ∀ p, p.Prime → p ∣ Nat.fib 4532 → 4532 % 2 = 1 → p % 4 = 1 := by
    intro p _ _ ho
    omega
  refine WiderRankCutoffWheel.exact_small_support
    (m:=4532) (fuel:=64) (B:=1001) (cut:=12001) (W:=30030) (Q:=q1001) (L:=row4532)
    (by decide) (by decide) (by decide) q1001_dvd (by decide +kernel) ?_ ?_ ?_ hOdd
  · intro p hp
    rw [← hFast]
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp actual4532_prime_list) p hp)
  · rw [← hFast]
    exact actual4532_lcm_coprime
  · rw [← checks_eq (by decide : 0 < 4532) (by decide : 4532 < 2^15)]
    exact actual4532_wheel

set_option maxRecDepth 60000 in
theorem actual4532_power_gate : fastFib 4532 < 12002^235 := by decide +kernel

theorem actual4532_integer_gap :
    12001 * (1618033 * (row4532.map (fun p => p-1)).prod)^2 >
      (12001 + 2*234) * (10^6 * row4532.prod)^2 := by decide +kernel

#print axioms fastFib_eq
#print axioms eligible_eq
#print axioms checks_eq
#print axioms actual4532_wheel
#print axioms actual4532_lcm_coprime
#print axioms actual4532_prime_list
#print axioms actual4532_small_support
#print axioms actual4532_power_gate
#print axioms actual4532_integer_gap

end WiderRankFastCutoff
