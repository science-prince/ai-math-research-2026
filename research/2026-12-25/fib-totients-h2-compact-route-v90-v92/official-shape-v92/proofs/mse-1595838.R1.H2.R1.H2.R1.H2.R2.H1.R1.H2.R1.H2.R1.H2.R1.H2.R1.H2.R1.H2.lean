import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Agent: Dot / Wider
-- Model: GPT-6.2 Sol(max)
-- Credit @bigdegenenergy for the upstream reduction and sieve context.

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

def primeLists (r : Row) : Bool :=
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.lower) r.cutoff r.lowerPrimes &&
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.upper) r.cutoff r.upperPrimes

def smallCoprime (r : Row) : Prop :=
  (WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower)).Coprime
    WiderRankFastCutoff.q1001

instance (r : Row) : Decidable (smallCoprime r) := by unfold smallCoprime; infer_instance

def wheeled (r : Row) : Bool :=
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



def staticBounds (r : Row) : Bool :=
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



end WiderH2WindowProd


namespace WiderCompactRouteV89
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def packet (rows : List Row)
    (hb : rows.all staticBounds=true) (hp : rows.all primeLists=true)
    (hc : rows.all (fun r=>decide (smallCoprime r))=true)
    (hw : rows.all wheeled=true) (hg : rows.all (fun r=>decide r.cheapGap)=true) : Packet :=
  ⟨rows.map Row.n,allCertified rows hb hp hc hw hg⟩

private theorem leaf (base width code : Nat) (P : Packet)
    (lo : 4501≤base) (hi : base+width≤31505)
    (verified : WiderH2Route.verifyBlock base width code=true)
    (markers : WiderH2VerifiedChunk.markerOK base width code P.indices=true) :
    Claim base (base+width-1) := by
  intro n hl hh
  have h := WiderH2VerifiedChunk.sound lo hi verified markers P.sound (n-base) (by omega)
  have hn : base+(n-base)=n := by omega
  simpa only [hn] using h


set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p0 : Packet := packet [
  ⟨4543,17849,false,[13, 89, 353, 1297],[3, 7, 47, 283, 569, 1087, 2207, 3407, 4481, 6673]⟩,
  ⟨4549,118129,false,[],[5, 11, 13, 29, 71, 101, 131, 151, 233, 521, 701, 911, 1301, 2081, 3001, 3251, 17291, 24571, 50051, 54601]⟩,
  ⟨4844,7441,true,[2, 5, 37, 61, 113, 761, 797, 1597],[3, 13, 29, 281]⟩,
  ⟨4964,8545,false,[3, 67, 1597, 3571],[2, 5, 61]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p1 : Packet := packet [
  ⟨4969,8125,true,[5, 11, 13, 29, 71, 911, 4261, 6673],[]⟩,
  ⟨5095,90481,false,[5],[3, 7, 13, 29, 97, 103, 233, 281, 521, 727, 2549, 5881, 14503, 15287, 90481]⟩,
  ⟨5144,21025,true,[2, 5, 13, 61, 97, 293, 421, 3529],[3, 7, 10289]⟩,
  ⟨5225,7133,true,[2, 79, 233, 269, 521, 859, 4021],[5, 37, 89, 113, 661, 761, 1901, 3001, 5701]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p2 : Packet := packet [
  ⟨5324,54281,false,[3, 43, 89, 199, 307, 5323],[2, 5, 61, 1277, 3001, 4261, 6673, 46861]⟩,
  ⟨5383,133585,true,[3, 7, 26921],[13, 32297, 50753]⟩,
  ⟨5389,143281,false,[1597],[5, 11, 13, 29, 71, 89, 97, 199, 331, 491, 661, 911, 1471, 3851, 6469, 10781, 39161, 141961]⟩,
  ⟨5405,45257,true,[2, 317, 919, 953, 1597, 3469, 3571, 9011],[5, 1381, 28657]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p3 : Packet := packet [
  ⟨5551,18725,false,[13, 233, 853, 4513],[3, 7, 47]⟩,
  ⟨5732,9153,true,[2, 13, 17, 97, 233, 293, 421, 1637, 2549, 3529],[3, 8599]⟩,
  ⟨5765,29409,true,[2, 557, 2417, 17299],[5, 6917, 20753]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p4 : Packet := packet [
  ⟨5935,107777,true,[3, 7, 13, 29, 47, 281, 953, 1483, 2969, 6679, 14503],[5, 23741]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p5 : Packet := packet [
  ⟨5984,17177,true,[2, 5, 13, 17, 37, 61, 113, 421, 761, 797, 2393, 3457, 6841],[3, 7, 43, 47, 67, 89, 199, 263, 307, 373, 881, 967, 1409, 1597, 1871, 2207, 2243, 3571, 11969]⟩,
  ⟨6110,10673,false,[5, 11, 131, 233, 521, 941, 2081, 6581, 8461],[2, 13, 17, 193, 389, 421, 4073, 5237]⟩,
  ⟨6159,5385,true,[3, 5, 7, 11, 13, 29, 41, 43, 47, 71, 89, 199, 263, 281, 307, 331, 661, 881, 911, 967, 1601, 2161, 3041, 3851],[2]⟩,
  ⟨6223,31237,false,[13, 97, 1777, 5333, 27941],[3, 7, 47, 2333]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p6 : Packet := packet [
  ⟨6229,12125,true,[5, 11, 13, 29, 71, 179, 911, 1069],[]⟩,
  ⟨6236,79581,true,[2, 13, 17, 53, 89, 109, 197, 421, 593, 2269, 4157, 4373, 12473, 19441, 19801, 38933],[3, 3119]⟩,
  ⟨6344,8365,true,[2, 5, 17, 53, 61, 109],[3, 7, 103, 233, 487, 521, 4513, 4759, 6343]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p7 : Packet := packet [
  ⟨6391,56353,false,[13, 89, 11621],[3, 7, 67, 563, 1597, 3571, 5641, 18049, 23971]⟩,
  ⟨6524,55513,true,[2, 5, 17, 61, 173, 2089, 3001, 6961, 20357, 36017, 40193],[3, 13, 29, 281, 13049]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p8 : Packet := packet [
  ⟨6644,104549,false,[3, 43, 89, 199, 307, 1511, 5737, 46507],[2, 5, 61, 2657, 8861, 104549]⟩,
  ⟨6665,65745,false,[5, 557, 2417, 21701],[2, 89, 199, 809, 7879, 9901, 19801]⟩,
  ⟨6763,10489,true,[3, 37, 113, 179, 1069, 6763, 9349],[]⟩,
  ⟨6764,18749,false,[3, 37, 113, 179, 1069, 6763, 9349],[2, 5, 61, 89, 661, 821, 2789]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p9 : Packet := packet [
  ⟨6824,17425,true,[2, 5, 13, 61, 233, 421, 701, 1301, 3001, 4201],[3, 7, 6823, 13649]⟩,
  ⟨6999,3333,true,[3, 5, 7, 11, 13, 29, 41, 71, 101, 151, 251, 281, 401, 701, 911, 2161, 2801, 3001],[2]⟩,
  ⟨7004,12597,false,[3, 67, 619, 1031, 1597, 3571],[2, 5, 61, 9341]⟩,
  ⟨7010,42061,true,[2, 17, 37, 113, 797, 2789, 4673, 6841, 8117, 17137],[5, 11, 42061]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p10 : Packet := packet [
  ⟨7063,155829,true,[3, 7, 5297, 8831],[13, 2017]⟩,
  ⟨7069,11505,true,[5, 11, 13, 29, 71, 809, 911, 7879, 8081],[]⟩,
  ⟨7370,8309,false,[5, 11, 89, 199, 269, 331, 661, 4021],[2, 13, 17, 53, 109, 233, 421, 1637, 2269, 4373]⟩,
  ⟨7424,6869,true,[2, 5, 17, 53, 61, 89, 109, 197, 593, 661, 3001, 4157],[3, 7, 47, 59, 127, 347, 463, 929, 1087, 2207, 4481]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p11 : Packet := packet [
  ⟨7445,50565,true,[2, 439, 919, 1597, 3469, 3571, 9929],[5]⟩,
  ⟨7489,12077,true,[5, 11, 13, 29, 71, 911, 1499, 2141, 4493],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p12 : Packet := packet [
  ⟨7625,35857,true,[2, 557, 2417, 2789, 22877],[5, 2441, 3001, 4513, 6101]⟩,
  ⟨7748,13585,true,[2, 13, 17, 53, 109, 421, 2213, 2789, 8117],[3, 233, 521]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p13 : Packet := packet [
  ⟨7844,16325,false,[3, 73, 149, 953, 1483, 2221, 2969, 11987],[2, 5, 61, 3137, 8369]⟩,
  ⟨7909,9609,true,[5, 11, 13, 29, 71, 677, 911, 3391, 6781],[89]⟩,
  ⟨8071,237917,true,[3, 7, 2017, 117043],[13, 6917, 20753]⟩,
  ⟨8095,6921,true,[3, 7, 43, 47, 89, 139, 199, 263, 307, 367, 461, 881, 967, 1409, 2207, 4049, 4969],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p14 : Packet := packet [
  ⟨8210,26833,true,[2, 13, 137, 421, 829, 1429, 1597, 8693, 18077],[5, 11, 16421]⟩,
  ⟨8225,18237,false,[5, 13, 701, 1973, 3001],[2, 17, 19, 6397]⟩,
  ⟨8227,8513,true,[3, 43, 67, 89, 199, 307, 373, 1597, 1871, 2243, 3571],[37, 113]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p15 : Packet := packet [
  ⟨8329,28633,true,[5, 11, 13, 29, 71, 97, 239, 491, 911, 1471, 1597, 2381, 3571, 9521, 10711, 16661],[16657]⟩,
  ⟨8407,202337,true,[3, 7],[13, 201769]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p16 : Packet := packet [
  ⟨8465,53941,true,[2, 499, 919, 1597, 3469, 3571],[5, 44017]⟩,
  ⟨8743,218913,true,[3, 7, 17489, 72139],[13, 182353]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p17 : Packet := packet [
  ⟨8749,28437,true,[5, 11, 13, 29, 71, 101, 151, 251, 701, 911, 3001],[233, 17497]⟩,
  ⟨8815,7005,true,[3, 7, 37, 47, 59, 113, 347, 463, 929, 2203, 4409],[5, 821, 2789]⟩,
  ⟨8990,23093,true,[2, 17, 53, 73, 109, 149, 1997, 2221, 2269, 4373, 12653, 19441],[5, 11, 59, 311, 557, 2417, 10789, 17981, 19489, 21701]⟩,
  ⟨9164,18373,false,[3, 59, 157, 347, 18329],[2, 5, 61, 233]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p18 : Packet := packet [
  ⟨9169,14069,true,[5, 11, 13, 29, 71, 911, 1049, 2621],[953]⟩,
  ⟨9284,104365,false,[3, 43, 89, 199, 307, 9283],[2, 5, 61, 1237]⟩,
  ⟨9295,18825,true,[3, 7, 13, 29, 47, 281, 1327, 4649, 11621, 14503],[5, 89, 233, 337, 661, 6761, 8581]⟩,
  ⟨9470,34569,true,[2, 13, 89, 421, 2789, 19801],[5, 11]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p19 : Packet := packet [
  ⟨9519,3749,true,[3, 5, 7, 11, 13, 29, 41, 47, 67, 71, 239, 281, 911, 1361, 1597, 1601, 2161, 2381, 3041, 3571],[2, 37, 113, 797]⟩,
  ⟨9545,31949,false,[5, 1381, 28657],[2, 73, 149, 257, 2221, 4441, 5417, 6709, 8513]⟩,
  ⟨9583,234285,true,[3, 7, 47, 7187, 81463],[13, 73, 149, 1553, 2221]⟩,
  ⟨9589,14573,true,[5, 11, 13, 29, 71, 911, 2741],[4013]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p20 : Packet := packet [
  ⟨9751,162193,true,[3, 7, 139, 461, 953, 1483, 2437, 2969, 4969, 28657],[13, 97, 397]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p21 : Packet := packet [
  ⟨9842,12565,false,[13, 29, 37, 73, 113, 149, 1553, 2221, 2591, 3457, 9349],[2, 1597]⟩,
  ⟨9890,19485,false,[5, 11, 139, 431, 461, 1151, 1291, 1381, 1721, 1979, 5981, 6709],[2, 13, 17, 313, 421, 11617]⟩,
  ⟨10051,53721,false,[37, 113, 28657],[3, 13, 29, 281, 719, 11489, 12923]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p22 : Packet := packet [
  ⟨10085,41981,true,[2, 2789, 30259],[5]⟩,
  ⟨10087,40225,false,[13, 89, 20173],[3, 7, 103, 193, 233, 389, 521, 3299, 6983]⟩,
  ⟨10135,19297,true,[3, 7, 13, 29, 281, 1447, 8689, 14503],[5]⟩,
  ⟨10423,273457,true,[3, 7, 7817, 20849],[13, 107209]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p23 : Packet := packet [
  ⟨10429,15725,true,[5, 11, 13, 29, 71, 911, 7451],[]⟩,
  ⟨10505,27977,true,[2, 617, 619, 919, 1031, 1597, 3469, 3571, 14009],[5, 89, 661]⟩,
  ⟨10610,29261,true,[2, 17, 53, 109, 2269, 2357, 4373, 19441],[5, 11, 21221]⟩,
  ⟨10664,29533,true,[2, 5, 17, 53, 61, 109, 157, 14221],[3, 7, 557, 743, 2417, 6709, 10663]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p24 : Packet := packet [
  ⟨10724,9597,true,[2, 5, 61, 89, 233, 661, 857, 1301, 3001, 8581],[3, 13, 29, 281]⟩,
  ⟨10849,12609,true,[5, 11, 13, 29, 71, 101, 151, 311, 433, 557, 701, 911, 2417, 3001, 8681, 12401],[37, 113]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p25 : Packet := packet [
  ⟨11024,44217,false,[3, 7, 47, 103, 233, 521, 953, 1483, 2969, 3329, 4133, 42719],[2, 5, 13, 17, 61, 97, 293, 421, 701, 3001, 3529, 4201, 6301, 29401]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p26 : Packet := packet [
  ⟨11084,18301,false,[3, 67, 977, 1597, 3571, 11083],[2, 5, 61]⟩,
  ⟨11131,23049,true,[3, 43, 89, 139, 199, 307, 461, 4049, 4969],[]⟩,
  ⟨11199,6793,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 101, 151, 223, 281, 401, 449, 641, 701, 911, 1087, 1601, 2161, 2207, 2689, 2801, 3001, 3041, 4481],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p27 : Packet := packet [
  ⟨11269,51661,true,[5, 11, 13, 29, 71, 97, 139, 461, 491, 911, 1151, 1289, 1381, 1471, 3221, 5981, 8693, 22541, 28657],[353]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p28 : Packet := packet [
  ⟨11324,48861,false,[3, 37, 113, 9349],[2, 5, 61, 3001, 5737, 18121]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p29 : Packet := packet [
  ⟨11345,63077,true,[2, 557, 1097, 2417, 4513, 34039],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p30 : Packet := packet [
  ⟨11384,25749,true,[2, 5, 17, 61, 89, 137, 197, 661, 829, 1381, 18077, 19801],[3, 7, 11383, 22769]⟩,
  ⟨11431,298637,true,[3, 7, 2857, 8573],[13, 6673, 8693, 28657]⟩,
  ⟨11491,11585,true,[3, 67, 233, 337, 521, 883, 1597, 2027, 3571],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p31 : Packet := packet [
  ⟨11525,63305,true,[2, 677, 919, 1597, 3469, 3571],[5, 3001, 9221, 26737]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p32 : Packet := packet [
  ⟨11570,751805,true,[2, 13, 37, 113, 173, 421, 797, 1217, 3457, 42293, 54833, 514229],[5, 11, 131, 179, 233, 521, 1069, 2081, 24571, 208261]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p33 : Packet := packet [
  ⟨11689,17693,true,[5, 11, 13, 29, 71, 911, 2339, 7013, 14029],[]⟩,
  ⟨11744,15501,true,[2, 5, 17, 53, 61, 109, 173, 2089, 2269, 4373, 6961],[3, 7, 47, 733, 2207, 11743]⟩,
  ⟨11765,52597,false,[5, 233, 8689],[2, 73, 149, 317, 953, 2221, 4441]⟩,
  ⟨11767,236881,true,[3, 7, 20593, 44131],[13, 2789, 59369]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p34 : Packet := packet [
  ⟨11815,18909,true,[3, 7, 13, 29, 281, 2953, 9283, 14503],[5, 277, 1597, 9521]⟩,
  ⟨11864,22705,true,[2, 5, 13, 61, 421, 677, 6781],[3, 7, 11863]⟩,
  ⟨12103,18801,true,[3, 7, 67, 179, 1069, 1597, 3571],[13, 37, 97, 113, 233, 2549, 3457]⟩,
  ⟨12109,18157,true,[5, 11, 13, 29, 71, 911, 3461, 9689],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p35 : Packet := packet [
  ⟨12125,35817,true,[2, 257, 5417, 6709, 8513],[5, 193, 389, 3001, 3881, 5821, 29101]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p36 : Packet := packet [
  ⟨12245,138517,false,[5, 157, 557, 2417, 21701, 97961],[2, 79, 233, 313, 521, 859, 11617, 36739, 61231, 135721]⟩,
  ⟨12349,7057,true,[5, 11, 37, 101, 113, 131, 151, 191, 233, 521, 761, 1301, 1901, 2081, 3001, 3251, 4751, 5701],[953]⟩,
  ⟨12410,16677,false,[5, 11, 1597, 3571, 9521, 9929],[2, 13, 17, 421, 4729, 8273, 15761]⟩,
  ⟨12425,12213,true,[2, 37, 113, 229, 653, 797, 9349],[5, 13, 701, 3001, 4261, 6673]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p37 : Packet := packet [
  ⟨12655,194573,true,[3, 7, 13, 29, 47, 281, 677, 3163, 6329, 14503],[5, 20249, 45557]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p38 : Packet := packet [
  ⟨12704,17237,true,[2, 5, 13, 61, 89, 421, 661, 1693],[3, 7, 47, 2207, 12703]⟩,
  ⟨12830,30133,true,[2, 13, 233, 421, 1973, 26321],[5, 11]⟩,
  ⟨13205,13257,true,[2, 557, 1277, 1279, 2417, 6673],[5, 37, 113, 277, 761]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p39 : Packet := packet [
  ⟨13310,19669,true,[2, 17, 53, 109, 173, 1597, 2089, 2753, 2957],[5, 11, 89, 199, 331, 661, 3631]⟩,
  ⟨13369,19773,true,[5, 11, 13, 29, 71, 911, 3821],[]⟩,
  ⟨13375,20417,true,[3, 7, 37, 43, 47, 89, 113, 199, 263, 307, 419, 607, 881, 967, 1087, 1409, 1823, 2207, 3343, 4481, 6689, 9349, 12161, 20063],[5, 2141, 3001]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p40 : Packet := packet [
  ⟨13447,192181,false,[13, 677, 1597, 26893],[3, 7, 163, 2789, 40343, 59369]⟩,
  ⟨13495,24501,true,[3, 7, 13, 29, 281, 3373, 14503],[5, 16193]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p41 : Packet := packet [
  ⟨13604,83621,false,[3, 37, 113, 359, 9349, 21481],[2, 5, 61]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p42 : Packet := packet [
  ⟨13719,5413,true,[3, 5, 7, 11, 13, 29, 41, 71, 97, 281, 491, 911, 1471, 2161],[2, 1597, 1613, 3229, 5381]⟩,
  ⟨13789,20245,true,[5, 11, 13, 29, 71, 911, 15761],[]⟩,
  ⟨13796,27977,true,[2, 13, 17, 53, 109, 421, 20441],[3, 6899]⟩,
  ⟨13850,180993,false,[5, 11, 101, 151, 1109, 3001, 27701, 36011],[2, 17, 37, 53, 109, 113, 797, 2269, 4373, 6841, 8209, 19441, 33857, 54833]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p43 : Packet := packet [
  ⟨14084,53909,true,[2, 5, 17, 61, 1877, 5009],[3, 13, 29, 281, 10061, 14083]⟩,
  ⟨14090,56989,true,[2, 13, 89, 421, 853, 1097, 4513, 13421, 19801, 25621],[5, 11, 2819, 28181]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p44 : Packet := packet [
  ⟨14209,104905,true,[5, 11, 13, 29, 59, 71, 97, 491, 911, 1217, 1471, 19489],[233, 17489]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p45 : Packet := packet [
  ⟨14335,51781,false,[5, 2441, 4513, 6101],[3, 7, 13, 29, 47, 127, 223, 281, 449, 1087, 2207, 2687, 2689, 3583, 4481, 14503, 21503, 34303]⟩,
  ⟨14390,49557,true,[2, 17, 53, 109, 233, 2213, 2789, 8117, 29717],[5, 11, 2879]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p46 : Packet := packet [
  ⟨14559,7993,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 103, 131, 223, 233, 281, 449, 521, 727, 911, 1601, 2081, 2161, 2207, 3041, 3121, 3329, 7489],[2, 137, 829]⟩,
  ⟨14564,197513,false,[3, 43, 89, 199, 307, 14563, 29129, 65537],[2, 5, 61, 52433, 104869]⟩,
  ⟨14624,10589,true,[2, 5, 17, 61, 233, 1301, 2341, 3001, 9001],[3, 7, 47, 2207, 6397]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p47 : Packet := packet [
  ⟨14791,454213,true,[3, 7, 3697, 6709, 144481],[13]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p48 : Packet := packet [
  ⟨14984,197157,false,[3, 7, 11239, 14983],[2, 5, 17, 53, 61, 73, 109, 149, 1997, 2221, 2269, 4373, 12653, 19441, 109441]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p49 : Packet := packet [
  ⟨15005,66885,true,[2, 1097, 2789, 4513, 59369],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p50 : Packet := packet [
  ⟨15049,66597,true,[5, 11, 13, 29, 71, 101, 151, 431, 701, 911, 1291, 1721, 3001, 3011, 6709, 25801, 32251, 54601],[30097]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p51 : Packet := packet [
  ⟨15175,26329,true,[3, 7, 13, 29, 281, 3793, 7589, 14503],[5, 1213, 3001]⟩,
  ⟨15308,24545,true,[2, 13, 17, 53, 109, 421, 2269, 4373, 19441],[3, 179, 1069, 6709, 15307]⟩,
  ⟨15399,5725,true,[3, 5, 7, 11, 13, 29, 41, 43, 71, 89, 101, 151, 199, 263, 281, 307, 331, 401, 661, 701, 881, 911, 967, 2161, 2801, 3001, 3851],[2, 17, 173, 353, 2089]⟩,
  ⟨15463,274465,true,[3, 7, 185569],[13, 1973, 26321]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p52 : Packet := packet [
  ⟨15469,45521,true,[5, 11, 13, 29, 71, 131, 233, 239, 521, 911, 1597, 2081, 2381, 3571, 4421, 9521, 10711, 17291, 24571, 30941],[557, 997, 2417, 30937]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p53 : Packet := packet [
  ⟨15485,40037,true,[2, 59, 173, 179, 349, 1069, 3739, 19489],[5, 37, 113, 761, 977, 6521, 29641]⟩,
  ⟨15631,210141,true,[3, 7, 47, 3907, 13679, 42989, 109423],[13, 89, 97, 1217, 1913, 6469]⟩,
  ⟨15775,9209,true,[3, 7, 47, 59, 67, 347, 463, 929, 1597, 2207, 3571, 3943],[5, 3001]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p54 : Packet := packet [
  ⟨15785,70345,false,[5, 13, 89, 661, 821, 2789, 27061, 59369],[2, 17, 19, 1753]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p55 : Packet := packet [
  ⟨15884,29205,false,[3, 37, 43, 89, 113, 199, 307, 419, 9349],[2, 5, 17, 61, 6353]⟩,
  ⟨15889,23013,true,[5, 11, 13, 29, 71, 911, 20431],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p56 : Packet := packet [
  ⟨16124,27433,false,[3, 59, 277, 347, 19489],[2, 5, 61, 257, 3001, 5417, 8513, 9001]⟩,
  ⟨16239,8769,true,[3, 5, 7, 11, 13, 29, 41, 47, 59, 71, 281, 347, 463, 911, 929, 1217, 1601, 2161, 3041, 5801, 7307],[2]⟩,
  ⟨16309,23637,true,[5, 11, 13, 29, 71, 911, 6991],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p57 : Packet := packet [
  ⟨16316,49509,true,[2, 13, 17, 73, 97, 149, 293, 421, 1553, 2221, 3109, 3529, 12653, 32633],[3]⟩,
  ⟨16719,5441,true,[3, 5, 7, 11, 37, 41, 43, 47, 89, 113, 191, 199, 263, 307, 331, 419, 661, 761, 881, 967, 1601, 2161, 2281, 3041, 3343, 4561],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p58 : Packet := packet [
  ⟨16724,31709,false,[3, 73, 149, 677, 2221, 6329, 11987],[2, 5, 61, 3001, 4013, 13381]⟩,
  ⟨16729,25889,true,[5, 11, 13, 29, 71, 479, 911, 7649, 10037, 14341],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p59 : Packet := packet [
  ⟨16855,49149,true,[3, 7, 13, 29, 97, 281, 5881, 6709, 8429, 14503],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p60 : Packet := packet [
  ⟨16904,358849,true,[2, 5, 13, 61, 97, 137, 293, 421, 829, 1381, 3221, 3529, 8693, 18077, 22541, 28657, 141961, 186301],[3, 7, 16903, 33809]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p61 : Packet := packet [
  ⟨17144,40145,true,[2, 5, 17, 53, 61, 109, 6857, 7621, 27941],[3, 7]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p62 : Packet := packet [
  ⟨17149,61617,true,[5, 11, 13, 29, 71, 97, 101, 151, 491, 701, 911, 1471, 3001, 13721, 34301, 46649, 54601],[89, 34297]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p63 : Packet := packet [
  ⟨17203,229065,true,[3, 43, 67, 89, 139, 199, 307, 373, 461, 1597, 1871, 2243, 3571, 4049, 4969, 10949, 17203, 28657, 49369, 63443, 77419],[103217]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p64 : Packet := packet [
  ⟨17204,243313,true,[2, 5, 61, 73, 149, 557, 2221, 2293, 2417, 5581, 21701, 27529, 68821, 76261, 206461],[3, 43, 67, 89, 139, 199, 307, 373, 461, 1597, 1871, 2243, 3571, 4049, 4969, 10949, 17203, 28657, 49369, 63443, 77419]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p65 : Packet := packet [
  ⟨17285,236121,true,[2, 257, 269, 4021, 5417, 6709, 8513, 116849, 144481, 167099],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p66 : Packet := packet [
  ⟨17450,39857,false,[5, 11, 101, 151, 3001, 3491],[2, 13, 17, 421, 3877, 11633]⟩,
  ⟨17569,25361,true,[5, 11, 13, 29, 71, 911, 5021, 15061],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p67 : Packet := packet [
  ⟨17645,93585,true,[2, 919, 1039, 1597, 3469, 3571, 6229, 78889],[5, 7057]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p68 : Packet := packet [
  ⟨17744,20713,true,[2, 5, 13, 61, 233, 337, 421, 1013, 6761, 10141],[3, 7, 47, 13309]⟩,
  ⟨17919,4941,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 127, 223, 281, 449, 641, 911, 1087, 1601, 2161, 2207, 2687, 2689, 3041, 3583, 4481],[2, 17, 89, 197, 3257]⟩,
  ⟨17989,25861,true,[5, 11, 13, 29, 71, 911, 5653],[]⟩,
  ⟨18151,414429,true,[3, 7],[13]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p69 : Packet := packet [
  ⟨18290,31149,true,[2, 13, 233, 269, 421, 937],[5, 11, 311, 353, 557, 709, 1181, 2417, 3659, 8969, 10973, 12391, 21701]⟩,
  ⟨18326,14241,false,[13, 29, 89, 97, 199, 239, 373, 1597, 1871, 2617, 3571, 6469, 7853, 10711],[2, 2789]⟩,
  ⟨18332,56513,true,[2, 13, 17, 53, 109, 193, 389, 421, 4073, 5237, 38933],[3]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p70 : Packet := packet [
  ⟨18409,26801,true,[5, 11, 13, 29, 71, 911, 1579, 4733, 5261],[2789]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p71 : Packet := packet [
  ⟨18425,148833,true,[2, 73, 149, 499, 2221, 4441, 146521, 147409],[5, 89, 269, 661, 3001, 6701, 116849]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p72 : Packet := packet [
  ⟨18584,29841,false,[3, 7, 139, 461, 809, 4969, 7879, 18583, 28657],[2, 5, 13, 17, 61, 353, 421, 1181, 2477, 3541, 7433]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p73 : Packet := packet [
  ⟨18785,54157,true,[2, 557, 809, 2417, 7879],[5, 233, 577, 1597, 1733, 4421, 9521]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p74 : Packet := packet [
  ⟨18836,15733,true,[2, 13, 17, 137, 233, 421, 829, 1637, 2897, 8693],[3, 67, 1109, 1597, 3323, 3571, 9419]⟩,
  ⟨18905,27261,true,[2, 137, 139, 461, 691, 829, 18077],[5, 37, 113, 397, 761]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p75 : Packet := packet [
  ⟨19124,78189,true,[2, 5, 17, 61, 1597, 3001, 3061, 8501, 9001, 9521],[3, 13, 29, 281]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p76 : Packet := packet [
  ⟨19135,9985,true,[3, 7, 47, 103, 139, 233, 367, 461, 521, 599, 1087, 2207, 3329, 4481, 4783, 4969, 7489],[5, 1069]⟩,
  ⟨19244,29801,false,[3, 67, 1597, 1699, 3571, 10753],[2, 5, 61]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p77 : Packet := packet [
  ⟨19304,26569,true,[2, 5, 17, 53, 61, 89, 109, 197, 233, 593, 661, 857, 2341, 4157, 8581, 19801, 25741],[3, 7, 37, 113, 509, 1523, 5081, 9349]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p78 : Packet := packet [
  ⟨19375,121741,true,[3, 7, 13, 29, 47, 281, 2767, 9689, 14503, 29063, 78889],[5, 557, 2417, 3001, 21701, 102301]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p79 : Packet := packet [
  ⟨19424,35413,true,[2, 5, 13, 61, 73, 149, 421, 701, 1553, 2221, 3001, 3109, 3701, 4201, 33301],[3, 7, 47, 1213, 2207, 19423]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p80 : Packet := packet [
  ⟨19550,464561,true,[2, 13, 37, 97, 113, 293, 421, 797, 3457, 3529, 13033, 42293, 46649, 54833, 91237],[5, 11, 101, 139, 151, 461, 1151, 1381, 1597, 3001, 3571, 3911, 5981, 9521, 10949, 28657, 51001, 66701, 324301]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p81 : Packet := packet [
  ⟨19565,46285,false,[5, 13, 233, 1117, 14533],[2, 17, 19, 4349]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p82 : Packet := packet [
  ⟨19599,11177,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 97, 101, 151, 281, 401, 491, 701, 911, 1471, 1601, 2161, 2801, 3001, 3041, 5881, 7841],[2, 277, 9173]⟩,
  ⟨19603,19989,true,[3, 59, 233, 337, 347, 521, 2027, 9049, 19489, 19603],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p83 : Packet := packet [
  ⟨19604,52865,false,[3, 59, 233, 337, 347, 521, 2027, 9049, 19489, 19603, 39209],[2, 5, 61, 26141]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p84 : Packet := packet [
  ⟨19664,41177,true,[2, 5, 17, 37, 61, 113, 137, 761, 797, 829, 1381, 6841, 18077, 28657, 29641],[3, 7, 47, 2459]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p85 : Packet := packet [
  ⟨19685,74141,true,[2, 919, 1597, 3469, 3571],[5, 557, 2417, 7873, 21701, 27941, 55117]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p86 : Packet := packet [
  ⟨19843,34505,true,[3, 43, 89, 163, 199, 307, 2789, 19843, 21649],[]⟩,
  ⟨20045,31785,true,[2, 79, 233, 521, 859, 5653, 26729],[5, 37, 113, 761, 8017, 21101, 29641]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p87 : Packet := packet [
  ⟨20089,53589,true,[5, 11, 13, 29, 71, 97, 491, 821, 911, 1231, 1471, 2789, 4019, 5741, 24109],[40177]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p88 : Packet := packet [
  ⟨20215,101853,false,[5, 233],[3, 7, 13, 29, 37, 113, 281, 1063, 2129, 2887, 3457, 9349, 14503, 42293, 60649]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p89 : Packet := packet [
  ⟨20348,80853,true,[2, 13, 17, 37, 113, 421, 797, 1429, 1597, 2393, 3457, 5813, 6841, 40697, 42293, 54833],[3, 20347]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p90 : Packet := packet [
  ⟨20444,57661,false,[3, 37, 113, 5381, 9349, 13451, 20443],[2, 5, 61, 173, 6961, 28201, 49069, 54521]⟩,
  ⟨20509,29133,true,[5, 11, 13, 29, 71, 911, 5861],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p91 : Packet := packet [
  ⟨20585,88125,true,[2, 439],[5, 1381, 8233, 21481, 28657]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p92 : Packet := packet [
  ⟨20804,27365,true,[2, 5, 37, 61, 113, 761, 797],[3, 13, 29, 281]⟩,
  ⟨20825,24897,false,[5, 13, 97, 701, 1597, 2381, 3001, 9521, 23801],[2, 17, 19, 79, 179, 233, 521, 859, 1069, 3739, 8011]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p93 : Packet := packet [
  ⟨20885,123145,true,[2, 353, 709, 8969, 62659],[5, 8353, 58477]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p94 : Packet := packet [
  ⟨20929,224073,true,[5, 11, 13, 29, 71, 131, 139, 233, 461, 521, 599, 911, 1151, 1289, 1381, 2081, 3221, 5981, 8693, 8971, 17291, 24571, 28657, 50051, 113621, 141961, 202021],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p95 : Packet := packet [
  ⟨21163,199417,true,[3, 43, 73, 89, 149, 199, 233, 307, 521, 1627, 2221, 5147, 6733, 8581, 11987, 21163, 90481],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p96 : Packet := packet [
  ⟨21164,37621,true,[2, 5, 61, 1597, 9521],[3, 43, 73, 89, 149, 199, 233, 307, 521, 1627, 2221, 5147, 6733, 8581, 11987, 21163]⟩,
  ⟨21230,55553,false,[5, 11, 89, 199, 331, 661, 1931, 39161, 42461],[2, 13, 17, 421, 673, 14153, 28309]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p97 : Packet := packet [
  ⟨21279,16545,true,[3, 5, 7, 11, 13, 29, 37, 41, 47, 71, 113, 191, 223, 281, 449, 607, 761, 911, 1063, 1601, 1823, 2129, 2161, 2207, 2281, 3041, 3457, 4561, 9349, 14503],[2, 2789, 6229]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p98 : Packet := packet [
  ⟨21305,273005,true,[2, 269, 317, 953, 4021, 116849],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p99 : Packet := packet [
  ⟨21349,29185,true,[5, 11, 13, 29, 71, 101, 151, 701, 853, 911, 1709, 2441, 3001, 4271, 4513, 6101, 9151],[73, 149, 1153, 2221, 2309]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p100 : Packet := packet [
  ⟨21410,74501,true,[2, 17, 53, 109, 233, 1097, 4513, 28549, 29717, 30133],[5, 11, 42821, 64231]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p101 : Packet := packet [
  ⟨21464,66205,true,[2, 5, 17, 53, 61, 109, 317, 953, 2269, 3181, 4373, 12721, 15901, 19441, 28621],[3, 7, 16097, 42929]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p102 : Packet := packet [
  ⟨21605,91109,false,[5],[2, 79, 233, 521, 859, 1109, 23269, 64817]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p103 : Packet := packet [
  ⟨21691,168513,false,[397],[3, 43, 59, 67, 89, 199, 307, 347, 373, 1597, 1871, 1913, 2243, 3571, 17747, 19489, 49369, 63443, 108461, 162691]⟩,
  ⟨21845,194333,false,[5, 1597, 5653, 8737, 9521, 46261, 82241],[2, 89, 199, 9901, 9931, 15889, 19801, 29129, 65537]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p104 : Packet := packet [
  ⟨21847,491813,true,[3, 7],[13, 243437]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p105 : Packet := packet [
  ⟨21895,140881,false,[5, 5737],[3, 7, 13, 29, 67, 139, 239, 281, 461, 643, 1289, 1597, 3571, 4969, 8693, 10711, 10949, 14503, 28657, 63443, 75683]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p106 : Packet := packet [
  ⟨21944,89029,false,[3, 7, 103, 233, 521, 9283, 21943, 43889],[2, 5, 13, 37, 61, 89, 113, 421, 661, 761, 797, 3457, 19801, 29641, 39901, 42293, 54833, 86461]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p107 : Packet := packet [
  ⟨21999,6013,true,[3, 5, 7, 11, 41, 43, 47, 89, 101, 151, 199, 251, 263, 307, 331, 401, 661, 881, 967, 1601, 2161, 3001, 3041, 4001, 5501],[2]⟩,
  ⟨22184,21345,true,[2, 5, 17, 61, 173, 1597, 2089, 2957, 3061, 6961, 9521, 20357],[3, 7, 353, 563, 709, 5641, 8969, 12743, 13687, 18049]⟩,
  ⟨22189,31217,true,[5, 11, 13, 29, 71, 911, 13313],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p108 : Packet := packet [
  ⟨22495,13945,true,[3, 7, 37, 47, 73, 113, 149, 607, 1823, 2207, 2221, 5623, 9349, 11987],[5, 89, 661, 4909]⟩,
  ⟨22505,14685,true,[2, 89, 199, 557, 2417, 2729, 9439, 9901, 12959],[5, 13]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p109 : Packet := packet [
  ⟨22723,42993,true,[3, 37, 113, 139, 233, 461, 521, 599, 1747, 4969, 9349, 28657],[557, 2417]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p110 : Packet := packet [
  ⟨22724,20029,false,[3, 37, 113, 139, 233, 461, 521, 599, 1747, 4969, 9349],[2, 5, 17, 61, 3001, 18181]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p111 : Packet := packet [
  ⟨22745,109753,true,[2, 919, 1597, 3469, 3571, 4013, 13381, 108377],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p112 : Packet := packet [
  ⟨22747,35113,true,[3, 43, 89, 199, 307, 563, 1033, 2069, 5641, 15511],[28657]⟩,
  ⟨22784,22561,true,[2, 5, 13, 61, 97, 293, 421, 433, 557, 2417, 3037, 3529, 5209, 5581, 21701],[3, 7, 47, 127, 179, 1069, 1087, 1423, 2207, 4481, 8543]⟩,
  ⟨22865,72541,false,[5, 1597, 5381, 9521],[2, 73, 149, 617, 619, 1031, 2221, 4441, 68597]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p113 : Packet := packet [
  ⟨22868,274981,true,[2, 13, 17, 53, 89, 109, 197, 421, 593, 1693, 4157, 19801, 38933, 45737, 87121],[3]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p114 : Packet := packet [
  ⟨22959,6429,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 163, 281, 821, 911, 1231, 1601, 2161, 2789, 3041, 5741],[2, 17]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p115 : Packet := packet [
  ⟨23023,222345,false,[13, 89, 233, 6577, 8009, 8581, 8693, 24793, 28657, 171029],[3, 7, 47, 2879, 46049]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p116 : Packet := packet [
  ⟨23029,62821,true,[5, 11, 13, 29, 71, 97, 491, 659, 911, 941, 1471, 1973, 6581, 8461, 26321, 46061],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p117 : Packet := packet [
  ⟨23045,201721,true,[2, 137, 139, 461, 691, 829, 15031, 18077, 28657, 153641, 184369],[5, 89, 661, 27653]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p118 : Packet := packet [
  ⟨23264,19949,true,[2, 5, 17, 61, 89, 197, 661, 1033, 12409, 19801],[3, 7, 47, 1453, 2207, 2909, 10177]⟩,
  ⟨23330,76737,true,[2, 13, 89, 421, 19801],[5, 11, 60659, 69991]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p119 : Packet := packet [
  ⟨23345,46041,false,[5, 13, 1217, 1381, 3221, 8693, 9337, 28657],[2, 17, 19, 2593, 5189]⟩,
  ⟨23372,31825,true,[2, 13, 17, 97, 293, 317, 421, 953, 3529],[3]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p120 : Packet := packet [
  ⟨23405,84969,true,[2, 499],[5, 557, 2417, 5737, 21701]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p121 : Packet := packet [
  ⟨23449,114185,true,[5, 11, 13, 29, 71, 101, 151, 269, 701, 911, 937, 3001, 4021, 4691, 6701, 14071, 46901, 52529, 54601, 70351],[21481]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p122 : Packet := packet [
  ⟨23570,108241,true,[2, 17, 53, 109, 193, 389, 2269, 4373, 5237, 19441],[5, 11]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p123 : Packet := packet [
  ⟨23750,62393,true,[2, 13, 17, 173, 233, 421, 1217, 1637, 2089, 20357, 29717, 36017, 40193],[5, 11, 37, 101, 113, 151, 191, 251, 761, 1901, 3001, 4751, 5701, 9349, 29641, 41611, 47501]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p124 : Packet := packet [
  ⟨23799,11869,true,[3, 5, 7, 11, 13, 29, 41, 67, 71, 101, 151, 239, 281, 401, 701, 911, 1361, 1597, 2161, 2381, 2801, 3001, 3571, 5441, 9521, 10711],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p125 : Packet := packet [
  ⟨23869,334121,true,[5, 11, 13, 29, 71, 89, 199, 311, 331, 433, 557, 661, 911, 2417, 2729, 3851, 8681, 12959, 18229, 21701, 39161, 44269, 47741, 67271, 109121, 141961, 229769],[47737]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p126 : Packet := packet [
  ⟨23935,24833,true,[3, 7, 43, 47, 67, 89, 127, 199, 263, 307, 373, 881, 967, 1087, 1409, 1597, 1871, 2207, 2243, 3571, 4481, 11969],[5]⟩,
  ⟨24206,25681,false,[13, 29, 37, 97, 113, 233, 521, 2549, 3457, 9349],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p127 : Packet := packet [
  ⟨24365,50945,true,[2, 557, 1049, 2417],[5, 89, 661, 8861]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p128 : Packet := packet [
  ⟨24415,32117,true,[3, 7, 13, 29, 47, 223, 281, 449, 1307, 2207, 14503, 20929],[5, 37, 113, 761, 5653, 29297, 29641]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p129 : Packet := packet [
  ⟨24547,46341,true,[3, 37, 67, 113, 1597, 3571, 9349, 24547],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p130 : Packet := packet [
  ⟨24639,21113,true,[3, 5, 7, 11, 13, 29, 41, 43, 47, 71, 89, 199, 223, 263, 281, 307, 331, 449, 641, 661, 881, 911, 967, 1087, 1409, 1601, 2161, 2207, 2689, 3041, 3851, 4481, 14503, 14783],[2, 257, 5417, 8513]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p131 : Packet := packet [
  ⟨24725,128341,false,[5, 1381, 3001, 28657, 66701],[2, 79, 233, 521, 859, 74177]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p132 : Packet := packet [
  ⟨24845,109133,true,[2, 809, 2789, 7879, 41411, 59369, 77569],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p133 : Packet := packet [
  ⟨25010,33693,false,[5, 11, 821, 1231, 2441, 2789, 4513, 5741, 6101],[2, 13, 17, 421, 5557, 16673]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p134 : Packet := packet [
  ⟨25085,90801,false,[5],[2, 73, 149, 677, 2221, 4441]⟩,
  ⟨25124,138741,false,[3, 43, 89, 199, 307, 27409],[2, 5, 61, 269, 3001, 6701, 9001, 20101, 100501, 116849]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p135 : Packet := packet [
  ⟨25207,187053,false,[13, 233, 3877, 64817],[3, 7, 139, 461, 547, 4969, 27947, 28657, 31511, 126041, 156727]⟩,
  ⟨25430,105873,true,[2, 13, 97, 293, 421, 3529, 6229],[5, 11]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p136 : Packet := packet [
  ⟨25479,5937,true,[3, 5, 7, 11, 13, 29, 41, 71, 97, 103, 131, 233, 281, 491, 521, 727, 911, 1471, 2081, 2161, 2549, 3121, 5881],[2, 17, 37, 113, 797]⟩,
  ⟨25543,232505,false,[13, 1069, 2789, 7297, 59369, 115877],[3, 7, 557, 619, 743, 823, 1031, 2417, 81163]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p137 : Packet := packet [
  ⟨25549,78205,true,[5, 11, 13, 29, 71, 101, 151, 701, 911, 3001, 20441, 30661, 54601, 76651],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p138 : Packet := packet [
  ⟨25651,36109,true,[3, 43, 89, 199, 307, 953, 1483, 2969, 3499],[677, 23609]⟩,
  ⟨25892,49969,true,[2, 13, 17, 53, 109, 421, 38933],[3, 38839]⟩,
  ⟨25925,81397,false,[5, 1597, 2441, 3001, 4513, 6101, 9521, 42701],[2, 59, 173, 349, 1789, 19489, 46489]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p139 : Packet := packet [
  ⟨25969,66085,true,[5, 11, 13, 29, 71, 97, 491, 911, 953, 1061, 1471, 6679, 11131, 15901, 17491, 51941],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p140 : Packet := packet [
  ⟨25985,127305,true,[2, 1097, 1277, 1279, 4513, 6673],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p141 : Packet := packet [
  ⟨26095,161841,true,[3, 7, 13, 29, 47, 281, 3727, 13049, 14503, 139801],[5, 613, 1597, 9521]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p142 : Packet := packet [
  ⟨26144,44749,true,[2, 5, 13, 17, 61, 421, 1493, 10457, 11621],[3, 7, 37, 47, 113, 607, 1823, 2207, 6709, 8171, 9349, 9803, 19609, 20063, 27779]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p143 : Packet := packet [
  ⟨26270,25365,false,[5, 11, 73, 149, 2221, 4261, 6673],[2, 13, 17, 53, 109, 277, 421, 9173, 15569]⟩,
  ⟨26319,10969,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 281, 563, 659, 911, 941, 1601, 1973, 2161, 3041, 3761, 3947, 5641, 6581, 8461, 10529],[2, 557, 1697, 2417, 10753]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p144 : Packet := packet [
  ⟨26389,101141,true,[5, 11, 13, 29, 59, 71, 131, 233, 521, 911, 1217, 2081, 5279, 7541, 17291, 19489, 24571, 50051],[89]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p145 : Packet := packet [
  ⟨26444,126049,false,[3, 43, 89, 199, 307, 6011, 16829, 40867, 52889],[2, 5, 61, 257, 821, 2789, 5417, 8513, 19681, 59369]⟩,
  ⟨26465,222413,true,[2, 89, 199, 7219, 9901, 19801, 44111, 79397],[5, 157, 269, 116849]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p146 : Packet := packet [
  ⟨26504,191605,true,[2, 5, 17, 37, 61, 113, 557, 761, 797, 2417, 3533, 5581, 6841, 11717, 21701, 23561, 29641, 54833, 76261, 109441],[3, 7]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p147 : Packet := packet [
  ⟨26551,677565,true,[3, 7, 6637, 19913, 39829],[13, 523433]⟩,
  ⟨26690,47949,true,[2, 13, 421, 433, 557, 2417, 2789, 5209, 22877, 44269],[5, 11, 313, 1571, 1597, 3571, 9521, 11617]⟩,
  ⟨26825,40145,true,[2, 919, 1579, 1597, 3469, 3571, 4733],[5, 73, 149, 2221, 3001, 3701, 33301]⟩,
  ⟨26887,479501,true,[3, 7],[13, 7013, 8693, 14029, 25717, 28657, 53773, 153641, 184369, 280561]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p148 : Packet := packet [
  ⟨27169,15377,true,[5, 11, 37, 89, 113, 131, 191, 199, 233, 331, 419, 521, 661, 761, 2081, 2861, 8581, 9349],[5381]⟩,
  ⟨27224,33161,true,[2, 5, 17, 61, 89, 197, 661, 3001, 19801],[3, 7, 163, 2789]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p149 : Packet := packet [
  ⟨27284,116485,false,[3, 37, 113, 719, 9349, 11489, 12923, 27283],[2, 5, 61, 1597, 2141, 3637, 9521, 47293]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p150 : Packet := packet [
  ⟨27391,85485,false,[13, 97, 233, 1117, 2549, 8429, 14533],[3, 7, 47, 127, 1087, 2207, 4481, 20543, 21401]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p151 : Packet := packet [
  ⟨27403,23157,true,[3, 67, 233, 521, 557, 883, 1597, 2417, 3571, 15313],[269, 4909]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p152 : Packet := packet [
  ⟨27605,162437,true,[2, 257, 5417, 6709, 8513, 36809, 144481],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p153 : Packet := packet [
  ⟨27649,164453,true,[5, 11, 13, 29, 71, 101, 151, 157, 701, 911, 2371, 3001, 5531, 7901, 12641, 54601, 121661, 141961, 152629],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p154 : Packet := packet [
  ⟨27775,194793,false,[5, 89, 661, 3001, 20201, 126653, 148873],[3, 7, 13, 29, 47, 127, 223, 281, 433, 449, 557, 743, 1087, 2207, 2417, 2687, 2689, 3967, 4481, 11903, 14503, 18229, 39929, 44269, 145823, 189223]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p155 : Packet := packet [
  ⟨27999,7385,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 101, 151, 223, 251, 281, 401, 449, 701, 911, 1601, 2161, 2207, 2801, 3001, 3041, 4001, 7001],[2, 17, 53, 109, 1097, 1597, 2753, 4513]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p156 : Packet := packet [
  ⟨28085,114633,true,[2, 557, 1511, 2417, 5737, 63799],[5, 821, 2741, 2789, 59369]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p157 : Packet := packet [
  ⟨28370,116393,true,[2, 13, 97, 293, 421, 3529, 18913, 24317],[5, 11]⟩,
  ⟨28412,36529,true,[2, 13, 17, 89, 197, 421, 2789, 8117, 19801],[3]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p158 : Packet := packet [
  ⟨28430,94597,true,[2, 17, 53, 109, 233, 2269, 4373, 6317, 19441, 29717],[5, 11]⟩,
  ⟨28599,7581,true,[3, 5, 7, 11, 41, 43, 89, 101, 103, 131, 151, 199, 233, 263, 307, 331, 401, 521, 661, 881, 967, 1301, 2081, 2161, 2861, 3001, 3121, 3251, 5147, 7151],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p159 : Packet := packet [
  ⟨28610,51441,true,[2, 17, 89, 197, 373, 577, 1597, 1733, 19073, 19801, 20809, 38149],[5, 11]⟩,
  ⟨28615,46133,true,[3, 7, 13, 29, 97, 281, 5881, 14503, 20441, 29201, 42923],[5, 193, 353, 389, 1181, 3881, 5821, 34337, 35401]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p160 : Packet := packet [
  ⟨28625,154797,false,[5, 457, 2749, 3001, 151141],[2, 79, 233, 521, 733, 859, 135721]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p161 : Packet := packet [
  ⟨28865,139453,true,[2, 919, 1597, 1697, 1699, 3469, 3571, 10753],[5, 1381, 28657]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p162 : Packet := packet [
  ⟨28909,87289,true,[5, 11, 13, 29, 71, 97, 353, 491, 709, 911, 1181, 1471, 8969, 12391, 35401, 75521],[]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p163 : Packet := packet [
  ⟨28916,61789,true,[2, 13, 17, 53, 109, 421, 1429, 1597, 2269, 2753, 4373, 19441, 38933],[3]⟩,
  ⟨29024,35609,true,[2, 5, 17, 53, 61, 109, 257, 773, 3001, 5417, 7741, 8513],[3, 7, 47, 2207, 29023]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p164 : Packet := packet [
  ⟨29045,41173,true,[2, 617, 619, 1031, 38729],[5, 73, 149, 313, 2221, 11617]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p165 : Packet := packet [
  ⟨29204,1793133,false,[3, 13, 29, 97, 281, 5881, 110557, 162709, 183569, 952111, 1280803],[2, 5, 17, 61, 89, 197, 353, 661, 1181, 1297, 3541, 7433, 7789, 19801, 35401, 75521, 86461, 109441, 160481, 233641, 468577, 474541, 518101, 737501, 900241]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p166 : Packet := packet [
  ⟨29215,18565,true,[3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 1327, 1409, 2207],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p167 : Packet := packet [
  ⟨29345,233377,true,[2, 269, 439, 4021, 88037, 116849, 123953, 136949, 151549],[5]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p168 : Packet := packet [
  ⟨29347,527937,true,[3, 43, 59, 89, 139, 199, 307, 347, 461, 1913, 4049, 4969, 9337, 19489, 28657, 29347, 46691, 275449, 514229],[58693, 117389]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p169 : Packet := packet [
  ⟨29455,284969,true,[3, 7, 13, 29, 47, 281, 1579, 4733, 14503, 93629],[5, 2741]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p170 : Packet := packet [
  ⟨29630,55617,true,[2, 13, 421, 1429, 1597, 11621, 19753, 39509],[5, 11]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p171 : Packet := packet [
  ⟨29645,42153,false,[5, 13, 89, 97, 661, 1693, 6469],[2, 17, 19, 53, 109, 1097, 2269, 3079, 4373, 4513, 5779, 19441]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p172 : Packet := packet [
  ⟨29679,11821,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 281, 911, 953, 1061, 1483, 1601, 2161, 2969, 3041, 4241, 6679, 11131],[2, 233]⟩,
  ⟨29684,33641,false,[3, 163, 2789, 8689, 29683],[2, 5, 61]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p173 : Packet := packet [
  ⟨29749,275973,true,[5, 11, 13, 29, 71, 101, 151, 239, 251, 701, 911, 1597, 2381, 3001, 3571, 8501, 9521, 10711, 17851, 23801, 41651, 51001, 54601, 141961],[6673, 59497]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p174 : Packet := packet [
  ⟨29885,102933,true,[2, 919, 1597, 1759, 3469, 3571],[5, 277, 11953]⟩,
  ⟨29911,715621,true,[3, 7, 7477, 605719],[13]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p175 : Packet := packet [
  ⟨29919,7825,true,[3, 5, 7, 11, 41, 43, 47, 67, 89, 199, 263, 307, 331, 373, 661, 881, 967, 1361, 1409, 1597, 1601, 1871, 2161, 2207, 2243, 3041, 3571, 5441, 7481],[2]⟩,
  ⟨30245,117517,true,[2, 1277, 1279, 6673],[5, 1381, 4733, 12097, 28657, 36293, 93629]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p176 : Packet := packet [
  ⟨30344,59961,true,[2, 5, 13, 61, 421, 577, 1429, 1597, 1733, 2381, 9521, 20809],[3, 7]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p177 : Packet := packet [
  ⟨30399,7645,true,[3, 5, 7, 11, 37, 41, 47, 101, 113, 151, 191, 401, 607, 641, 761, 1087, 1601, 1823, 1901, 2161, 2207, 2281, 3001, 3041, 4481, 4561, 4751, 5701],[2]⟩,
  ⟨30404,383337,false,[3, 43, 89, 199, 307, 30403, 212827],[2, 5, 61, 121621]⟩,
  ⟨30428,937329,false,[3, 30427],[2, 13, 17, 53, 97, 109, 137, 293, 421, 829, 2897, 3529, 7937, 8693, 18077, 21169, 23813, 28657, 38933, 135829]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p178 : Packet := packet [
  ⟨30845,317573,true,[2, 193, 317, 389, 953, 3299],[5, 397, 557, 2417, 21701]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p179 : Packet := packet [
  ⟨30965,291793,true,[2, 79, 233, 521, 859, 135721, 247729],[5, 89, 661, 10133, 11261, 236461]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p180 : Packet := packet [
  ⟨31135,450369,false,[5, 233, 124541],[3, 7, 13, 29, 47, 223, 277, 281, 449, 2207, 4447, 5839, 14503, 15569, 30859, 41143, 65609, 93407]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p181 : Packet := packet [
  ⟨31262,26945,false,[13, 29, 59, 89, 97, 199, 1217, 1913, 6469, 19489],[2, 1597, 3677]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p182 : Packet := packet [
  ⟨31310,31349,false,[5, 11, 311, 557, 809, 2417, 7879, 8081, 21701],[2, 13, 17, 97, 293, 421, 1277, 3529, 6673, 7669, 20873]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private def p183 : Packet := packet [
  ⟨31359,17509,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 97, 127, 223, 281, 449, 491, 641, 911, 1087, 1471, 1567, 1601, 2161, 2207, 2687, 2689, 3041, 4481, 4703, 5881, 7841, 14503],[2]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def P : Packet := (unite (unite (unite (unite (unite (unite (unite p0 p1) (unite p2 (unite p3 p4))) (unite (unite p5 (unite p6 p7)) (unite p8 (unite p9 p10)))) (unite (unite (unite p11 (unite p12 p13)) (unite p14 (unite p15 p16))) (unite (unite p17 (unite p18 p19)) (unite p20 (unite p21 p22))))) (unite (unite (unite (unite p23 p24) (unite p25 (unite p26 p27))) (unite (unite p28 (unite p29 p30)) (unite p31 (unite p32 p33)))) (unite (unite (unite p34 (unite p35 p36)) (unite p37 (unite p38 p39))) (unite (unite p40 (unite p41 p42)) (unite p43 (unite p44 p45)))))) (unite (unite (unite (unite (unite p46 p47) (unite p48 (unite p49 p50))) (unite (unite p51 (unite p52 p53)) (unite p54 (unite p55 p56)))) (unite (unite (unite p57 (unite p58 p59)) (unite p60 (unite p61 p62))) (unite (unite p63 (unite p64 p65)) (unite p66 (unite p67 p68))))) (unite (unite (unite (unite p69 p70) (unite p71 (unite p72 p73))) (unite (unite p74 (unite p75 p76)) (unite p77 (unite p78 p79)))) (unite (unite (unite p80 (unite p81 p82)) (unite p83 (unite p84 p85))) (unite (unite p86 (unite p87 p88)) (unite p89 (unite p90 p91))))))) (unite (unite (unite (unite (unite (unite p92 p93) (unite p94 (unite p95 p96))) (unite (unite p97 (unite p98 p99)) (unite p100 (unite p101 p102)))) (unite (unite (unite p103 (unite p104 p105)) (unite p106 (unite p107 p108))) (unite (unite p109 (unite p110 p111)) (unite p112 (unite p113 p114))))) (unite (unite (unite (unite p115 p116) (unite p117 (unite p118 p119))) (unite (unite p120 (unite p121 p122)) (unite p123 (unite p124 p125)))) (unite (unite (unite p126 (unite p127 p128)) (unite p129 (unite p130 p131))) (unite (unite p132 (unite p133 p134)) (unite p135 (unite p136 p137)))))) (unite (unite (unite (unite (unite p138 p139) (unite p140 (unite p141 p142))) (unite (unite p143 (unite p144 p145)) (unite p146 (unite p147 p148)))) (unite (unite (unite p149 (unite p150 p151)) (unite p152 (unite p153 p154))) (unite (unite p155 (unite p156 p157)) (unite p158 (unite p159 p160))))) (unite (unite (unite (unite p161 p162) (unite p163 (unite p164 p165))) (unite (unite p166 (unite p167 p168)) (unite p169 (unite p170 p171)))) (unite (unite (unite p172 (unite p173 p174)) (unite p175 (unite p176 p177))) (unite (unite p178 (unite p179 p180)) (unite p181 (unite p182 p183))))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4501 : Claim 4501 4532 :=
  leaf 4501 32 74207603680640415931278329659819625785605652984210647067789160291948822784 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4533 : Claim 4533 4564 :=
  leaf 4533 32 6901746758166801197452343319630358937673814854379007269342934529540096 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4565 : Claim 4565 4596 :=
  leaf 4565 32 1766847065189766746016456831242195525901148159967482914776822183358824458 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4597 : Claim 4597 4628 :=
  leaf 4597 32 911693274145277804933688630994671511926526905533464742191082918470049857792 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4629 : Claim 4629 4660 :=
  leaf 4629 32 20705239458175681524043643971235144950551257657953993381762253063258112 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4661 : Claim 4661 4692 :=
  leaf 4661 32 1766847066835384291168151544812600330379188413169944696455668771779313665 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4693 : Claim 4693 4724 :=
  leaf 4693 32 1367539655098424172938429136164916553181281475132706098970959528804430643456 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4725 : Claim 4725 4756 :=
  leaf 4725 32 6901746758166752732286709442444877248988814748130630567035600766042112 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4757 : Claim 4757 4788 :=
  leaf 4757 32 1766847488084463085972602922954017369346673951994251684880441805394477057 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4789 : Claim 4789 4820 :=
  leaf 4789 32 1766874024726658418363132129582975449793708821937102731337023068661875716 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4821 : Claim 4821 4852 :=
  leaf 4821 32 296882933110045238193011616787107211662837864232642330511644377628082176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4853 : Claim 4853 4884 :=
  leaf 4853 32 1766847065189766746015708542403882108949901578449976239887583327876808707 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4885 : Claim 4885 4916 :=
  leaf 4885 32 1809251421293018673504616193952721020195411496532075267597258107477662106880 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4917 : Claim 4917 4948 :=
  leaf 4917 32 20705239451747830788391133934690530643966310519978234501178491054129152 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4949 : Claim 4949 4980 :=
  leaf 4949 32 1766847066423907718210082385879999670169684937903660667408879563108188161 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c4981 : Claim 4981 5012 :=
  leaf 4981 32 12367956413400178271951435114368561655828398918769027939665468415318950656 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5013 : Claim 5013 5044 :=
  leaf 5013 32 20705239451747928772327701051693670011332814022279313839473847263363072 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5045 : Claim 5045 5076 :=
  leaf 5045 32 1794454053045185837147256629085443979252858066695917522541778237817356299 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5077 : Claim 5077 5108 :=
  leaf 5077 32 1819852719361257470764694617735608204860631971478112766441813251435297506048 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5109 : Claim 5109 5140 :=
  leaf 5109 32 34508732145329056730315251985559464763158967291710628150595100059172864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5141 : Claim 5141 5172 :=
  leaf 5141 32 1766847066835271303338411162235478136064338796322037450718263724101533701 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5173 : Claim 5173 5204 :=
  leaf 5173 32 4081416746599668007735695303348105159694059968746073411638289640415809241344 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5205 : Claim 5205 5236 :=
  leaf 5205 32 6901746758166899852224007977630679095444903861035368839468589871333376 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5237 : Claim 5237 5268 :=
  leaf 5237 32 1766847488084450531770628727269116542366452703647190609238741544907898881 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5269 : Claim 5269 5300 :=
  leaf 5269 32 5300622074176761378809316465009783880198187188711091712327515875206760964 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5301 : Claim 5301 5332 :=
  leaf 5301 32 27714825585213253643831114286502407409430737260442855570812323317743616 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5333 : Claim 5333 5364 :=
  leaf 5333 32 1766847065189766746015708542403882103648566565114070300689318429996744705 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5365 : Claim 5365 5396 :=
  leaf 5365 32 1812785115422577017716318370993773201736151925892265229825143877724176122624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5397 : Claim 5397 5428 :=
  leaf 5397 32 6901746758166703213518699206861817933227685210812177768598809488719872 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5429 : Claim 5429 5460 :=
  leaf 5429 32 1766847081233436179899344021517164519560270449913593106385763201066532865 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5461 : Claim 5461 5492 :=
  leaf 5461 32 1816318809552133792652586701353439450920438873795857955514704606761161065216 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5493 : Claim 5493 5524 :=
  leaf 5493 32 20705239451747831075736970850582051379255751216895866948836745784919040 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5525 : Claim 5525 5556 :=
  leaf 5525 32 1766847169679306135913788796921052040587025829918211176472557717633302535 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5557 : Claim 5557 5588 :=
  leaf 5557 32 1823386305651033998573479070024582977468829033183302602646561029282959853312 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5589 : Claim 5589 5620 :=
  leaf 5589 32 34508732145329057113439137201683230209018683092701354670293455118336000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5621 : Claim 5621 5652 :=
  leaf 5621 32 1766847067658105184321574210162892592605515590020489685627156496958947333 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5653 : Claim 5653 5684 :=
  leaf 5653 32 2726245155752785177114455574923685554516557623936785066692913455501808763136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5685 : Claim 5685 5716 :=
  leaf 5685 32 6901746758166801772155709164335441083166354020854917483118175866388480 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5717 : Claim 5717 5748 :=
  leaf 5717 32 1766847488907190256419322917593484127558780787989651010893398359689723909 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5749 : Claim 5749 5780 :=
  leaf 5749 32 1766874024726658418363132129449256049194214752884546962012142947176286214 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5781 : Claim 5781 5812 :=
  leaf 5781 32 14935810864977716759321498982357251033527271797034936464221371948400640 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5813 : Claim 5813 5844 :=
  leaf 5813 32 1766847065189766746015708542403882108960286964448661593055054516684324865 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5845 : Claim 5845 5876 :=
  leaf 5845 32 1812785223262365324642430485591444910539652650516360670312597215493750785280 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5877 : Claim 5877 5908 :=
  leaf 5877 32 34508732145328958363263568662519243354704935843655680713767619425009664 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5909 : Claim 5909 5940 :=
  leaf 5909 32 1766847169679318690118384926543324519401902212021356449072541757080010753 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5941 : Claim 5941 5972 :=
  leaf 5941 32 1816318809552130578776498183372888367676818925312529838035466256039026885376 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c5973 : Claim 5973 6004 :=
  leaf 5973 32 20705239451747928772321855044621672684069515483806244254975169388412928 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6005 : Claim 6005 6036 :=
  leaf 6005 32 1766847066835271303337662873397164708458498981862868837467752420883234821 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6037 : Claim 6037 6068 :=
  leaf 6037 32 1833987441959600852728346962343577145036842823946585044867868429213979640576 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6069 : Claim 6069 6100 :=
  leaf 6069 32 20705239451747929347007682869241521153050127741158502992612441884524544 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6101 : Claim 6101 6132 :=
  leaf 6101 32 1766847067658054967507691116716781906300514839320065929978700579851272193 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6133 : Claim 6133 6164 :=
  leaf 6133 32 3183858545635290847881845030784031819428091730245424832686538869402058621184 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6165 : Claim 6165 6196 :=
  leaf 6165 32 6901746758166703788220603549755004321571581417417637245239026180489216 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6197 : Claim 6197 6228 :=
  leaf 6197 32 1766847590928497918548728846478078926047064320542906161150183646049665029 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6229 : Claim 6229 6260 :=
  leaf 6229 32 1766874024726658418363132129449171659167218360145608063196518939313046783 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6261 : Claim 6261 6292 :=
  leaf 6261 32 55321810972369473443003399511909171033898872715977669249960806715555840 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6293 : Claim 6293 6324 :=
  leaf 6293 32 1766847065189766746015708542403882108949902053818951325473608889140510725 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6325 : Claim 6325 6356 :=
  leaf 6325 32 7067415219069871205741262585615938369051007094554738728115321864097628416 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6357 : Claim 6357 6388 :=
  leaf 6357 32 34508732145328958363263568662519243354704935841237884414766184157741056 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6389 : Claim 6389 6420 :=
  leaf 6389 32 1766847066423920272415431188845497219701808894193396494739158211101655041 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6421 : Claim 6421 6452 :=
  leaf 6421 32 2724478200848220124182313098754748484812145648306597982509972406397552297216 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6453 : Claim 6453 6484 :=
  leaf 6453 32 48312224838910183922066724500453322677410208926792289888323764744159232 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6485 : Claim 6485 6516 :=
  leaf 6485 32 1794454052222433558487401896846272810268303100838900326631052143669739535 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6517 : Claim 6517 6548 :=
  leaf 6517 32 1819852638481420683188863751709605743661887690828839167769161575052272207104 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6549 : Claim 6549 6580 :=
  leaf 6549 32 34508732145329106153296444910649371391714113382475047653936855804608512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6581 : Claim 6581 6612 :=
  leaf 6581 32 1766847066835308965948823482320061150821647071298357791569343041650491397 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6613 : Claim 6613 6644 :=
  leaf 6613 32 115350377498083199547573440206711907442271068302580526177258146189938375262464 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6645 : Claim 6645 6676 :=
  leaf 6645 32 6901746758166899852224007977456454523581383374995749745118828405260288 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6677 : Claim 6677 6708 :=
  leaf 6677 32 1766847910156382038862701024542274561443590715122888888401079709579935745 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6709 : Claim 6709 6740 :=
  leaf 6709 32 1766981864516540897010828778372815455783451076844489219362211729558733830 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6741 : Claim 6741 6772 :=
  leaf 6741 32 41518318278794401620044590740674182150738271115538868773971820611174400 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6773 : Claim 6773 6804 :=
  leaf 6773 32 1766847065189791854422650089126937452107594488343793718840733038268973061 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6805 : Claim 6805 6836 :=
  leaf 6805 32 1812785223262431209102245105614236230069048272481537621716772163450392544512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6837 : Claim 6837 6868 :=
  leaf 6837 32 6901746758166703213518699206861817933227685213225454615297787869331456 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6869 : Claim 6869 6900 :=
  leaf 6869 32 1766847066423895164008492565125716538349952470899815369522648925161848833 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6901 : Claim 6901 6932 :=
  leaf 6901 32 1819852503681690561311753296354925288632658575431486120357851845264473589504 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6933 : Claim 6933 6964 :=
  leaf 6933 32 34508732145329056730321097992372166926828589644537887792666903006217216 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6965 : Claim 6965 6996 :=
  leaf 6965 32 1794454473471600232717645266195010389559042454034772770211097195263229961 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c6997 : Claim 6997 7028 :=
  leaf 6997 32 1825153395355332387258820519528417076309811060639613201160256800209103684864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7029 : Claim 7029 7060 :=
  leaf 7029 32 34508732151756809290475098304025303150246853996083414444429691783806976 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7061 : Claim 7061 7092 :=
  leaf 7061 32 1766847068480844908778706457878849514984569606183001100187556107622744069 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7093 : Claim 7093 7124 :=
  leaf 7093 32 4088484242696916281347090926593556671649554245994487076339291949950572691712 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7125 : Claim 7125 7156 :=
  leaf 7125 32 6901746758166801580584997546275348370863753518070008726141607960707072 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7157 : Claim 7157 7188 :=
  leaf 7157 32 1766847699531773593342134370821477278582027000733731489277989644339838981 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7189 : Claim 7189 7220 :=
  leaf 7189 32 1766981864513327020922310820390085332229392449935128241632513129973811716 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7221 : Claim 7221 7252 :=
  leaf 7221 32 27768745478541421493144940727588117268508047027937338198953002270785536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7253 : Claim 7253 7284 :=
  leaf 7253 32 1766847065189791854422650089126937452128363834234258057883530210673164289 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7285 : Claim 7285 7316 :=
  leaf 7285 32 2713877226299341345284115681732232298931768359015025153500905431770651952384 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7317 : Claim 7317 7348 :=
  leaf 7317 32 34508732145328958746387453878991457944291692628815124979225340644753408 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7349 : Claim 7349 7380 :=
  leaf 7349 32 1766847067246672551169199093296277549769869996915524065812339035516370945 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7381 : Claim 7381 7412 :=
  leaf 7381 32 2731545589107340089252823324718822325362695480860756693301079647856541828352 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7413 : Claim 7413 7444 :=
  leaf 7413 32 34508732145329056730315251985647938178558490218142164910337957614912512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7445 : Claim 7445 7476 :=
  leaf 7445 32 1794454053045185837148753206762070823861868144311408363925378272231489791 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7477 : Claim 7477 7508 :=
  leaf 7477 32 1819852665441370564215592064379918676069333648271120090359919434042582500608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7509 : Claim 7509 7540 :=
  leaf 7509 32 34508732151756809386256069608317581369507063686270986219605952244547584 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7541 : Claim 7541 7572 :=
  leaf 7541 32 1766847068481102269949857311790166779692465604305218932765847698560057345 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7573 : Claim 7573 7604 :=
  leaf 7573 32 3176791049434780735546369685587607077107930946999929428462701091295594545920 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7605 : Claim 7605 7636 :=
  leaf 7605 32 6901746758166801772509392560395295017508125263123602379450446625439744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7637 : Claim 7637 7668 :=
  leaf 7637 32 1766848331405548713092196105052698723710390776184620025709130063051554821 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7669 : Claim 7669 7700 :=
  leaf 7669 32 1766981864513327020922310797554120547522240313129442717196632059663091206 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7701 : Claim 7701 7732 :=
  leaf 7701 32 55321810972369473443003399601286376399884885777831641778788576413155328 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7733 : Claim 7733 7764 :=
  leaf 7733 32 1766847065189766746015708542403882442606898500179643718260073004999639047 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7765 : Claim 7765 7796 :=
  leaf 7765 32 1816318809552141877559621879421188438161870260831215974155697560040956232960 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7797 : Claim 7797 7828 :=
  leaf 7797 32 75919210226072341470995989052653610658998346461837462756942360673845248 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7829 : Claim 7829 7860 :=
  leaf 7829 32 1766847488495814116897842377875312196638125132683029473786360494517846017 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7861 : Claim 7861 7892 :=
  leaf 7861 32 2724478200848223338058401616735299568736330330631803026915672586057771123968 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7893 : Claim 7893 7924 :=
  leaf 7893 32 34508732145329154810035713409169607598538120450852549722471330251604992 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7925 : Claim 7925 7956 :=
  leaf 7925 32 1794454052222433558488150185684586232583192574907390374051237966448623630 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7957 : Claim 7957 7988 :=
  leaf 7957 32 1816319240911280467062823416025747746150690079430430918561059921970637964544 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c7989 : Claim 7989 8020 :=
  leaf 7989 32 34508732151756809098913155695963420427316996095588088078070869286518784 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8021 : Claim 8021 8052 :=
  leaf 8021 32 1766847067658061244609426503397545742110707234419445436700544340159037441 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8053 : Claim 8053 8084 :=
  leaf 8053 32 3183858437692251994737673658330702941476978013459020478683061106612532936960 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8085 : Claim 8085 8116 :=
  leaf 8085 32 6901746758166850812004247862954923132762001022775061562187360113852416 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8117 : Claim 8117 8148 :=
  leaf 8117 32 1766847910156382039246573198596711754692597684463673094751709062951403521 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8149 : Claim 8149 8180 :=
  leaf 8149 32 8834370123626864339255500823361760756668877167742522591644081234416503302 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8181 : Claim 8181 8212 :=
  leaf 8181 32 1760053158629638704898370146256629521270493757861187274698736493171638272 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8213 : Claim 8213 8244 :=
  leaf 8213 32 1766847065189791854422650089126937453400496213159603809162190749589438469 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8245 : Claim 8245 8276 :=
  leaf 8245 32 1816318809552138638575126419928212843648759285570707485501068871467863650048 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8277 : Claim 8277 8308 :=
  leaf 8277 32 34508732145328958746381607872442134332618877887066574228611922927878144 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8309 : Claim 8309 8340 :=
  leaf 8309 32 1766847488495814116897458002944693839501325421432810119548562140777873409 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8341 : Claim 8341 8372 :=
  leaf 8341 32 15901650542960160807206548096405482611668049037725310262183913872722756864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8373 : Claim 8373 8404 :=
  leaf 8373 32 34508732145329105770181328703915391063172504075264892892055392661603328 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8405 : Claim 8405 8436 :=
  leaf 8405 32 1794454053045185837148753206762070823861868144311408400818866419666976775 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8437 : Claim 8437 8468 :=
  leaf 8437 32 2735086131063347100298409247162503513370626235690322906038389561254805243136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8469 : Claim 8469 8500 :=
  leaf 8469 32 7115754403852209556286562004422365573903502075831249774819780722511904768 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8501 : Claim 8501 8532 :=
  leaf 8501 32 1766847067658061244609426503397545742100322323789725761279621120794361861 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8533 : Claim 8533 8564 :=
  leaf 8533 32 4084950602488904779298700666351770721824293181984895742277740028683674976512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8565 : Claim 8565 8596 :=
  leaf 8565 32 6901746758166854643243100027851974165226930967745666073203633838686208 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8597 : Claim 8597 8628 :=
  leaf 8597 32 1766847488084463085974099500630992668395553549389222035371739330669248517 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8629 : Claim 8629 8660 :=
  leaf 8629 32 8834262283840195736696322155301410636451940211802194288708876927821155078 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8661 : Claim 8661 8692 :=
  leaf 8661 32 41572238172122647339291011369120113207040945510167403225560550320701440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8693 : Claim 8693 8724 :=
  leaf 8693 32 1766847065189791854422650089126937446806260108833206783223100367320776705 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8725 : Claim 8725 8756 :=
  leaf 8725 32 3625570311724986008471340785446903911498097964980733626577700584796985492736 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8757 : Claim 8757 8788 :=
  leaf 8757 32 34508732145328958746381607872442134332618877889484296740632665310429184 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8789 : Claim 8789 8820 :=
  leaf 8789 32 1766847169679343798539549807200884262949442322312207803147244803606249473 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8821 : Claim 8821 8852 :=
  leaf 8821 32 1823386197811247329970919891356411124303184116264759036752456017922414871808 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8853 : Claim 8853 8884 :=
  leaf 8853 32 20705239451747929155445740261093887273656195831003892139678739401344000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8885 : Claim 8885 8916 :=
  leaf 8885 32 1794454055102066533800260759455782302058556433996153224496028288505282574 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8917 : Claim 8917 8948 :=
  leaf 8917 32 2728012002817566775320127390427793220655796106232645527469877070111741052676 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8949 : Claim 8949 8980 :=
  leaf 8949 32 34508732145329106153296444910475146819850592889181799854931790480343040 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c8981 : Claim 8981 9012 :=
  leaf 8981 32 1766847699531836364360242372473629933186402486113470102345793879774134277 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9013 : Claim 9013 9044 :=
  leaf 9013 32 21723384796251622207227481523511972718135391817793179657598401901638421840128 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9045 : Claim 9045 9076 :=
  leaf 9045 32 6901746758166801963707421261110232057532306620814588347811130620575744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9077 : Claim 9077 9108 :=
  leaf 9077 32 1766847699531798702132199802761004838956608798605624308839780641480441861 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9109 : Claim 9109 9140 :=
  leaf 9109 32 8834370123626864339255500800481193800999848496225774040031090176254019078 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9141 : Claim 9141 9172 :=
  leaf 9141 32 34481772198668060784174645077740924915006886887862357088781254678085632 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9173 : Claim 9173 9204 :=
  leaf 9173 32 1766847065189766746015708542403882111618742639105852726538284002427011077 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9205 : Claim 9205 9236 :=
  leaf 9205 32 1816318917391922105855800551606069887617487805872875216797503483280351036672 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9237 : Claim 9237 9268 :=
  leaf 9237 32 34508732145328958746387453879340587652752575497165099155134043144650752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9269 : Claim 9269 9300 :=
  leaf 9269 32 1766847169679331244321858622908127179807825778964367786458317902884306945 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9301 : Claim 9301 9332 :=
  leaf 9301 32 2724478200848223338058401616735299569416895064473679953842710312772435969280 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9333 : Claim 9333 9364 :=
  leaf 9333 32 34508732145329056730321097992375569750497800888500358319077807867626496 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9365 : Claim 9365 9396 :=
  leaf 9365 32 1766847067658023581999014183312962722031294204075937450133255815911112711 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9397 : Claim 9397 9428 :=
  leaf 9397 32 2724478497407636701823846299619300083660288720790428157353698735114888152832 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9429 : Claim 9429 9460 :=
  leaf 9429 32 34508732151756809673598983520671742311697131276954031935095832492179456 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9461 : Claim 9461 9492 :=
  leaf 9461 32 1766847067658098907219838823482128759495317878271880047531486941311991813 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9493 : Claim 9493 9524 :=
  leaf 9493 32 4084950440832480187366769074095372504349469543468071710061294701204589248768 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9525 : Claim 9525 9556 :=
  leaf 9525 32 6901746758166801868290363864687573236768334949684396695789425221763072 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9557 : Claim 9557 9588 :=
  leaf 9557 32 1766848644051427158324814887858371081206602325671406011314315012673175557 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9589 : Claim 9589 9620 :=
  leaf 9589 32 8834262283846648597280299640335274276774902367859224215850920257693680895 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9621 : Claim 9621 9652 :=
  leaf 9621 32 41572238172122647339291010432488814868754772325309344849719833820987392 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9653 : Claim 9653 9684 :=
  leaf 9653 32 1766847065189791854424152512810113622965964026377992276854194383928950791 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9685 : Claim 9685 9716 :=
  leaf 9685 32 1819852611521488503589029229536069835014408015712796998316642846570920806144 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9717 : Claim 9717 9748 :=
  leaf 9717 32 34508732145328958746387453878991457944291692628815290999919805007462400 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9749 : Claim 9749 9780 :=
  leaf 9749 32 1766847069714904278650904649435654903475038074584803015671976813639172097 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9781 : Claim 9781 9812 :=
  leaf 9781 32 1830453586070360867289253081359382799727623478812739834106571912301546308864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9813 : Claim 9813 9844 :=
  leaf 9813 32 1760053158629638655188046039330420076029405250700942176126742542212464640 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9845 : Claim 9845 9876 :=
  leaf 9845 32 1794454474294352511377499998434181558543597419891789966121823289542770697 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9877 : Claim 9877 9908 :=
  leaf 9877 32 2728012191537193445374605953074062866709920513757258893980027064247176791296 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9909 : Claim 9909 9940 :=
  leaf 9909 32 7101896991265294225894941659301170857832912598498722142080510837626306560 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9941 : Claim 9941 9972 :=
  leaf 9941 32 1766847066835371736966177349127699508715879147962518852017275829481832453 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c9973 : Claim 9973 10004 :=
  leaf 9973 32 6795293945939053006578200939735054177908980373091075080428952232834164064512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10005 : Claim 10005 10036 :=
  leaf 10005 32 6901746758166802155270825370983670255243890556346048404725195358666752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10037 : Claim 10037 10068 :=
  leaf 10037 32 1766847699531773593342134370821477279833370543640624947753839259681882113 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10069 : Claim 10069 10100 :=
  leaf 10069 32 8834262283846648597280299668657302686959221703779281095250615264121718792 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10101 : Claim 10101 10132 :=
  leaf 10101 32 55321810972369424594713880596831320633490397124822062176694810072645632 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10133 : Claim 10133 10164 :=
  leaf 10133 32 1766847065189804408626120862488465126365666558049581510192349372785557509 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10165 : Claim 10165 10196 :=
  leaf 10165 32 2720944614558458096478537389750009000863641321112986486329426335506477614848 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10197 : Claim 10197 10228 :=
  leaf 10197 32 34508732145328958363263568662519243354704935841237829074538361075597312 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10229 : Claim 10229 10260 :=
  leaf 10229 32 1766847066423920272416930689525398781944231043693530105398477418819813377 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10261 : Claim 10261 10292 :=
  leaf 10261 32 2731545589107336875376734806738271242799640347348943917355418011854950106884 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10293 : Claim 10293 10324 :=
  leaf 10293 32 34508732145329105770172559694614759925987685320657413702070755202761728 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10325 : Claim 10325 10356 :=
  leaf 10325 32 1794454475117104790039599597188292994410513245651859372750740896141082632 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10357 : Claim 10357 10388 :=
  leaf 10357 32 1828686954685159034040876659198259126741184711754528033472372888027917845760 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10389 : Claim 10389 10420 :=
  leaf 10389 32 7101896991265294180494761261149213428966881919170812688055828785194401792 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10421 : Claim 10421 10452 :=
  leaf 10421 32 1766847489730024137211672311750801346197721892213056891598884124391047169 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10453 : Claim 10453 10484 :=
  leaf 10453 32 3180324851402478668250774253214953691545154197590992549239055351526260211968 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10485 : Claim 10485 10516 :=
  leaf 10485 32 34616571931997708521284391778469167388975499031473582456045806437859328 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10517 : Claim 10517 10548 :=
  leaf 10517 32 1766848121603717654638425730294302174899290090383070906281404396596166661 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10549 : Claim 10549 10580 :=
  leaf 10549 32 8834424043520198640535090157436533904350676360013337505315578749223175684 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10581 : Claim 10581 10612 :=
  leaf 10581 32 1760107078522973030793663259483545324971373313322351610299321448380039168 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10613 : Claim 10613 10644 :=
  leaf 10613 32 1766847065189791854424146666803564299364675805355740511712142492080406533 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10645 : Claim 10645 10676 :=
  leaf 10645 32 1816318917391922118410004023561192505530186936833779879054337584216705860864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10677 : Claim 10677 10708 :=
  leaf 10677 32 48312224838910086321259888606820170655030319180761554408410730131947520 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10709 : Claim 10709 10740 :=
  leaf 10709 32 1766847068069424829738887943521956325086153662798900680485334605766393857 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10741 : Claim 10741 10772 :=
  leaf 10741 32 5894201835060648039206925851048735673035815246761347275122401684689032054528 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10773 : Claim 10773 10804 :=
  leaf 10773 32 48312224838910233345047917425718134442562718009164755223495894032778240 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10805 : Claim 10805 10836 :=
  leaf 10805 32 1794454053045185837148753206762070823861868144311408363925378272231620622 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10837 : Claim 10837 10868 :=
  leaf 10837 32 1832220783614445924577153709554313916437205405818072669870226656666321159424 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10869 : Claim 10869 10900 :=
  leaf 10869 32 34508732151756809577818012216553688664300442080059634171952740564008960 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10901 : Claim 10901 10932 :=
  leaf 10901 32 1766847087404141040871588844818544700898797967821378126604060856351784965 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10933 : Claim 10933 10964 :=
  leaf 10933 32 4081416746600490760014358151258622750616310607142424172076130807088611853572 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10965 : Claim 10965 10996 :=
  leaf 10965 32 34508732145329204616151022061846297405215011602903393084416909757186048 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c10997 : Claim 10997 11028 :=
  leaf 10997 32 1766873922292424172873190008033074241083784997775313395056731053038305285 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11029 : Claim 11029 11060 :=
  leaf 11029 32 1766981864513327020922310820434685801779393498222016591827181016411276806 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11061 : Claim 11061 11092 :=
  leaf 11061 32 41572238172128679624866666879985170512118163032062766364985014607740928 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11093 : Claim 11093 11124 :=
  leaf 11093 32 1766847065189804408626120862488465129013737638989721951671425639272284167 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11125 : Claim 11125 11156 :=
  leaf 11125 32 2720944668478359465470038274001162940088442065360591361108938339390528161536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11157 : Claim 11157 11188 :=
  leaf 11157 32 48312224838910086512813062205582102805509200208411976271095767733698560 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11189 : Claim 11189 11220 :=
  leaf 11189 32 1766847067246647442669098509206475794103304874807525063742046824102035457 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11221 : Claim 11221 11252 :=
  leaf 11221 32 2795152083439358711241733516765016310049994420348704712167574842329182242048 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11253 : Claim 11253 11284 :=
  leaf 11253 32 48312224838910331424765455845267563204518094702847365361866373171577856 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11285 : Claim 11285 11316 :=
  leaf 11285 32 1794454053045185837149501495600384246155988430945759100831442109693755399 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11317 : Claim 11317 11348 :=
  leaf 11317 32 3629110745841209571067557782537662057723147780481363461428187240005703566592 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11349 : Claim 11349 11380 :=
  leaf 11349 32 7115700483962089180326909901259955033588735373951131623414382816336609280 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11381 : Claim 11381 11412 :=
  leaf 11381 32 1766847068480857462982177231240377178629586738587271597054888408525635589 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11413 : Claim 11413 11444 :=
  leaf 11413 32 3180324905325669464527280232169530176523985357803458331655559242966548612356 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11445 : Claim 11445 11476 :=
  leaf 11445 32 6901746758166851195125210076328061617843555627169388038825702435389440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11477 : Claim 11477 11508 :=
  leaf 11477 32 1766847910979134317907924508512858221152766299579607869708992294684786695 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11509 : Claim 11509 11540 :=
  leaf 11509 32 8834370123633292091432536795881992154736389377607801135981090602670361094 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11541 : Claim 11541 11572 :=
  leaf 11541 32 1760160998416307454577123660490358378969264087014589181297957737439756288 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11573 : Claim 11573 11604 :=
  leaf 11573 32 1766847065189804408627623286171641294555195114656056651086481898200236037 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11605 : Claim 11605 11636 :=
  leaf 11605 32 3625570311724990873225185710119009900916083227698554315879296846323595086080 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11637 : Claim 11637 11668 :=
  leaf 11637 32 48312224838910086321256965603546869978661594327009825374956411003404288 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11669 : Claim 11669 11700 :=
  leaf 11669 32 1766847491786860894151030696177528646973982540887871867246683757119864833 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11701 : Claim 11701 11732 :=
  leaf 11701 32 1828686739005585696835758301839190963774851290686953820307621137769331689220 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11733 : Claim 11733 11764 :=
  leaf 11733 32 34508732145329105770178405700642090386803857523638610978601576735769600 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11765 : Claim 11765 11796 :=
  leaf 11765 32 8875645804852304283057561010296612360370826236392594669681099736814125311 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11797 : Claim 11797 11828 :=
  leaf 11797 32 2728012110657353469031093510625293547229180034766982184555911952084507034884 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11829 : Claim 11829 11860 :=
  leaf 11829 32 7364271192230004251993517164911573688959162531231309845135878998882058240 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11861 : Claim 11861 11892 :=
  leaf 11861 32 1766847489729980197499530450992003816624976420173982619190569695437193221 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11893 : Claim 11893 11924 :=
  leaf 11893 32 4092017990748844307880189918925929982829519526077692870369644509044452361472 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11925 : Claim 11925 11956 :=
  leaf 11925 32 34616571931997709287184324821904427374947741096693062424117511343636480 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11957 : Claim 11957 11988 :=
  leaf 11957 32 1766847699531811255952546690906060295966637644584999638694175295739592711 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c11989 : Claim 11989 12020 :=
  leaf 11989 32 12368118173076992408108626682764863066600426206700304097427082574806649350 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12021 : Claim 12021 12052 :=
  leaf 12021 32 69179223559284902489030034863005291115237832550455358570863757447200768 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12053 : Claim 12053 12084 :=
  leaf 12053 32 1766847065189791854422655935133486778403685175086461928710697710506213381 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12085 : Claim 12085 12116 :=
  leaf 12085 32 2720944614558456445600780983047080715999196436016664688023229173826628617472 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12117 : Claim 12117 12148 :=
  leaf 12117 32 48312224838910086321256965603895319122388636553958749796618224630038528 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12149 : Claim 12149 12180 :=
  leaf 12149 32 1766847488495864333712473760159735980905615673822552306920294115503964161 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12181 : Claim 12181 12212 :=
  leaf 12181 32 3639704980405075139215959446142837413041709103490112492158456854037389117188 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12213 : Claim 12213 12244 :=
  leaf 12213 32 34616571931997660055750459492597371878933148892055020265884493390349824 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12245 : Claim 12245 12276 :=
  leaf 12245 32 1794454054690690394469959248917040006419218649294163192811865909066662143 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12277 : Claim 12277 12308 :=
  leaf 12277 32 2735079498916467006349426700645592899631183530852037311585289677338338134276 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12309 : Claim 12309 12340 :=
  leaf 12309 32 34616571938425460697949131464754966417116413483172163061137531455209472 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12341 : Claim 12341 12372 :=
  leaf 12341 32 1766847700354563534614652135666372606259961344598509860968198912474677255 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12373 : Claim 12373 12404 :=
  leaf 12373 32 3641471935311285696705808497139959410525490434751923019056445788770143305988 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12405 : Claim 12405 12436 :=
  leaf 12405 32 34616571931997708904408276995116967679893460066198016551925114761969664 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12437 : Claim 12437 12468 :=
  leaf 12437 32 1766847910156394593642360049411686731097675518930237985687567436372836357 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12469 : Claim 12469 12500 :=
  leaf 12469 32 8834424043520223748942031681279026375227784452155672284016164121465587208 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12501 : Claim 12501 12532 :=
  leaf 12501 32 42650636038809653728226768297317953167224217992168494536296118070870016 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12533 : Claim 12533 12564 :=
  leaf 12533 32 1766847065189791854422655935133486778388108205287530708626203439612166151 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12565 : Claim 12565 12596 :=
  leaf 12565 32 2720944722398247978957185086375784469783074109077270784697027432684665702144 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12597 : Claim 12597 12628 :=
  leaf 12597 32 48312224838910086321256965603895319122388636558790062749987198455578624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12629 : Claim 12629 12660 :=
  leaf 12629 32 1766847169679306135914174633353307413656824009233427254463149876741472257 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12661 : Claim 12661 12692 :=
  leaf 12661 32 2724478200848226551934490134715850653341079827928523412855523126415298921732 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12693 : Claim 12693 12724 :=
  leaf 12693 32 48420064625578836095791451097229213486893930302416911590854070615737344 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12725 : Claim 12725 12756 :=
  leaf 12725 32 1794454475117104790038103019511666149801503643405362506419097901568950279 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12757 : Claim 12757 12788 :=
  leaf 12757 32 21728685580083841526751339360908651030837511382165485169825555454769655973636 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12789 : Claim 12789 12820 :=
  leaf 12789 32 7115700483962089180326909901260129258160598894444424871213387881660874752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12821 : Claim 12821 12852 :=
  leaf 12821 32 1766847067658067521711167736084858904159874654679130400886343244970393607 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12853 : Claim 12853 12884 :=
  leaf 12853 32 4989576299671069874448309630568691167855595259899688346297536688645411439876 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12885 : Claim 12885 12916 :=
  leaf 12885 32 7009586544835404810233387738898688803035055620858339645047148107595776 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12917 : Claim 12917 12948 :=
  leaf 12917 32 1766847702822807816775366021915805952645943495231660153743826464008110087 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12949 : Claim 12949 12980 :=
  leaf 12949 32 8834262283846648597280299674589218901717980394989944843037564775281198643 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c12981 : Claim 12981 13012 :=
  leaf 12981 32 55375730865703774914163445294297584472048905557302116439486308418650112 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13013 : Claim 13013 13044 :=
  leaf 13013 32 1766847065189804408627623286171641294544811550905099755052785916451356679 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13045 : Claim 13045 13076 :=
  leaf 13045 32 2724478362607908199438983574074151631883327747001458294459671211478245181184 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13077 : Claim 13077 13108 :=
  leaf 13077 32 48312224838910086321259888606821531784498002937033148865603074273640448 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13109 : Claim 13109 13140 :=
  leaf 13109 32 1766847488495851779509002986798208306678697702180651872596108351093014529 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13141 : Claim 13141 13172 :=
  leaf 13141 32 2795152083439358711241733516765016309369429767636466199847661290045436856068 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13173 : Claim 13173 13204 :=
  leaf 13173 32 62223557319159963479096097210271814726432444163579251561350578367955968 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13205 : Claim 13205 13236 :=
  leaf 13205 32 1808257967810685917613720820074533623021295335418193400736585067667194111 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13237 : Claim 13237 13268 :=
  leaf 13237 32 2735079552836363554526794807971547538326444952818866876650162257663560516864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13269 : Claim 13269 13300 :=
  leaf 13269 32 14183196582859081323210475207158302859886483483930756447371432130118746112 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13301 : Claim 13301 13332 :=
  leaf 13301 32 1766847067658092630118851725639678346000014957239814718975594462225956869 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13333 : Claim 13333 13364 :=
  leaf 13333 32 4084950602489730745453451283953956481758037199479076503038094856663806771460 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13365 : Claim 13365 13396 :=
  leaf 13365 32 34616571931997708712492650990472557307031270983725608507024481233993728 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13397 : Claim 13397 13428 :=
  leaf 13397 32 1766847910979146871727528953826149575534202061177522664305121742876114949 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13429 : Claim 13429 13460 :=
  leaf 13429 32 12368118173083420160285662672233577446371275809389972698568384675196176904 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13461 : Claim 13461 13492 :=
  leaf 13461 32 55375730865703823954011983992917066552838899468973854577662887448346624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13493 : Claim 13493 13524 :=
  leaf 13493 32 1766847065189804408627623286171641297234420452116362254456835225243549703 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13525 : Claim 13525 13556 :=
  leaf 13525 32 2720944614560103613590062066571279090659583962397948552699451794999037920512 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13557 : Claim 13557 13588 :=
  leaf 13557 32 34508732145328958746390376882614568893855142225424980961370281982623744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13589 : Claim 13589 13620 :=
  leaf 13589 32 1766847489318604058169606007875693225155152109017776108854266659112288257 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13621 : Claim 13621 13652 :=
  leaf 13621 32 3632637592144316097340305050097710770476406470109865792780548483631477164292 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13653 : Claim 13653 13684 :=
  leaf 13653 32 48420064625578836095791451097489869779955292101244522492507269646845440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13685 : Claim 13685 13716 :=
  leaf 13685 32 1808257967810685917614469108912847045325800057313288764371034710699737096 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13717 : Claim 13717 13748 :=
  leaf 13717 32 1832220756654499257426513914887298829417574793582754214774271661263881701124 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13749 : Claim 13749 13780 :=
  leaf 13749 32 7115808323748757783269212454536949551272880199809692366301485224066875392 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13781 : Claim 13781 13812 :=
  leaf 13781 32 1766847489729992751703001224353531819181593785950852880722759504265871367 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13813 : Claim 13813 13844 :=
  leaf 13813 32 4989576245735547460728950225677075778147120892002021277943686901294367245572 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13845 : Claim 13845 13876 :=
  leaf 13845 32 34616571931997757560789477592491472954124485279352159885306172308258816 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13877 : Claim 13877 13908 :=
  leaf 13877 32 1766847910156382039247327333442097176795899245701746084101799700053688325 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13909 : Claim 13909 13940 :=
  leaf 13909 32 8834477963419985802398656999336549639654488725496830470190468660931332102 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13941 : Claim 13941 13972 :=
  leaf 13941 32 55429650759038027153895471571426665889999253432514789956692117039415296 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c13973 : Claim 13973 14004 :=
  leaf 13973 32 1766847065189804408627617440165091970953906814405642445467068707713187847 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14005 : Claim 14005 14036 :=
  leaf 14005 32 2724478362607911425869275562850944808052783735650030996987393513711781021440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14037 : Claim 14037 14068 :=
  leaf 14037 32 34508732145328958746387453879341268217486419228583550663668146699829248 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14069 : Claim 14069 14100 :=
  leaf 14069 32 1766847489318591504058548906045873206697661357090494383853152276207697921 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14101 : Claim 14101 14132 :=
  leaf 14101 32 3632637592144319311216393568078351057381385356057275394666164223259806009092 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14133 : Claim 14133 14164 :=
  leaf 14133 32 48312224838910282384905225133813833330674388328369118709967888891053568 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14165 : Claim 14165 14196 :=
  leaf 14165 32 1808258178435269254728094215910588990372544566925434967625937090265939977 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14197 : Claim 14197 14228 :=
  leaf 14197 32 3632637942625268299964350528392150374608256082287815037282996553020852274948 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14229 : Claim 14229 14260 :=
  leaf 14229 32 7102004831055176606558704663799833979253476423858563282734872628350222336 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14261 : Claim 14261 14292 :=
  leaf 14261 32 1766847490552776415872281178834835258439998720047323479019566124610682887 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14293 : Claim 14293 14324 :=
  leaf 14293 32 4989576245735544246852861707719405258796628629020031880485435991672469062916 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14325 : Claim 14325 14356 :=
  leaf 14325 32 34616571931997709095613613203844334662645139656990717252784017335451648 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14357 : Claim 14357 14388 :=
  leaf 14357 32 1766848121603717655023800328032263982630981919665793368586912441160499209 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14389 : Claim 14389 14420 :=
  leaf 14389 32 8834370123633292091432536795926509935671147508209672168498605653324005126 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14421 : Claim 14421 14452 :=
  leaf 14421 32 55429650759038076385314721932707731028148993420728542195943011409526784 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14453 : Claim 14453 14484 :=
  leaf 14453 32 1766847065189804408627623286171641297213651423138547972471388427065360389 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14485 : Claim 14485 14516 :=
  leaf 14485 32 2724478362607914627191160610023791217380217145446902508252537234269421963008 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14517 : Claim 14517 14548 :=
  leaf 14517 32 62115717532491214087691342939960139127920640261749139313259137504182272 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14549 : Claim 14549 14580 :=
  leaf 14549 32 1766847489318604058170357219717629758201528246770009944428812209551376385 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14581 : Claim 14581 14612 :=
  leaf 14581 32 2728011894977783320593656729717336489692170062197310373902075318749158704900 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14613 : Claim 14613 14644 :=
  leaf 14613 32 48420064625578884944083893193814483556742735182496304676394959707899392 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14645 : Claim 14645 14676 :=
  leaf 14645 32 8861842312158723155482691498572058309476308612165323551827835681008975886 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14677 : Claim 14677 14708 :=
  leaf 14677 32 2724478416527799914248015433621686473140968043796321894198111474343215367428 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14709 : Claim 14709 14740 :=
  leaf 14709 32 7115808323748757786525765478966166356078490125070242254581899304730951680 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14741 : Claim 14741 14772 :=
  leaf 14741 32 1766847489730042968516136028961328749597785999785170125802519351557423105 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14773 : Claim 14773 14804 :=
  leaf 14773 32 3180324905324027173846048292396764604687906809910314990932819855476286031108 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14805 : Claim 14805 14836 :=
  leaf 14805 32 34508732145329106536432022140221594334195314287385054025594801362108416 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14837 : Claim 14837 14868 :=
  leaf 14837 32 1766847910979159426314871901242462886660403808360649475262903905842954247 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14869 : Claim 14869 14900 :=
  leaf 14869 32 12368118173083420160285662678165576349745195971734607989615257149463857158 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14901 : Claim 14901 14932 :=
  leaf 14901 32 62277477212494363508866845919875842815175297832352033334912037062509568 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14933 : Claim 14933 14964 :=
  leaf 14933 32 1766847065189791854424152512810113625832112129973714189115983172418797575 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14965 : Claim 14965 14996 :=
  leaf 14965 32 2724478200848231410411234822040409541608380149563065246797630703601918674688 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c14997 : Claim 14997 15028 :=
  leaf 14997 32 48312224838910086512821831215406088223018421077054939390390393519538176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15029 : Claim 15029 15060 :=
  leaf 15029 32 1766847699943187395283595028781130240468436985943214243166152864171622401 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15061 : Claim 15061 15092 :=
  leaf 15061 32 2729778742042561704923240027218079408207997546094185992860196080508341585668 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15093 : Claim 15093 15124 :=
  leaf 15093 32 48420064625578836095794374101200093015450501944500965480668795251000832 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15125 : Claim 15125 15156 :=
  leaf 15125 32 1808257967810685917612972531236220200737559484044596735291872775066812428 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15157 : Claim 15157 15188 :=
  leaf 15157 32 2728012245457086804784292483960368981646768669269283695358104985628727183108 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15189 : Claim 15189 15220 :=
  leaf 15189 32 7115808323748757782694526626712241229388500064628326459337946200667127808 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15221 : Claim 15221 15252 :=
  leaf 15221 32 1766847489729980197499530450992003819293817005465710278800737582558281735 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15253 : Claim 15253 15284 :=
  leaf 15253 32 4989576299656263547308506545892427197256117305877061497628170521870088537348 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15285 : Claim 15285 15316 :=
  leaf 15285 32 34616571932003814557852807410142251597819438973487161158848448915636224 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15317 : Claim 15317 15348 :=
  leaf 15317 32 1766847910156394593450798106803624848353976473595603275020112524153520133 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15349 : Claim 15349 15380 :=
  leaf 15349 32 12368118173083420160285662666747595828944577121264503320370487836339613704 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15381 : Claim 15381 15412 :=
  leaf 15381 32 55429650765465877410646053687968494024760049983020936687411727479930880 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15413 : Claim 15413 15444 :=
  leaf 15413 32 1766847065189804408626126708495014447313690925904230291879550226751160325 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15445 : Claim 15445 15476 :=
  leaf 15445 32 4533729756940972102054523808143345286596891527643461666655269964623906866944 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15477 : Claim 15477 15508 :=
  leaf 15477 32 48312224838910086512813062205582102805509200205998680977652732823404544 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15509 : Claim 15509 15540 :=
  leaf 15509 32 1766847489318604058169606007875692897946988519411265733951546737838981121 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15541 : Claim 15541 15572 :=
  leaf 15541 32 2735079283238542362469311125762463133618602122854948044858813779892122945284 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15573 : Claim 15573 15604 :=
  leaf 15573 32 48420064625578836095791451097228532922160011982692522075919084639290880 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15605 : Claim 15605 15636 :=
  leaf 15605 32 8875646538747336848315455811412867780949151617149115770786393977399083017 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15637 : Claim 15637 15668 :=
  leaf 15637 32 3632637807825534964211153051623422787793837540809382169358486494555748698372 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15669 : Claim 15669 15700 :=
  leaf 15669 32 7115808323745543906797570588769393412498611117817070627515746710431268864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15701 : Claim 15701 15732 :=
  leaf 15701 32 1766847700354594920122580780231878362912956937839919458804373593742966793 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15733 : Claim 15733 15764 :=
  leaf 15733 32 4546097686396889080583482745368591453878654875756236798306328647301121180932 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15765 : Claim 15765 15796 :=
  leaf 15765 32 34616571931997757752703642095324327852204952016430109489929685307555840 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15797 : Claim 15797 15828 :=
  leaf 15797 32 1794454896366296573249231320576925982496084295615257147439776099308208135 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15829 : Claim 15829 15860 :=
  leaf 15829 32 12368118173083420160285662666702994678829882795919895347199798545095854598 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15861 : Claim 15861 15892 :=
  leaf 15861 32 48285264892249191998729835413207851365062013138644242943605868215730176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15893 : Claim 15893 15924 :=
  leaf 15893 32 1766847065189804408627623286171641294586349767317053347552354700030771207 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15925 : Claim 15925 15956 :=
  leaf 15925 32 3629104113694331335140688910501918630033015274942908672635379106821089527552 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15957 : Claim 15957 15988 :=
  leaf 15957 32 48312224838910086512821831215406768787752264199170922443631174453624832 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c15989 : Claim 15989 16020 :=
  leaf 15989 32 1766847069303565801934008614334749319724088498676680605200214056449409025 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16021 : Claim 16021 16052 :=
  leaf 16021 32 2724478200848226551934490134715939856321873950738002205785815185423574501124 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16053 : Claim 16053 16084 :=
  leaf 16053 32 48420064632006588272824489285324700279810759659174194502124171484530176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16085 : Claim 16085 16116 :=
  leaf 16085 32 8861842734230642108372041311321653635405559517542189075811586544234987529 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16117 : Claim 16117 16148 :=
  leaf 16117 32 2735079444996580099800324147284038274172106940437037905883139301007845361412 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16149 : Claim 16149 16180 :=
  leaf 16149 32 7115808323748757832117507819637156911445272819869047904108949049373163520 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16181 : Claim 16181 16212 :=
  leaf 16181 32 1766847701177560620242186948455333371042406003162853167324425830495879173 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16213 : Claim 16213 16244 :=
  leaf 16213 32 4088484296721720197914270644926523899220589748574037344719146530760397161732 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16245 : Claim 16245 16276 :=
  leaf 16245 32 34616571931997708999837026404638273724003062456347644925003492015277056 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16277 : Claim 16277 16308 :=
  leaf 16277 32 1766847917561165101396225296500986169862053746022750373649676027874574343 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16309 : Claim 16309 16340 :=
  leaf 16309 32 12368118173083420160285662666747594808097476358449112948189006465068959487 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16341 : Claim 16341 16372 :=
  leaf 16341 32 82982716252866079103756853403973001566829745275220019147956739551330304 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16373 : Claim 16373 16404 :=
  leaf 16373 32 1766847065189804408628371575009954719507771868234059441184585968314351625 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16405 : Claim 16405 16436 :=
  leaf 16405 32 2724478308689660369695025190839410936225259247285585902762026342157151110912 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16437 : Claim 16437 16468 :=
  leaf 16437 32 48312224838910086512824754218680750028854829687073780322227128188862464 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16469 : Claim 16469 16500 :=
  leaf 16469 32 1794454685330349650433721350164131028913878594176882650721099434597482497 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16501 : Claim 16501 16532 :=
  leaf 16501 32 3632637592144316097340305050097710770476406551239504207387086064223816517380 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16533 : Claim 16533 16564 :=
  leaf 16533 32 310740345696954561106339565286041881225583089187840157213522962709283840 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16565 : Claim 16565 16596 :=
  leaf 16565 32 1808257967810685917613720820074882072175406970121849551591656190974165011 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16597 : Claim 16597 16628 :=
  leaf 16597 32 2728012083697410015756542233967619806185037281071774105283060892917934982916 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16629 : Claim 16629 16660 :=
  leaf 16629 32 10649502453305526491475664763731928309811874628102686706317258041596116992 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16661 : Claim 16661 16692 :=
  leaf 16661 32 1766847067658073798813651411603936164912258892726792948498395959151755271 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16693 : Claim 16693 16724 :=
  leaf 16693 32 115353911354075694969092847456711119116430957690783816827545322549416168523012 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16725 : Claim 16725 16756 :=
  leaf 16725 32 34616571931997758135475305551004266029688359928902433020643139687350272 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16757 : Claim 16757 16788 :=
  leaf 16757 32 1766848121603730209225774523717164806999477848169836147077773048049631233 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16789 : Claim 16789 16820 :=
  leaf 16789 32 1821619512506148973653582303427585359697646943856341386236735609228085954568 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16821 : Claim 16821 16852 :=
  leaf 16821 32 55375730865703824145582695610977159265141499971758800228123213316554752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16853 : Claim 16853 16884 :=
  leaf 16853 32 1766847065189804408627623286171641294565579787601298339127822518547578887 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16885 : Claim 16885 16916 :=
  leaf 16885 32 2724478362609553716550508252299788849130962853418810624243409555011695281920 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16917 : Claim 16917 16948 :=
  leaf 16917 32 48312224838910085938136003390697766338638287755012368201620760849089536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16949 : Claim 16949 16980 :=
  leaf 16949 32 1766847488495851779509002986798208306678698019095710336559720045304545281 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c16981 : Claim 16981 17012 :=
  leaf 16981 32 2731545589108985593810146027338653923431535354911189976084657850242375354116 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17013 : Claim 17013 17044 :=
  leaf 17013 32 48420064625578885135648758806021130097725763034711985834364740319643136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17045 : Claim 17045 17076 :=
  leaf 17045 32 8875646437548806573063534931403752644176513829070312765428563510234251279 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17077 : Claim 17077 17108 :=
  leaf 17077 32 2733312732733177341905172511180019276822638631764908725564541012014520862468 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17109 : Claim 17109 17140 :=
  leaf 17109 32 7129611816442338910460958081045031387588195660971291546785584008667398144 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17141 : Claim 17141 17172 :=
  leaf 17141 32 1766847489730024137211678157757350675136691442270281635410385689815941127 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17173 : Claim 17173 17204 :=
  leaf 17173 32 115790322578973520025931163031083403635018113682548930717963659919507933103364 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17205 : Claim 17205 17236 :=
  leaf 17205 32 34616571931997708712486804984097458267221977058053370265316939710660608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17237 : Claim 17237 17268 :=
  leaf 17237 32 1766847910979109209500988807796700652323739272783176592112697095018053639 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17269 : Claim 17269 17300 :=
  leaf 17269 32 12368118173083420160285662678210261549604479204060484112541351578678858246 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17301 : Claim 17301 17332 :=
  leaf 17301 32 55375730865703775297287330510944023633499184702336273988936540708995072 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17333 : Claim 17333 17364 :=
  leaf 17333 32 1766847065189804408627623286171641294555195193884228683870765923919593479 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17365 : Claim 17365 17396 :=
  leaf 17365 32 3625570365646532951068281965033887166308021447365916756695169099105229080320 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17397 : Claim 17397 17428 :=
  leaf 17397 32 48312224848551714778375772868657860777065398551511530021351294339448832 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17429 : Claim 17429 17460 :=
  leaf 17429 32 1766847699943187395376395998246730579103893700247801556968927626510663681 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17461 : Claim 17461 17492 :=
  leaf 17461 32 4540796983440408881730615425006934229859869771882009203550236829685513455364 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17493 : Claim 17493 17524 :=
  leaf 17493 32 48420064625578836095782682176608208863588254574150687436046482431608320 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17525 : Claim 17525 17556 :=
  leaf 17525 32 1808257967810685917613720820074533623031679929135263055993646060224839699 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17557 : Claim 17557 17588 :=
  leaf 17557 32 3636171501955091732870318150070023359573802422190593521685636313966533019396 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17589 : Claim 17589 17620 :=
  leaf 17589 32 7115808323748757783173431483322034478419606003178940915415907474954321920 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17621 : Claim 17621 17652 :=
  leaf 17621 32 1766847702824377091826088806889944233589207068887719916313003397976096775 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17653 : Claim 17653 17684 :=
  leaf 17653 32 4088484296634097080237300295355871177376691561591679801983116250109425223430 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17685 : Claim 17685 17716 :=
  leaf 17685 32 34616571931997712352175406553682144091641794172669685072440843990794240 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17717 : Claim 17717 17748 :=
  leaf 17717 32 1766873923115189005737266725475535390516313874086805107566578889772040201 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17749 : Claim 17749 17780 :=
  leaf 17749 32 8834424043526651501119067676724340127922515017570326169005542764234147848 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17781 : Claim 17781 17812 :=
  leaf 17781 32 69233143452619252808479598802070632523193137357713200780298157509640192 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17813 : Claim 17813 17844 :=
  leaf 17813 32 1794454052222471221098568351775718586908103099328048194557844258137047047 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17845 : Claim 17845 17876 :=
  leaf 17845 32 2724478362607977310329090181417898881573407682114363426086320626434855405312 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17877 : Claim 17877 17908 :=
  leaf 17877 32 62223557319159816646870011000308217650615189458409265905641468266086400 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17909 : Claim 17909 17940 :=
  leaf 17909 32 1766847715575480689835439727187578613201086988481623116882671068515074049 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17941 : Claim 17941 17972 :=
  leaf 17941 32 3636171286275518370556792851141440779671412910901165909435373161538832828164 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c17973 : Claim 17973 18004 :=
  leaf 17973 32 48420064625578885135648758805582506126764674037141858228598995582780928 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18005 : Claim 18005 18036 :=
  leaf 18005 32 1808257545738766964724371007324938297071274925694538435394385550143848462 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18037 : Claim 18037 18068 :=
  leaf 18037 32 3632637996543516129708308911684114782445754222862063005705823600671096964868 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18069 : Claim 18069 18100 :=
  leaf 18069 32 7115808323751971708014463857713809199526264375891103365098368832414744576 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18101 : Claim 18101 18132 :=
  leaf 18101 32 1766847489729992751703001224353531488214207429228710737704012389462769671 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18133 : Claim 18133 18164 :=
  leaf 18133 32 5060250182247402146922514306855597318440702430828863847291616032942555399428 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18165 : Claim 18165 18196 :=
  leaf 18165 32 34616571931997757943906055300777033029241918724193507318317838111932416 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18197 : Claim 18197 18228 :=
  leaf 18197 32 1766848753477505328975836257948386252351110388537722271535724808917549063 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18229 : Claim 18229 18260 :=
  leaf 18229 32 12368118173083420160285662678210179541554091981166321771130483604130630152 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18261 : Claim 18261 18292 :=
  leaf 18261 32 1760160998416307405728828295390152379957614628184499838267639945458942976 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18293 : Claim 18293 18324 :=
  leaf 18293 32 1766847067658061244609432349404095068422374890970702179899448002691465223 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18325 : Claim 18325 18356 :=
  leaf 18325 32 2724478308689663596125318676113910267637947739792655038668505172712190443268 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18357 : Claim 18357 18388 :=
  leaf 18357 32 48312224838910086512821831215406088223018422314990569903937051835826176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18389 : Claim 18389 18420 :=
  leaf 18389 32 1766847699943187395283595028781130240478821579703805227929340507119484929 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18421 : Claim 18421 18452 :=
  leaf 18421 32 2733312436173763978139727828261809418083568720727363036441913808040304576260 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18453 : Claim 18453 18484 :=
  leaf 18453 32 48420064625578885135651681898150323553957622607739518814136021708506624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18485 : Claim 18485 18516 :=
  leaf 18485 32 12423144059799156359803497020930967558536470452757859152731382810032209929 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18517 : Claim 18517 18548 :=
  leaf 18517 32 3636171771554558404376716096718185695004358147240767099339559260300020942596 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18549 : Claim 18549 18580 :=
  leaf 18549 32 7129665736335673260780404722872851875110851426269752280224028844093407232 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18581 : Claim 18581 18612 :=
  leaf 18581 32 1766847700354576088817374620189935304698799108007905996719938733450264583 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18613 : Claim 18613 18644 :=
  leaf 18613 32 21283439984962417169027531121194314946000613650560124091187530963406129464580 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18645 : Claim 18645 18676 :=
  leaf 18645 32 34616571931997806983763363098946835570671988996997164693015913616703488 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18677 : Claim 18677 18708 :=
  leaf 18677 32 1766847699531811256527986653575805590976745799490938226217368234745987079 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18709 : Claim 18709 18740 :=
  leaf 18709 32 12368118173086634036374180658761261424044572622284260368341729412103801608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18741 : Claim 18741 18772 :=
  leaf 18741 32 55429650765465828562350683213281540985799195641638314260413055225626624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18773 : Claim 18773 18804 :=
  leaf 18773 32 1766847066835308965948829328326610477117757485853477886159919897396117509 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18805 : Claim 18805 18836 :=
  leaf 18805 32 115350377659842881232740542561812571778215326435012234697576841540663960143616 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18837 : Claim 18837 18868 :=
  leaf 18837 32 48312224838910086512821831215406088223018422936378312058647931667939328 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18869 : Claim 18869 18900 :=
  leaf 18869 32 1766847699943199949488201388914864023635496851825206310298562337083686913 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18901 : Claim 18901 18932 :=
  leaf 18901 32 2728011894979428825150977935759491459555292187267445569026470908360162281220 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18933 : Claim 18933 18964 :=
  leaf 18933 32 48420064625578836287353393794667621011075882942624080012343068355266560 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18965 : Claim 18965 18996 :=
  leaf 18965 32 12409340569573832068209688283600553867148841838819091670223393120496320527 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c18997 : Claim 18997 19028 :=
  leaf 18997 32 2738613139127779159140725675213687538219434727297824215924257663960327129862 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19029 : Claim 19029 19060 :=
  leaf 19029 32 7115808323748757832309069762245393018739985068619586242101137133942145024 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19061 : Claim 19061 19092 :=
  leaf 19061 32 1766847910979178257240698543262775503540644168344952431877076146576883719 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19093 : Claim 19093 19124 :=
  leaf 19093 32 115362745589297157445923607386071237961320084723658224687440426696732722595076 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19125 : Claim 19125 19156 :=
  leaf 19125 32 34616571931997708904047286090696234659097152065613979379459668683325440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19157 : Claim 19157 19188 :=
  leaf 19157 32 1808258389059890255027571605663007704959063741458309777999775863927144455 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19189 : Claim 19189 19220 :=
  leaf 19189 32 12368118173083420160285662666702993317700415112166041493989599202764916746 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19221 : Claim 19221 19252 :=
  leaf 19221 32 55672290285476216031389591745570637629783676315384945181693126864076800 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19253 : Claim 19253 19284 :=
  leaf 19253 32 1766847066835271303338417008242027465044847196618947919882712680403435527 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19285 : Claim 19285 19316 :=
  leaf 19285 32 2724478362609556930426596770280339933735701763139261578982195347784455948032 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19317 : Claim 19317 19348 :=
  leaf 19317 32 7115700483952447551965583757312585459070865979253263185454832461388251136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19349 : Claim 19349 19380 :=
  leaf 19349 32 1766847590928510472754079110945039976711727212498229260940042124040798209 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19381 : Claim 19381 19412 :=
  leaf 19381 32 3632637592145964815773714774120550628734904501650418128895103010763112974084 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19413 : Claim 19413 19444 :=
  leaf 19413 32 48420064635220513401202700548476564010629150157100300791065166766736896 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19445 : Claim 19445 19476 :=
  leaf 19445 32 1808258178435269254728094215910588990372544566925453857091868568947589129 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19477 : Claim 19477 19508 :=
  leaf 19477 32 3636171690674721629355090198059255624119524228229943971945259764020511377156 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19509 : Claim 19509 19540 :=
  leaf 19509 32 7115808323748757786717327421574402463373405197926488515835243895210442752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19541 : Claim 19541 19572 :=
  leaf 19541 32 1766847700356120255844279743657490462411637144523425295972461898994483207 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19573 : Claim 19573 19604 :=
  leaf 19573 32 115790322579075959112376585143202995782086415316654212977911602072160613434628 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19605 : Claim 19605 19636 :=
  leaf 19605 32 34616571931997709766084796926785683697299069214197388508894019511715328 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19637 : Claim 19637 19668 :=
  leaf 19637 32 1766873926406198120570489540552121778670082662686004562245039262376853511 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19669 : Claim 19669 19700 :=
  leaf 19669 32 12368118173083420160285662678210261549604479204060484112685466766754973232 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19701 : Claim 19701 19732 :=
  leaf 19701 32 55429650759038125425172029641151198526448208201038687107630191809201152 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19733 : Claim 19733 19764 :=
  leaf 19733 32 1766847065189804408628374498013229381313608037919237330957612499581009927 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19765 : Claim 19765 19796 :=
  leaf 19765 32 2728012056737474609726415723017335322177944288898919555765766930256971958016 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19797 : Claim 19797 19828 :=
  leaf 19797 32 48312224838910086512821831215406088223018422936378441185856447634800640 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19829 : Claim 19829 19860 :=
  leaf 19829 32 1808258178846683057052317768182641886959155551746056014286134891296653313 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19861 : Claim 19861 19892 :=
  leaf 19861 32 3636171286275518370556792851141351577371183643944934315399197597394408834820 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19893 : Claim 19893 19924 :=
  leaf 19893 32 62277477212494313990107604649603751914370707468842125757642854581208576 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19925 : Claim 19925 19956 :=
  leaf 19925 32 12409340567105575232227879220368622759053038509659047349218520972676235273 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19957 : Claim 19957 19988 :=
  leaf 19957 32 3643238917174155151215379652709187824529677218187317007655433814762141910788 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c19989 : Claim 19989 20020 :=
  leaf 19989 32 74255996785327362356282812847868061874019047455260425411185947894909829120 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20021 : Claim 20021 20052 :=
  leaf 20021 32 1766847067659617965840556535071839766451911511726356778170548316627730439 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20053 : Claim 20053 20084 :=
  leaf 20053 32 4989576299656263547308507294181265510678411466728515055668706226928158246148 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20085 : Claim 20085 20116 :=
  leaf 20085 32 34616571931997709287172632898183666082321967797170233043075743046762496 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20117 : Claim 20117 20148 :=
  leaf 20117 32 1766848121603730209417336466325400914294271226568469943041539694311964679 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20149 : Claim 20149 20180 :=
  leaf 20149 32 2726245209672684976830522612573401735984157826119493227715515910563995847182 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20181 : Claim 20181 20212 :=
  leaf 20181 32 55429650765465828562350683079477069794656021614049159604597822838603776 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20213 : Claim 20213 20244 :=
  leaf 20213 32 1766847065189816962831094059533168968813267342818169544753749714576277511 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20245 : Claim 20245 20276 :=
  leaf 20245 32 3629104113696805793753185281639999698191765317495729627773663691129999329536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20277 : Claim 20277 20308 :=
  leaf 20277 32 48312224845337838689857792317573936592383073346467087140290955590043136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20309 : Claim 20309 20340 :=
  leaf 20309 32 1794454685330349650435220850844032537966411566387489672920218863540174849 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20341 : Claim 20341 20372 :=
  leaf 20341 32 2735079283238542362469313370629111878356675626730424779065240679407398684934 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20373 : Claim 20373 20404 :=
  leaf 20373 32 48420064625578885135648758806195354669710978604597163299168775577863680 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20405 : Claim 20405 20436 :=
  leaf 20405 32 12409340567105575232228633355212962836570537626409591836358391358384963630 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20437 : Claim 20437 20468 :=
  leaf 20437 32 2736846345982894109112419722180459853475965460627900278877983904918915254020 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20469 : Claim 20469 20500 :=
  leaf 20469 32 10663359865892442018409838224992048056289534584794776340567992574668767232 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20501 : Claim 20501 20532 :=
  leaf 20501 32 1766847700354852281677603808197981269831856239332974414299428407816814599 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20533 : Claim 20533 20564 :=
  leaf 20533 32 5000177382044933865840210549959084549444955175960282394318517674793328706820 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20565 : Claim 20565 20596 :=
  leaf 20565 32 48473984518913186607162487939255398812658066774538785715380716868534272 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20597 : Claim 20597 20628 :=
  leaf 20597 32 1766848122426482487886380467931902758489915868374857887735212330617077767 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20629 : Claim 20629 20660 :=
  leaf 20629 32 12368172092976754461565252012240351879403563927487317203534011470826441222 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20661 : Claim 20661 20692 :=
  leaf 20661 32 131348860573734277855535093899071014244095536982632473106768828355903488 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20693 : Claim 20693 20724 :=
  leaf 20693 32 1766847065189804408627623286171641299892876364462876634011542605403914247 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20725 : Claim 20725 20756 :=
  leaf 20725 32 3629104059776086505851360042066284502447546857722929379052967742866905368320 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20757 : Claim 20757 20788 :=
  leaf 20757 32 62223557328801542992141491073896492081305672433215953262367935624708096 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20789 : Claim 20789 20820 :=
  leaf 20789 32 1766847699943187395286227193229963520992099030355999408849680068661411841 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20821 : Claim 20821 20852 :=
  leaf 20821 32 5448956374738147145569842309278059941859217949812451251943627614827967678726 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20853 : Claim 20853 20884 :=
  leaf 20853 32 62223557319159963670660962822305938107508327741461912249068973476349440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20885 : Claim 20885 20916 :=
  leaf 20885 32 1808258179258021533388697236988073581651219819416821789908658500621893887 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20917 : Claim 20917 20948 :=
  leaf 20917 32 3636171636755647833456381197188119825393165632995673565659752253543770621700 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20949 : Claim 20949 20980 :=
  leaf 20949 32 7115808323748757783364993425930444810286344031711690972766638494604918784 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c20981 : Claim 20981 21012 :=
  leaf 20981 32 1766847702000080646138580662345078714486469283507673959062607412440268807 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21013 : Claim 21013 21044 :=
  leaf 21013 32 4993109993785823542398541312053326981050029192307234818883728374131654133510 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21045 : Claim 21045 21076 :=
  leaf 21045 32 48473984518913187181496093780163992299628619501465357361770043747140608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21077 : Claim 21077 21108 :=
  leaf 21077 32 1794455634375103086015859789960346957055604283969026527762308599659298823 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21109 : Claim 21109 21140 :=
  leaf 21109 32 12368118173086634036374180658761262444891632978736796817996391405941295622 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21141 : Claim 21141 21172 :=
  leaf 21141 32 55483570652378433033693796613626754757348581644384111493849117674766336 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21173 : Claim 21173 21204 :=
  leaf 21173 32 1808257545738817181537511657939284895353614764272277510327193974683860999 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21205 : Claim 21205 21236 :=
  leaf 21205 32 3629104059774837902436768832392204950278902376869965842269157078715592870144 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21237 : Claim 21237 21268 :=
  leaf 21237 32 76027050019168696590337426435440448791538956699920746742447351265296384 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21269 : Claim 21269 21300 :=
  leaf 21269 32 1808258182137692171312354256114944134901093101997277671996652158613913601 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21301 : Claim 21301 21332 :=
  leaf 21301 32 3636171286275518370556792851141485381161810053277087395478601280998728533764 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21333 : Claim 21333 21364 :=
  leaf 21333 32 7129665736335673358668569087694601009691165366885504380847442190686815744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21365 : Claim 21365 21396 :=
  leaf 21365 32 12409340566282822953568024488129277365496620023308736905508789813139669001 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21397 : Claim 21397 21428 :=
  leaf 21397 32 3632637996545161634265631614303901778343637229816044677367903920998398166788 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21429 : Claim 21429 21460 :=
  leaf 21429 32 10649502453308740367372620801763280848079045431393890951069551949615529984 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21461 : Claim 21461 21492 :=
  leaf 21461 32 1766847700354620028529525249958556817051367156476623382501239382082256903 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21493 : Claim 21493 21524 :=
  leaf 21493 32 4088484296619290765651892243384270492740432261994840191194987937709128943366 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21525 : Claim 21525 21556 :=
  leaf 21525 32 34616571931997757943903132386705352017528003915835244565534957432276480 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21557 : Claim 21557 21588 :=
  leaf 21557 32 1794454896366309127452702093938453654054161523513940596903581700816175111 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21589 : Claim 21589 21620 :=
  leaf 21589 32 12368118173086646590577651443540854687015727716340199700315336940317838344 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21621 : Claim 21621 21652 :=
  leaf 21621 32 83036636152629064796581697568656077869346018049553282586470221153895936 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21653 : Claim 21653 21684 :=
  leaf 21653 32 1766847067658073798813651411603936164933028793214390128131580871186055175 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21685 : Claim 21685 21716 :=
  leaf 21685 32 4533729756942619270043807136516976231382672420181180397863149855116517182212 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21717 : Claim 21717 21748 :=
  leaf 21717 32 62115717532491214087691342939960139127920639021391211495161456836544000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21749 : Claim 21749 21780 :=
  leaf 21749 32 1808258178023930778008646398951252108579926982566136232737371378456133633 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21781 : Claim 21781 21812 :=
  leaf 21781 32 2733312436173763978139727828261854019573965822538465315182088182007473637126 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21813 : Claim 21813 21844 :=
  leaf 21813 32 48473984525340938592274054027392454515430502923780358813359052375000576 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21845 : Claim 21845 21876 :=
  leaf 21845 32 12423144060621908638847229773231996369707363971421844700666434630031704319 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21877 : Claim 21877 21908 :=
  leaf 21877 32 3632637861745428311066636860036534467042259414809323142538108366057585903366 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21909 : Claim 21909 21940 :=
  leaf 21909 32 10677163358586023047521869236083418543372093207038938966027024913083203584 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21941 : Claim 21941 21972 :=
  leaf 21941 32 1766847701177340921682199626470709876228141148785768840459328515035824135 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c21973 : Claim 21973 22004 :=
  leaf 21973 32 4088484350641616758645842223014511286346011644953415308821335943153562158852 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22005 : Claim 22005 22036 :=
  leaf 22005 32 48473984518913186798375131656692774590365732669322215513107674142148096 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22037 : Claim 22037 22068 :=
  leaf 22037 32 1766847699531823810539895484329097155447721523339662947762183932872163337 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22069 : Claim 22069 22100 :=
  leaf 22069 32 15901866222533535674935317787043116453369825297317702073597873363376934408 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22101 : Claim 22101 22132 :=
  leaf 22101 32 83036636155842057880322303299557763038165532744040577848707904379618816 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22133 : Claim 22133 22164 :=
  leaf 22133 32 1766847067658061244610183561245683152506755090539926437807654227820412935 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22165 : Claim 22165 22196 :=
  leaf 22165 32 4533729756943440358890507863477950426525384942685769386808821410013240362752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22197 : Claim 22197 22228 :=
  leaf 22197 32 62115717542132842353245284593386816818564978868490458447453348801086976 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22229 : Claim 22229 22260 :=
  leaf 22229 32 1808258179669460443736738450766709658713328572883318788670234669647200257 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22261 : Claim 22261 22292 :=
  leaf 22261 32 3636171286276341147943862640575800861363128822943423012363425592007708772614 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22293 : Claim 22293 22324 :=
  leaf 22293 32 48473984528554765832499592482065673484494464066367729631841626852755456 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22325 : Claim 22325 22356 :=
  leaf 22325 32 1808258180080773812049306104072630170257158448127409812880996138708828174 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22357 : Claim 22357 22388 :=
  leaf 22357 32 3650306332393212154362469835038455368136517959049554149016205611446336752390 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22389 : Claim 22389 22420 :=
  leaf 22389 32 10649556373198860792755254097761405450785889514871145039903775500770803712 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22421 : Claim 22421 22452 :=
  leaf 22421 32 1766847700354576088819622409708324463275772037367487482520879091040321545 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22453 : Claim 22453 22484 :=
  leaf 22453 32 3637938295101625501332608512942430724398131084894740080815852179566375208710 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22485 : Claim 22485 22516 :=
  leaf 22485 32 48473984518913187181848315764138625833554434986314974883753113096881664 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22517 : Claim 22517 22548 :=
  leaf 22517 32 1808259021756392545223607968698482592344692752439076753648551078092275719 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22549 : Claim 22549 22580 :=
  leaf 22549 32 2726245263592575097255713683926680120753577183144057070224450867389765257228 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22581 : Claim 22581 22612 :=
  leaf 22581 32 41868797595102981682449443100671331896278791734974504910589586246270976 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22613 : Claim 22613 22644 :=
  leaf 22613 32 1808257545738804627334043807581031885580604597855184671826969150184095753 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22645 : Claim 22645 22676 :=
  leaf 22645 32 3629104113695995896978878750506872604672292678427557436549926900740860938496 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22677 : Claim 22677 22708 :=
  leaf 22677 32 48312224848551861897947695994163168314977367404606178712030680723816448 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22709 : Claim 22709 22740 :=
  leaf 22709 32 1808257548207061463316975304071478796164828877522040518376010507421941761 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22741 : Claim 22741 22772 :=
  leaf 22741 32 3632637592145964840882121715667273684078062235204359325710240117322374186758 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22773 : Claim 22773 22804 :=
  leaf 22773 32 62277477222135942255661546347631920002198062637686290709197079560914432 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22805 : Claim 22805 22836 :=
  leaf 22805 32 12409340567928327510888488087452656673943386735346080657322518601878142983 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22837 : Claim 22837 22868 :=
  leaf 22837 32 115357451734168782648197334992682576579809565162008848431376841956098201487622 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22869 : Claim 22869 22900 :=
  leaf 22869 32 10663305946002321495139052256096072367408249276297827974053809234863259648 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22901 : Claim 22901 22932 :=
  leaf 22901 32 1766847701177334644579715950951109947087462926116201715601037096674459655 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22933 : Claim 22933 22964 :=
  leaf 22933 32 5897735744974679098263625031622533470951054975175395715443242957442807498500 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22965 : Claim 22965 22996 :=
  leaf 22965 32 34670491825332010470983918672115123334558059122552842596537146191971840 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c22997 : Claim 22997 23028 :=
  leaf 22997 32 1808258490258420530282494410035200513708774756850915100020703549291167753 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23029 : Claim 23029 23060 :=
  leaf 23029 32 12368118173086646590577651432167474635785879101591132136511760296875133183 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23061 : Claim 23061 23092 :=
  leaf 23061 32 69233143452619256448159431317230523077047707185868575832257675921524224 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23093 : Claim 23093 23124 :=
  leaf 23093 32 1808257545738817181538262869780872979453571854417077916922090072882806791 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23125 : Claim 23125 23156 :=
  leaf 23125 32 3632637807825536596257605000472073360859509534208903442655137301318827641088 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23157 : Claim 23157 23188 :=
  leaf 23157 32 7129611816442338763245619801631958282262867929685569337588317517919618560 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23189 : Claim 23189 23220 :=
  leaf 23189 32 1808258178023943332595936732308795723802761239730364540595138003611877377 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23221 : Claim 23221 23252 :=
  leaf 23221 32 3636171286273872891107880831512434603118101613288643369227098887224123721990 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23253 : Claim 23253 23284 :=
  leaf 23253 32 62277477222135893215804238594412737566168427053845582204472639698830848 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23285 : Claim 23285 23316 :=
  leaf 23285 32 12409340567928327510889236376290970104212874996697180186569112576070451216 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23317 : Claim 23317 23348 :=
  leaf 23317 32 3636178134101975078357999626898229397137633751212705179025090235049846507270 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23349 : Claim 23349 23380 :=
  leaf 23349 32 10663359865892447976560939168960043056521299186003573749925058189828620288 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23381 : Claim 23381 23412 :=
  leaf 23381 32 1766847699533367977184425011418841967142672740149994827360833974513106951 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23413 : Claim 23413 23444 :=
  leaf 23413 32 4989576353576982860318739475290330382395112038994209659483340002407326156550 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23445 : Claim 23445 23476 :=
  leaf 23445 32 48473984518913186798369285649620777263102356452529458624363476482588672 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23477 : Claim 23477 23508 :=
  leaf 23477 32 1766847911801911705167039787931806696199012778182507615093108012350898183 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23509 : Claim 23509 23540 :=
  leaf 23509 32 2726245263592578311131802201907409608937938316572977615391760220986898909704 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23541 : Claim 23541 23572 :=
  leaf 23541 32 1760107078532615689087791374721373668437016380256183228135547318451635712 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23573 : Claim 23573 23604 :=
  leaf 23573 32 1808257545738804627334792096419345307874725439084245712211201144816533513 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23605 : Claim 23605 23636 :=
  leaf 23605 32 3632637753906466026789189484949653773566539143957755840173497486188755552516 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23637 : Claim 23637 23668 :=
  leaf 23637 32 48420064635220317337557363932454825677459874994578224315542747249444352 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23669 : Claim 23669 23700 :=
  leaf 23669 32 1808258178023943332212812847092323562392679066510389548256276816385867777 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23701 : Claim 23701 23732 :=
  leaf 23701 32 4540796983442054386287938875915648741480271319058330522321752072766548609798 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23733 : Claim 23733 23764 :=
  leaf 23733 32 62277477212494313990110527585193528680818780786586495395574571247666688 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23765 : Claim 23765 23796 :=
  leaf 23765 32 1808258179258021533389451371833459001282988075987462272227331037188521994 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23797 : Claim 23797 23828 :=
  leaf 23797 32 2733312759693124021610018021486955433951691496469064894261754218902884124934 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23829 : Claim 23829 23860 :=
  leaf 23829 32 10649556373198860792946816040459017402317079528120147600142430775449550848 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23861 : Claim 23861 23892 :=
  leaf 23861 32 1766847701177340922064575222848868676498975593646039562655485806439759881 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23893 : Claim 23893 23924 :=
  leaf 23893 32 4993109993787465833079773251826092552886087011577763227598862704916828260102 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23925 : Claim 23925 23956 :=
  leaf 23925 32 48473984518913235646671958258189016521868386082278378383728272600006656 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23957 : Claim 23957 23988 :=
  leaf 23957 32 1808262812998892613090767151139417316430029797907691033297193193617948679 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c23989 : Claim 23989 24020 :=
  leaf 23989 32 2726245263592578311131802207753282355491770599688740841960500931271143459334 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24021 : Claim 24021 24052 :=
  leaf 24021 32 7123788467962234446016669602104390065141914696626932946105519237564007936 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24053 : Claim 24053 24084 :=
  leaf 24053 32 1808257543270560345556450883545144543832478322412737692941634794177560583 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24085 : Claim 24085 24116 :=
  leaf 24085 32 3629104113695991076164748218402560919052898056364472129455014443393428489988 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24117 : Claim 24117 24148 :=
  leaf 24117 32 48420064635220317337554441018383825230479802065564869077293201585407488 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24149 : Claim 24149 24180 :=
  leaf 24149 32 1766847699943187395286227193230485878351426594984807404898482562821455873 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24181 : Claim 24181 24212 :=
  leaf 24181 32 4540796983443272457879690661317871076417844766726375184395749755881326380806 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24213 : Claim 24213 24244 :=
  leaf 24213 32 7129665736335673260588851549274703812350338486777724224953485657387369984 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24245 : Claim 24245 24276 :=
  leaf 24245 32 1808258178435306917339260670840034751014877072753957138684841148853846025 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24277 : Claim 24277 24308 :=
  leaf 24277 32 4547864776101190695698733059763979960012688151456279005755158016380224538886 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24309 : Claim 24309 24340 :=
  leaf 24309 32 10649556373198860743619615818838045549336042765683899377744315750929203200 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24341 : Claim 24341 24372 :=
  leaf 24341 32 1766847703647129370486694750970703489332174561862231664775874357116993545 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24373 : Claim 24373 24404 :=
  leaf 24373 32 5897735690953175857547761717474272263311202427156570075755219426750289151750 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24405 : Claim 24405 24436 :=
  leaf 24405 32 48473984518938295588430333084236342301627333147459877799716869283841536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24437 : Claim 24437 24468 :=
  leaf 24437 32 1808258599684473592143444502179138813899692846661886678678931283743539209 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24469 : Claim 24469 24500 :=
  leaf 24469 32 12368118173086646590577651432122790116470519958888836326048128237102828552 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24501 : Claim 24501 24532 :=
  leaf 24501 32 69233143462260881265601329025681250702513799580600514296294319088272896 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24533 : Claim 24533 24564 :=
  leaf 24533 32 1808257545738817181538262869780872980725684584760537982284256671181570055 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24565 : Claim 24565 24596 :=
  leaf 24565 32 3632637807826368990164528912568289157637024629418983809077214845619373738244 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24597 : Claim 24597 24628 :=
  leaf 24597 32 76027050022382572678858329989799715346791531153975400577984518105923584 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24629 : Claim 24629 24660 :=
  leaf 24629 32 1808258181314939892667474069651865445047891751759113107556395670615818241 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24661 : Claim 24661 24692 :=
  leaf 24661 32 3636171448035198398569038560690298958622751828653895127463326341631714790150 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24693 : Claim 24693 24724 :=
  leaf 24693 32 7115862243642092182245401287866669403494881687343474285662488392695351296 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24725 : Claim 24725 24756 :=
  leaf 24725 32 12409340566282822953568024488129451598054236112228604527614152119513972991 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24757 : Claim 24757 24788 :=
  leaf 24757 32 3632637807825538190641445788677636296524525352030976407531842019597505398534 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24789 : Claim 24789 24820 :=
  leaf 24789 32 10663359865895655845266936955271229481810832807786396559201558681079578624 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24821 : Claim 24821 24852 :=
  leaf 24821 32 1766847701178872534504885687738772386563668126474016733538774890542989319 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24853 : Claim 24853 24884 :=
  leaf 24853 32 4088484296620116731806642112674648171697395617683517470899398079722788226822 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24885 : Claim 24885 24916 :=
  leaf 24885 32 48473984518913186989929766756219553654977531161485390293687357579265536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24917 : Claim 24917 24948 :=
  leaf 24917 32 1808258389882667642095867385305135720868086308203134471847320035319152649 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24949 : Claim 24949 24980 :=
  leaf 24949 32 12368172092979980891857240777570945016814853004586249539380684566351317000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c24981 : Claim 24981 25012 :=
  leaf 24981 32 1760214918319283286042552320801675012544769239535669373077594219269391872 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25013 : Claim 25013 25044 :=
  leaf 25013 32 1808257545738804627334792096419345310533181113743845252600687552478445577 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25045 : Claim 25045 25076 :=
  leaf 25045 32 3629104059776089719727450804913350526638624326225030077656943073327380171012 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25077 : Claim 25077 25108 :=
  leaf 25077 32 62223557319159963766444857129088186994363565627981019871154506047751680 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25109 : Claim 25109 25140 :=
  leaf 25109 32 1808258599273110006440866886988339722891377739738603584702814243468804097 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25141 : Claim 25141 25172 :=
  leaf 25141 32 2733312436174589944294479194129997528356311541134521104759994726064788474118 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25173 : Claim 25173 25204 :=
  leaf 25173 32 62277477222135942255664469306653540554578494431835280821603189890549760 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25205 : Claim 25205 25236 :=
  leaf 25205 32 12423144059799156360185878463316198356134568273839801002414905673807495184 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25237 : Claim 25237 25268 :=
  leaf 25237 32 3636171690674718415479002428367698958834023380553364056638285698012125989126 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25269 : Claim 25269 25300 :=
  leaf 25269 32 10663359865892441919946999724403465982864252235377669629461998786670821380 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25301 : Claim 25301 25332 :=
  leaf 25301 32 1766847702000068091935861100825139129666035553751126410736603088930144265 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25333 : Claim 25333 25364 :=
  leaf 25333 32 5901269439002629174384295671512919026425625829530495931211081535657162573574 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25365 : Claim 25365 25396 :=
  leaf 25365 32 48473984518913334301070940046058699700008190558055676477848432196781568 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25397 : Claim 25397 25428 :=
  leaf 25397 32 1808258389059902809231793590866297682561658973435660975232329257943760903 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25429 : Claim 25429 25460 :=
  leaf 25429 32 2729778957722135079790968796908761641158119693142121939897309075479640604424 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25461 : Claim 25461 25492 :=
  leaf 25461 32 69233143462261862445868450960459482721776948096699461489604518574360064 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25493 : Claim 25493 25524 :=
  leaf 25493 32 1766847067658073798812906045768897401801865258360767294284853704267399175 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25525 : Claim 25525 25556 :=
  leaf 25525 32 4533729810862514154789215366378014436232000106815177160888227149721287002372 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25557 : Claim 25557 25588 :=
  leaf 25557 32 48312224848551714778375772868832765913662760924149685337693449330165248 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25589 : Claim 25589 25620 :=
  leaf 25589 32 1808258178023943332595188443469959633296885220116949078689176418737782785 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25621 : Claim 25621 25652 :=
  leaf 25621 32 4069048817147048522567859046272620926970554830990430491702887890256344123142 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25653 : Claim 25653 25684 :=
  leaf 25653 32 48473984528554815063918842798222574530923844869180291291281611312007168 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25685 : Claim 25685 25716 :=
  leaf 25685 32 12423144062267413195784563641332179907405639458273157296066423530854088715 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25717 : Claim 25717 25748 :=
  leaf 25717 32 3643238944134924583198885766037112263269236236734538959387969779921989274886 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25749 : Claim 25749 25780 :=
  leaf 25749 32 10663359865892441920521685552183398589779707603775417297163548246686105600 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25781 : Claim 25781 25812 :=
  leaf 25781 32 1766847701177378584294108524231919738211376801166454756217130424981979147 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25813 : Claim 25813 25844 :=
  leaf 25813 32 4546097740318427931996478573472208943911412763693150365413989310070209644294 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25845 : Claim 25845 25876 :=
  leaf 25845 32 48473984518913187373056575020742145019203767639888781617763276883559936 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25877 : Claim 25877 25908 :=
  leaf 25877 32 1808258600507225871186423119634608287939390643555328937781125258987110409 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25909 : Claim 25909 25940 :=
  leaf 25909 32 12368118173086646590577651432078271654970987421590849952907607806897949704 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25941 : Claim 25941 25972 :=
  leaf 25941 32 62088757595465961528449704505313260267492663111316165841478048515424256 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c25973 : Claim 25973 26004 :=
  leaf 25973 32 1808257545738804627334792096419345307895513562051653228274202984774762503 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26005 : Claim 26005 26036 :=
  leaf 26005 32 4537263504992892137837115149791834296671765924353767783258957773017354340608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26037 : Claim 26037 26068 :=
  leaf 26037 32 10663305945999107569723345745848087161808107300893029985150634233237145088 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26069 : Claim 26069 26100 :=
  leaf 26069 32 1808258279633849746798779604835022717570428323093176882978485209135775745 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26101 : Claim 26101 26132 :=
  leaf 26101 32 3636171286276341147943862640575800862043693556785299939290464163164483487494 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26133 : Claim 26133 26164 :=
  leaf 26133 32 48473984528554814680792034623077188532562002816418590849659366600148480 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26165 : Claim 26165 26196 :=
  leaf 26165 32 12409340567928327510888488087452656673943386735346080657322518601878142985 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26197 : Claim 26197 26228 :=
  leaf 26197 32 4547864641301460573821622604398037627297092592971966170717152338898737170182 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26229 : Claim 26229 26260 :=
  leaf 26229 32 10663359865895655796227079647562786014343727938976502683401906762614374400 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26261 : Claim 26261 26292 :=
  leaf 26261 32 1766847701177347199167058898367423255550016543328434516706687153626218503 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26293 : Claim 26293 26324 :=
  leaf 26293 32 4088484350641616758646417657131129706599793125169136136454481173844550747910 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26325 : Claim 26325 26356 :=
  leaf 26325 32 48473984518913138045857814901407622941085208886055423864564524083381760 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26357 : Claim 26357 26388 :=
  leaf 26357 32 1808258390705407366552999633021266865316316759045147587122256382372806665 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26389 : Claim 26389 26420 :=
  leaf 26389 32 15901812302643415250318932261433334789476287827095722225458566301097396479 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26421 : Claim 26421 26452 :=
  leaf 26421 32 69287063345959537525346301042455214833852860584316825482497661543187968 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26453 : Claim 26453 26484 :=
  leaf 26453 32 1808257545738804627334792096419345310522815772470276008310634127360000009 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26485 : Claim 26485 26516 :=
  leaf 26485 32 2728012056739933237488337695188911713191740571283477875504544226444289902854 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26517 : Claim 26517 26548 :=
  leaf 26517 32 7129611816442338910365191724757288684664182853030319002811061396037502464 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26549 : Claim 26549 26580 :=
  leaf 26549 32 1808258181314952447429907836223695537106413745611986475706872766979309569 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26581 : Claim 26581 26612 :=
  leaf 26581 32 3636171286275518395665202037554589572981223697793959357047877500949089356038 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26613 : Claim 26613 26644 :=
  leaf 26613 32 7157272721722835515738593495727609249681569890896980890601014176275039744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26645 : Claim 26645 26676 :=
  leaf 26645 32 1822061671951602660964320883558013052177505700221986944998282868025917456 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26677 : Claim 26677 26708 :=
  leaf 26677 32 3643238917174155163769583123482549352201260973262686601958670528425205827846 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26709 : Claim 26709 26740 :=
  leaf 26709 32 10663359865895655894689918148196668518147848836740674401052125422420033536 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26741 : Claim 26741 26772 :=
  leaf 26741 32 1766847700354588643021596605393225290266377720977720518156648302122827785 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26773 : Claim 26773 26804 :=
  leaf 26773 32 5894201996824445055042769557646590286473116052211616786244035238919472678662 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26805 : Claim 26805 26836 :=
  leaf 26805 32 48473984518913187564972201025212330820324132218398828444174620377024000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26837 : Claim 26837 26868 :=
  leaf 26837 32 1766848543675661716510159975439972798211222097836000918397748806267895815 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26869 : Claim 26869 26900 :=
  leaf 26869 32 2729778957722135079790968796914203023667125899030533610416783387777097402888 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26901 : Claim 26901 26932 :=
  leaf 26901 32 7136621402575799180395931640159501115202204774018746018958395554071119360 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26933 : Claim 26933 26964 :=
  leaf 26933 32 1808257545738817181538262869780875021147772983907055570581012435063341065 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26965 : Claim 26965 26996 :=
  leaf 26965 32 3632637807826365776288442639694119828654553078316620707050701657651752077572 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c26997 : Claim 26997 27028 :=
  leaf 26997 32 48420064635220317337554440929180844436357309501839755393334545269982720 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27029 : Claim 27029 27060 :=
  leaf 27029 32 1808258178846683057053066057021477984355209819547809462110518261349810177 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27061 : Claim 27061 27092 :=
  leaf 27061 32 3639704980405901130479117753557837782999533206904256221612694941161329395974 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27093 : Claim 27093 27124 :=
  leaf 27093 32 7129665736326031681363157838333518618212959827085961068390653660189754880 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27125 : Claim 27125 27156 :=
  leaf 27125 32 12423144271246491975963102669747953235477322208857976825977042756403134513 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27157 : Claim 27157 27188 :=
  leaf 27157 32 3641472258829826201773141236538504467681004291158763282260789024133950998790 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27189 : Claim 27189 27220 :=
  leaf 27189 32 10663359865892441920138570436021526075576433141422832628196427281612210176 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27221 : Claim 27221 27252 :=
  leaf 27221 32 1766847701177353476268794285048709765065414747736727117281767880293416969 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27253 : Claim 27253 27284 :=
  leaf 27253 32 115421051596355557014058486782860290794974128127799814105729629886585988187910 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27285 : Claim 27285 27316 :=
  leaf 27285 32 48473984518913186606805881539921563637254295486171435617676265078718464 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27317 : Claim 27317 27348 :=
  leaf 27317 32 1808258389882642533688925838716059073452671549445838309346315428224761865 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27349 : Claim 27349 27380 :=
  leaf 27349 32 15901812302643415249744255202618452834954791014622180553378095601499376648 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27381 : Claim 27381 27412 :=
  leaf 27381 32 10670315532132566882231721380036927489904029470995015692994450506578462208 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27413 : Claim 27413 27444 :=
  leaf 27413 32 1808257543270560345556453806548419205617545700802161547150032310173827079 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27445 : Claim 27445 27476 :=
  leaf 27445 32 4533729810863338583054039317637414483831177999745124632514829215361797588740 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27477 : Claim 27477 27508 :=
  leaf 27477 32 7129611816442338763245616878628683620457031522937291813198818246249219584 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27509 : Claim 27509 27540 :=
  leaf 27509 32 1766847700765952228149178554412028001121627695478994895660275485115088897 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27541 : Claim 27541 27572 :=
  leaf 27541 32 4547864371701171150036564054672533026458780049544493947838188863126124235014 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27573 : Claim 27573 27604 :=
  leaf 27573 32 62277477222135942255661546347631920002197987435246755762137587741952000 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27605 : Claim 27605 27636 :=
  leaf 27605 32 1822061671128850382686844670699752671564415777283618363546092599136289023 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27637 : Claim 27637 27668 :=
  leaf 27637 32 3636171555876633798159213179066636055338852553164436333328634584033044858630 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27669 : Claim 27669 27700 :=
  leaf 27669 32 10663359865895655796514422561475138814156450322813331764938502473531850752 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27701 : Claim 27701 27732 :=
  leaf 27701 32 1766847915915717037991388946314479596167925587895674135077273890003288071 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27733 : Claim 27733 27764 :=
  leaf 27733 32 5904803079212292608742183425457795021298686660475560526338436356139881858822 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27765 : Claim 27765 27796 :=
  leaf 27765 32 48473984518938295205321062884137436741222613208209707832866409141044736 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27797 : Claim 27797 27828 :=
  leaf 27797 32 1808262602374321830179864528664889620657626981733272226385764359697006605 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27829 : Claim 27829 27860 :=
  leaf 27829 32 12368172092979980891857240766152963475187902578734893791102112754179639310 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27861 : Claim 27861 27892 :=
  leaf 27861 32 110643621543004263990206941285271722436660320380279259565696714014787072 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27893 : Claim 27893 27924 :=
  leaf 27893 32 1808257545738804627334792096419345313191637422226345944931590122865426441 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27925 : Claim 27925 27956 :=
  leaf 27925 32 3632637753905656130014882953845027032410778216105930029388339514231459416324 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27957 : Claim 27957 27988 :=
  leaf 27957 32 62277477222135893503150075420750106104551193925743558159324442993426432 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c27989 : Claim 27989 28020 :=
  leaf 27989 32 1808258180492187614374272099176447169571016316394136602985103594479091713 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28021 : Claim 28021 28052 :=
  leaf 28021 32 4540797145202557154024639472845663335594030521689118205491852613031058344198 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28053 : Claim 28053 28084 :=
  leaf 28053 32 10663359865892441968795306781516699850398122119469851927000231178796075008 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28085 : Claim 28085 28116 :=
  leaf 28085 32 1822061671128850382303717862480528468874198422432860694688336372812153087 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28117 : Claim 28117 28148 :=
  leaf 28117 32 3636171690675544381633751549369216024304079547638300946014268997880110384902 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28149 : Claim 28149 28180 :=
  leaf 28149 32 10663359868367126508297406691346323712364436021655650887839842143307890688 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28181 : Claim 28181 28212 :=
  leaf 28181 32 1767009460857343825520967628561231996701792744373325906007080752542056455 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28213 : Claim 28213 28244 :=
  leaf 28213 32 5000177382045763045871622874769200413932501059183238920604073990877920364294 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28245 : Claim 28245 28276 :=
  leaf 28245 32 48473984518913239286340098849452560102494599442151002520956434919785984 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28277 : Claim 28277 28308 :=
  leaf 28277 32 1808259443005584327667734364485412557562024903437009377348405846480060423 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28309 : Claim 28309 28340 :=
  leaf 28309 32 2729778957724603336626950605983412077834732946919910953274263104286762600460 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28341 : Claim 28341 28372 :=
  leaf 28341 32 1760160998425949083225804410363533294216034185562408490438566253957285376 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28373 : Claim 28373 28404 :=
  leaf 28373 32 1808257545738817181538262869780872979474340804169156981015387678171463689 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28405 : Claim 28405 28436 :=
  leaf 28405 32 3629104059777306159272751389755693699016700971308431058361683462078203300614 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28437 : Claim 28437 28468 :=
  leaf 28437 32 7129665736326031583570783213735897735054603398443420795458371300322510336 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28469 : Claim 28469 28500 :=
  leaf 28469 32 1808258391116770951487919128698749072834237145667139031836731354091552775 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28501 : Claim 28501 28532 :=
  leaf 28501 32 2740379824433703506721219325679692257762779169552689245001902928747571841286 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28533 : Claim 28533 28564 :=
  leaf 28533 32 10663359865892441968986871647128371913340550735555381963710048749442107392 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28565 : Claim 28565 28596 :=
  leaf 28565 32 15970641893496841762894629624886678926913276593018472494327597972602093579 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28597 : Claim 28597 28628 :=
  leaf 28597 32 3643245522361911367954995664794301780123141786828561397414671677898207725830 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28629 : Claim 28629 28660 :=
  leaf 28629 32 10718627756563314611445823938002886580856833507748330483738372790475096068 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28661 : Claim 28661 28692 :=
  leaf 28661 32 1766847700354588643021596605393225287618306323124967872339060913561337865 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28693 : Claim 28693 28724 :=
  leaf 28693 32 23092691433216202035531059943064128377924657814514547276088387550537599420166 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28725 : Claim 28725 28756 :=
  leaf 28725 32 48473984518913235838225131901376853368077309463800755181254964974519808 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28757 : Claim 28757 28788 :=
  leaf 28757 32 1808258389059890255028322817504770013641268549675087849594737595494367241 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28789 : Claim 28789 28820 :=
  leaf 28789 32 15901812302643415249744246445026608349521953661319079166085543009039289608 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28821 : Claim 28821 28852 :=
  leaf 28821 32 7136675322469132500878377743871683009043318279351029558834315035955758592 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28853 : Claim 28853 28884 :=
  leaf 28853 32 1766847067658073798813654334607210824096005035123087095485006411320524807 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28885 : Claim 28885 28916 :=
  leaf 28885 32 115350377713763602058532295215990547987399522954624664774776615053167673346310 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28917 : Claim 28917 28948 :=
  leaf 28917 32 7129611816442338910556747821358975468378456880923335602113128446715561472 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28949 : Claim 28949 28980 :=
  leaf 28949 32 1808258178023943332216177223860936584659497363941789726920010660091330561 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c28981 : Claim 28981 29012 :=
  leaf 28981 32 3636171286276344374374154629329713472958892392407236421306281237042122066182 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29013 : Claim 29013 29044 :=
  leaf 29013 32 48473984528554766215620554739342042949837269190308473652773539450783744 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29045 : Claim 29045 29076 :=
  leaf 29045 32 12423144061444660917699397659920991730097053603393736369258667282256298239 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29077 : Claim 29077 29108 :=
  leaf 29077 32 3650306278474144786215939366717471744834942807401841207914953893636156558086 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29109 : Claim 29109 29140 :=
  leaf 29109 32 10663359865892441969178418974719972013619020803957732277246515109982961664 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29141 : Claim 29141 29172 :=
  leaf 29141 32 1766847911801930536282180583042314718900592029234126188478856925151035401 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29173 : Claim 29173 29204 :=
  leaf 29173 32 115398082584514263983928653036352306024274210446687526171521130276840938931974 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29205 : Claim 29205 29236 :=
  leaf 29205 32 48473984518913186798366362691121830426069021697793626184587843586819584 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29237 : Claim 29237 29268 :=
  leaf 29237 32 1808258600507238428454884974728087575166704853811823206609889713380065289 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29269 : Claim 29269 29300 :=
  leaf 29269 32 15901866222536749551023835767594199697010542968079987197405691050576972296 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29301 : Claim 29301 29332 :=
  leaf 29301 32 56508048635365828130808017042867512013451335343423543139364456189984768 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29333 : Claim 29333 29364 :=
  leaf 29333 32 1808257545738804627334792096419345309146857104958546686750052600150491145 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29365 : Claim 29365 29396 :=
  leaf 29365 32 3629104113696805793753185281628581717330692756882857346044664263821230475524 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29397 : Claim 29397 29428 :=
  leaf 29397 32 10663359865892441871002935079878261201069454575186710806466417204668728832 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29429 : Claim 29429 29460 :=
  leaf 29429 32 1808258279633849747371223489148065484909717033004516381181379713753219073 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29461 : Claim 29461 29492 :=
  leaf 29461 32 4540796983442877151120802949710087754423693574568031649459961183881239332614 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29493 : Claim 29493 29524 :=
  leaf 29493 32 10663359865892441919947011416417002233211458196057971063357375215384463360 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29525 : Claim 29525 29556 :=
  leaf 29525 32 12409340567928327510889239299294244758043343270893771798265946564150886409 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29557 : Claim 29557 29588 :=
  leaf 29557 32 4544331028051740592738286875417045966719580229922566229089890915257682495750 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29589 : Claim 29589 29620 :=
  leaf 29589 32 10663359865895655796610203532779258909529202318792215871826989384672018432 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29621 : Claim 29621 29652 :=
  leaf 29621 32 1766847701178872534888757861793035355048696591556866604890108138162290697 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29653 : Claim 29653 29684 :=
  leaf 29653 32 115368046130593928484036469777579607163363372843852107469304095531145946466054 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29685 : Claim 29685 29716 :=
  leaf 29685 32 48473984518913187085718045613299976785890005604847161173493018903250432 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29717 : Claim 29717 29748 :=
  leaf 29717 32 1808258600507238425006770007779837641181199339088622127999043807492898823 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29749 : Claim 29749 29780 :=
  leaf 29749 32 2729778903802241745489689207574776071671827903748532782026536483109724358911 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29781 : Claim 29781 29812 :=
  leaf 29781 32 10670369452016259580819276110565109193495316766422959739117297172750599680 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29813 : Claim 29813 29844 :=
  leaf 29813 32 1808257545738817181538262869780874340572654548315486284946931576541282315 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29845 : Claim 29845 29876 :=
  leaf 29845 32 2735079498918946536860127509099730971832488214407032576480294267827861719302 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29877 : Claim 29877 29908 :=
  leaf 29877 32 62277477222135746192016209687183596408443685097476351726263413439006208 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29909 : Claim 29909 29940 :=
  leaf 29909 32 1808258178846695611448101695994516422376230029368042420431497598779457537 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29941 : Claim 29941 29972 :=
  leaf 29941 32 3643238674535457911692487819332685147702767021113340291733503801378231159046 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c29973 : Claim 29973 30004 :=
  leaf 29973 32 10677163358586023145410033600949857982047315889126857515374975024621487616 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30005 : Claim 30005 30036 :=
  leaf 30005 32 12423144271246491975961606092071326390889081635596528907082602856527364107 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30037 : Claim 30037 30068 :=
  leaf 30037 32 4540797226082397155476558856881787668850211375378376665561353798519825631494 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30069 : Claim 30069 30100 :=
  leaf 30069 32 17730748125009193163600126958243078450257365757659092529342715259101708288 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30101 : Claim 30101 30132 :=
  leaf 30101 32 1766847700354620028913397424013516681144624524527546543139141985426407433 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30133 : Claim 30133 30164 :=
  leaf 30133 32 5894202050744338389344623832819907751866306520074292681490139506862901430022 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30165 : Claim 30165 30196 :=
  leaf 30165 32 48473984518913186798364901189484499523272512839305231801704750447134208 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30197 : Claim 30197 30228 :=
  leaf 30197 32 1766848333051065825193064095080703184244087322919587765461486620077654023 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30229 : Claim 30229 30260 :=
  leaf 30229 32 2729778903804710002325671016638053207242689199500050264962538327361502710792 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30261 : Claim 30261 30292 :=
  leaf 30261 32 7136621402575798249021766678960323162885723790192286507374766585563645440 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30293 : Claim 30293 30324 :=
  leaf 30293 32 1808257545738829735741733643142402692726619478470458696462502475737464839 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30325 : Claim 30325 30356 :=
  leaf 30325 32 4537263504992895351713205914037647661205070793510373941008065731907916531974 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30357 : Claim 30357 30388 :=
  leaf 30357 32 62277477222135746192016209687183596408443209104691005321175164407318016 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30389 : Claim 30389 30420 :=
  leaf 30389 32 1808258178023943332215054790603989441300555244752129922027523572792754177 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30421 : Claim 30421 30452 :=
  leaf 30421 32 3639704980405901143033895910159024018312431699612893492852166627079016025864 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30453 : Claim 30453 30484 :=
  leaf 30453 32 62277477212494314181669547302790479314807909466837542625615803125401600 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30485 : Claim 30485 30516 :=
  leaf 30485 32 12423144271246491976153916323517875928453363275326909974446163670896148490 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30517 : Claim 30517 30548 :=
  leaf 30517 32 3645005791199702967528469063549317764817118764390242592586951561387721754886 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30549 : Claim 30549 30580 :=
  leaf 30549 32 14197053995452424504433540725766891179447921971065935789869560190698848262 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30581 : Claim 30581 30612 :=
  leaf 30581 32 12367930300472261622379720787992803847351157909769657197612439024277520391 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30613 : Claim 30613 30644 :=
  leaf 30613 32 5000177435965653166296814694411406313743889575896966463080031270504880932614 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30645 : Claim 30645 30676 :=
  leaf 30645 32 62277477212494317821358148872112467151964763315928764964266749129195520 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30677 : Claim 30677 30708 :=
  leaf 30677 32 1808258600507225870803299234552114440793536187236029147338026084265820169 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30709 : Claim 30709 30740 :=
  leaf 30709 32 2729779011642028414092248395011801639523080916559458273073726223230639147528 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30741 : Claim 30741 30772 :=
  leaf 30741 32 10697976437413063415194711768004149764504715117510891085281577523600229888 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30773 : Claim 30773 30804 :=
  leaf 30773 32 1808257543270547791352983033186891536717924464475727695133074485588656137 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30805 : Claim 30805 30836 :=
  leaf 30805 32 3629104059776912459451907937183902447322184247000998115822845996188569962246 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30837 : Claim 30837 30868 :=
  leaf 30837 32 10677163358586022998577804591736619723165540532594404669690055780521281024 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30869 : Claim 30869 30900 :=
  leaf 30869 32 1766847911390535565264674383505553504572513506961520380071714791887667201 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30901 : Claim 30901 30932 :=
  leaf 30901 32 4549631218766775500520896473174904514170635624860942906135649890124704385286 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30933 : Claim 30933 30964 :=
  leaf 30933 32 10663359865892441919947008493416863613730318937483270869308585542873581568 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30965 : Claim 30965 30996 :=
  leaf 30965 32 1822061671951640323574736126645348062990043360529580586062189347383869695 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c30997 : Claim 30997 31028 :=
  leaf 30997 32 3636171690675544381633751549380678606655569939160259451354701335752581187846 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31029 : Claim 31029 31060 :=
  leaf 31029 32 10649556373202074668939553049750761029517613150993065019874827081017786374 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31061 : Claim 31061 31092 :=
  leaf 31061 32 1766847702000093200917488475372902794718493271771542039961660106054762505 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31093 : Claim 31093 31124 :=
  leaf 31093 32 23092691325376415366928693822927815475830094047993532644206207445494585624326 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31125 : Claim 31125 31156 :=
  leaf 31125 32 48473984518950898640208163603845736245055635151423724966376560364946944 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31157 : Claim 31157 31188 :=
  leaf 31157 32 1808258916444113430679829602213822198576188207326230495181464600362549257 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31189 : Claim 31189 31220 :=
  leaf 31189 32 12368172094625485449178446808352534828717432765594697675143712950022704136 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31221 : Claim 31221 31252 :=
  leaf 31221 32 10670369452025902092185388399234865971821558746733000682587135560701249024 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31253 : Claim 31253 31284 :=
  leaf 31253 32 1808257545738817181538262869780872982112027449849686126828485303538810889 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31285 : Claim 31285 31316 :=
  leaf 31285 32 4537263504993289051534049365244945517862847118804686740794164898529441876230 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31317 : Claim 31317 31348 :=
  leaf 31317 32 62277477222135893694709095025711551593508164949866773547316371261554688 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31349 : Claim 31349 31380 :=
  leaf 31349 32 1808258193656224073135482379024436734666157743079989874931436510270783489 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31381 : Claim 31381 31412 :=
  leaf 31381 32 3636171286276344374374152384463198533372574724665934763690155351369050360070 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31413 : Claim 31413 31444 :=
  leaf 31413 32 10663359865892442018026726031833379425160020366631222083959201605248681984 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31445 : Claim 31445 31476 :=
  leaf 31445 32 12423144059799156360378191617766022539564334965245180237675258719998115853 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem c31477 : Claim 31477 31504 :=
  leaf 31477 28 2482756941088578168137530078385847138047853960102304725644740870 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem covered : Claim 4501 31504 := (glue (glue (glue (glue (glue (glue (glue (glue (glue c4501 (glue c4533 c4565)) (glue c4597 (glue c4629 c4661))) (glue (glue c4693 (glue c4725 c4757)) (glue (glue c4789 c4821) (glue c4853 c4885)))) (glue (glue (glue c4917 (glue c4949 c4981)) (glue c5013 (glue c5045 c5077))) (glue (glue c5109 (glue c5141 c5173)) (glue (glue c5205 c5237) (glue c5269 c5301))))) (glue (glue (glue (glue c5333 (glue c5365 c5397)) (glue c5429 (glue c5461 c5493))) (glue (glue c5525 (glue c5557 c5589)) (glue (glue c5621 c5653) (glue c5685 c5717)))) (glue (glue (glue c5749 (glue c5781 c5813)) (glue c5845 (glue c5877 c5909))) (glue (glue c5941 (glue c5973 c6005)) (glue (glue c6037 c6069) (glue c6101 c6133)))))) (glue (glue (glue (glue (glue c6165 (glue c6197 c6229)) (glue c6261 (glue c6293 c6325))) (glue (glue c6357 (glue c6389 c6421)) (glue (glue c6453 c6485) (glue c6517 c6549)))) (glue (glue (glue c6581 (glue c6613 c6645)) (glue c6677 (glue c6709 c6741))) (glue (glue c6773 (glue c6805 c6837)) (glue (glue c6869 c6901) (glue c6933 c6965))))) (glue (glue (glue (glue c6997 (glue c7029 c7061)) (glue c7093 (glue c7125 c7157))) (glue (glue c7189 (glue c7221 c7253)) (glue (glue c7285 c7317) (glue c7349 c7381)))) (glue (glue (glue c7413 (glue c7445 c7477)) (glue (glue c7509 c7541) (glue c7573 c7605))) (glue (glue c7637 (glue c7669 c7701)) (glue (glue c7733 c7765) (glue c7797 c7829))))))) (glue (glue (glue (glue (glue (glue c7861 (glue c7893 c7925)) (glue c7957 (glue c7989 c8021))) (glue (glue c8053 (glue c8085 c8117)) (glue (glue c8149 c8181) (glue c8213 c8245)))) (glue (glue (glue c8277 (glue c8309 c8341)) (glue c8373 (glue c8405 c8437))) (glue (glue c8469 (glue c8501 c8533)) (glue (glue c8565 c8597) (glue c8629 c8661))))) (glue (glue (glue (glue c8693 (glue c8725 c8757)) (glue c8789 (glue c8821 c8853))) (glue (glue c8885 (glue c8917 c8949)) (glue (glue c8981 c9013) (glue c9045 c9077)))) (glue (glue (glue c9109 (glue c9141 c9173)) (glue (glue c9205 c9237) (glue c9269 c9301))) (glue (glue c9333 (glue c9365 c9397)) (glue (glue c9429 c9461) (glue c9493 c9525)))))) (glue (glue (glue (glue (glue c9557 (glue c9589 c9621)) (glue c9653 (glue c9685 c9717))) (glue (glue c9749 (glue c9781 c9813)) (glue (glue c9845 c9877) (glue c9909 c9941)))) (glue (glue (glue c9973 (glue c10005 c10037)) (glue c10069 (glue c10101 c10133))) (glue (glue c10165 (glue c10197 c10229)) (glue (glue c10261 c10293) (glue c10325 c10357))))) (glue (glue (glue (glue c10389 (glue c10421 c10453)) (glue c10485 (glue c10517 c10549))) (glue (glue c10581 (glue c10613 c10645)) (glue (glue c10677 c10709) (glue c10741 c10773)))) (glue (glue (glue c10805 (glue c10837 c10869)) (glue (glue c10901 c10933) (glue c10965 c10997))) (glue (glue c11029 (glue c11061 c11093)) (glue (glue c11125 c11157) (glue c11189 c11221)))))))) (glue (glue (glue (glue (glue (glue (glue c11253 (glue c11285 c11317)) (glue c11349 (glue c11381 c11413))) (glue (glue c11445 (glue c11477 c11509)) (glue (glue c11541 c11573) (glue c11605 c11637)))) (glue (glue (glue c11669 (glue c11701 c11733)) (glue c11765 (glue c11797 c11829))) (glue (glue c11861 (glue c11893 c11925)) (glue (glue c11957 c11989) (glue c12021 c12053))))) (glue (glue (glue (glue c12085 (glue c12117 c12149)) (glue c12181 (glue c12213 c12245))) (glue (glue c12277 (glue c12309 c12341)) (glue (glue c12373 c12405) (glue c12437 c12469)))) (glue (glue (glue c12501 (glue c12533 c12565)) (glue c12597 (glue c12629 c12661))) (glue (glue c12693 (glue c12725 c12757)) (glue (glue c12789 c12821) (glue c12853 c12885)))))) (glue (glue (glue (glue (glue c12917 (glue c12949 c12981)) (glue c13013 (glue c13045 c13077))) (glue (glue c13109 (glue c13141 c13173)) (glue (glue c13205 c13237) (glue c13269 c13301)))) (glue (glue (glue c13333 (glue c13365 c13397)) (glue c13429 (glue c13461 c13493))) (glue (glue c13525 (glue c13557 c13589)) (glue (glue c13621 c13653) (glue c13685 c13717))))) (glue (glue (glue (glue c13749 (glue c13781 c13813)) (glue c13845 (glue c13877 c13909))) (glue (glue c13941 (glue c13973 c14005)) (glue (glue c14037 c14069) (glue c14101 c14133)))) (glue (glue (glue c14165 (glue c14197 c14229)) (glue (glue c14261 c14293) (glue c14325 c14357))) (glue (glue c14389 (glue c14421 c14453)) (glue (glue c14485 c14517) (glue c14549 c14581))))))) (glue (glue (glue (glue (glue (glue c14613 (glue c14645 c14677)) (glue c14709 (glue c14741 c14773))) (glue (glue c14805 (glue c14837 c14869)) (glue (glue c14901 c14933) (glue c14965 c14997)))) (glue (glue (glue c15029 (glue c15061 c15093)) (glue c15125 (glue c15157 c15189))) (glue (glue c15221 (glue c15253 c15285)) (glue (glue c15317 c15349) (glue c15381 c15413))))) (glue (glue (glue (glue c15445 (glue c15477 c15509)) (glue c15541 (glue c15573 c15605))) (glue (glue c15637 (glue c15669 c15701)) (glue (glue c15733 c15765) (glue c15797 c15829)))) (glue (glue (glue c15861 (glue c15893 c15925)) (glue (glue c15957 c15989) (glue c16021 c16053))) (glue (glue c16085 (glue c16117 c16149)) (glue (glue c16181 c16213) (glue c16245 c16277)))))) (glue (glue (glue (glue (glue c16309 (glue c16341 c16373)) (glue c16405 (glue c16437 c16469))) (glue (glue c16501 (glue c16533 c16565)) (glue (glue c16597 c16629) (glue c16661 c16693)))) (glue (glue (glue c16725 (glue c16757 c16789)) (glue c16821 (glue c16853 c16885))) (glue (glue c16917 (glue c16949 c16981)) (glue (glue c17013 c17045) (glue c17077 c17109))))) (glue (glue (glue (glue c17141 (glue c17173 c17205)) (glue c17237 (glue c17269 c17301))) (glue (glue c17333 (glue c17365 c17397)) (glue (glue c17429 c17461) (glue c17493 c17525)))) (glue (glue (glue c17557 (glue c17589 c17621)) (glue (glue c17653 c17685) (glue c17717 c17749))) (glue (glue c17781 (glue c17813 c17845)) (glue (glue c17877 c17909) (glue c17941 c17973))))))))) (glue (glue (glue (glue (glue (glue (glue (glue c18005 (glue c18037 c18069)) (glue c18101 (glue c18133 c18165))) (glue (glue c18197 (glue c18229 c18261)) (glue (glue c18293 c18325) (glue c18357 c18389)))) (glue (glue (glue c18421 (glue c18453 c18485)) (glue c18517 (glue c18549 c18581))) (glue (glue c18613 (glue c18645 c18677)) (glue (glue c18709 c18741) (glue c18773 c18805))))) (glue (glue (glue (glue c18837 (glue c18869 c18901)) (glue c18933 (glue c18965 c18997))) (glue (glue c19029 (glue c19061 c19093)) (glue (glue c19125 c19157) (glue c19189 c19221)))) (glue (glue (glue c19253 (glue c19285 c19317)) (glue c19349 (glue c19381 c19413))) (glue (glue c19445 (glue c19477 c19509)) (glue (glue c19541 c19573) (glue c19605 c19637)))))) (glue (glue (glue (glue (glue c19669 (glue c19701 c19733)) (glue c19765 (glue c19797 c19829))) (glue (glue c19861 (glue c19893 c19925)) (glue (glue c19957 c19989) (glue c20021 c20053)))) (glue (glue (glue c20085 (glue c20117 c20149)) (glue c20181 (glue c20213 c20245))) (glue (glue c20277 (glue c20309 c20341)) (glue (glue c20373 c20405) (glue c20437 c20469))))) (glue (glue (glue (glue c20501 (glue c20533 c20565)) (glue c20597 (glue c20629 c20661))) (glue (glue c20693 (glue c20725 c20757)) (glue (glue c20789 c20821) (glue c20853 c20885)))) (glue (glue (glue c20917 (glue c20949 c20981)) (glue (glue c21013 c21045) (glue c21077 c21109))) (glue (glue c21141 (glue c21173 c21205)) (glue (glue c21237 c21269) (glue c21301 c21333))))))) (glue (glue (glue (glue (glue (glue c21365 (glue c21397 c21429)) (glue c21461 (glue c21493 c21525))) (glue (glue c21557 (glue c21589 c21621)) (glue (glue c21653 c21685) (glue c21717 c21749)))) (glue (glue (glue c21781 (glue c21813 c21845)) (glue c21877 (glue c21909 c21941))) (glue (glue c21973 (glue c22005 c22037)) (glue (glue c22069 c22101) (glue c22133 c22165))))) (glue (glue (glue (glue c22197 (glue c22229 c22261)) (glue c22293 (glue c22325 c22357))) (glue (glue c22389 (glue c22421 c22453)) (glue (glue c22485 c22517) (glue c22549 c22581)))) (glue (glue (glue c22613 (glue c22645 c22677)) (glue (glue c22709 c22741) (glue c22773 c22805))) (glue (glue c22837 (glue c22869 c22901)) (glue (glue c22933 c22965) (glue c22997 c23029)))))) (glue (glue (glue (glue (glue c23061 (glue c23093 c23125)) (glue c23157 (glue c23189 c23221))) (glue (glue c23253 (glue c23285 c23317)) (glue (glue c23349 c23381) (glue c23413 c23445)))) (glue (glue (glue c23477 (glue c23509 c23541)) (glue c23573 (glue c23605 c23637))) (glue (glue c23669 (glue c23701 c23733)) (glue (glue c23765 c23797) (glue c23829 c23861))))) (glue (glue (glue (glue c23893 (glue c23925 c23957)) (glue c23989 (glue c24021 c24053))) (glue (glue c24085 (glue c24117 c24149)) (glue (glue c24181 c24213) (glue c24245 c24277)))) (glue (glue (glue c24309 (glue c24341 c24373)) (glue (glue c24405 c24437) (glue c24469 c24501))) (glue (glue c24533 (glue c24565 c24597)) (glue (glue c24629 c24661) (glue c24693 c24725)))))))) (glue (glue (glue (glue (glue (glue (glue c24757 (glue c24789 c24821)) (glue c24853 (glue c24885 c24917))) (glue (glue c24949 (glue c24981 c25013)) (glue (glue c25045 c25077) (glue c25109 c25141)))) (glue (glue (glue c25173 (glue c25205 c25237)) (glue c25269 (glue c25301 c25333))) (glue (glue c25365 (glue c25397 c25429)) (glue (glue c25461 c25493) (glue c25525 c25557))))) (glue (glue (glue (glue c25589 (glue c25621 c25653)) (glue c25685 (glue c25717 c25749))) (glue (glue c25781 (glue c25813 c25845)) (glue (glue c25877 c25909) (glue c25941 c25973)))) (glue (glue (glue c26005 (glue c26037 c26069)) (glue c26101 (glue c26133 c26165))) (glue (glue c26197 (glue c26229 c26261)) (glue (glue c26293 c26325) (glue c26357 c26389)))))) (glue (glue (glue (glue (glue c26421 (glue c26453 c26485)) (glue c26517 (glue c26549 c26581))) (glue (glue c26613 (glue c26645 c26677)) (glue (glue c26709 c26741) (glue c26773 c26805)))) (glue (glue (glue c26837 (glue c26869 c26901)) (glue c26933 (glue c26965 c26997))) (glue (glue c27029 (glue c27061 c27093)) (glue (glue c27125 c27157) (glue c27189 c27221))))) (glue (glue (glue (glue c27253 (glue c27285 c27317)) (glue c27349 (glue c27381 c27413))) (glue (glue c27445 (glue c27477 c27509)) (glue (glue c27541 c27573) (glue c27605 c27637)))) (glue (glue (glue c27669 (glue c27701 c27733)) (glue (glue c27765 c27797) (glue c27829 c27861))) (glue (glue c27893 (glue c27925 c27957)) (glue (glue c27989 c28021) (glue c28053 c28085))))))) (glue (glue (glue (glue (glue (glue c28117 (glue c28149 c28181)) (glue c28213 (glue c28245 c28277))) (glue (glue c28309 (glue c28341 c28373)) (glue (glue c28405 c28437) (glue c28469 c28501)))) (glue (glue (glue c28533 (glue c28565 c28597)) (glue c28629 (glue c28661 c28693))) (glue (glue c28725 (glue c28757 c28789)) (glue (glue c28821 c28853) (glue c28885 c28917))))) (glue (glue (glue (glue c28949 (glue c28981 c29013)) (glue c29045 (glue c29077 c29109))) (glue (glue c29141 (glue c29173 c29205)) (glue (glue c29237 c29269) (glue c29301 c29333)))) (glue (glue (glue c29365 (glue c29397 c29429)) (glue (glue c29461 c29493) (glue c29525 c29557))) (glue (glue c29589 (glue c29621 c29653)) (glue (glue c29685 c29717) (glue c29749 c29781)))))) (glue (glue (glue (glue (glue c29813 (glue c29845 c29877)) (glue c29909 (glue c29941 c29973))) (glue (glue c30005 (glue c30037 c30069)) (glue (glue c30101 c30133) (glue c30165 c30197)))) (glue (glue (glue c30229 (glue c30261 c30293)) (glue c30325 (glue c30357 c30389))) (glue (glue c30421 (glue c30453 c30485)) (glue (glue c30517 c30549) (glue c30581 c30613))))) (glue (glue (glue (glue c30645 (glue c30677 c30709)) (glue c30741 (glue c30773 c30805))) (glue (glue c30837 (glue c30869 c30901)) (glue (glue c30933 c30965) (glue c30997 c31029)))) (glue (glue (glue c31061 (glue c31093 c31125)) (glue (glue c31157 c31189) (glue c31221 c31253))) (glue (glue c31285 (glue c31317 c31349)) (glue (glue c31381 c31413) (glue c31445 c31477))))))))))
end WiderCompactRouteV89

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn hh _ _ _ _
  exact WiderCompactRouteV89.covered n (by omega) hh
