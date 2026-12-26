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
