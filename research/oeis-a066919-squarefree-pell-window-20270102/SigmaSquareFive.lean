import OMAReductions.R_oeis_a066919_R1_H1_R1
import SigmaSquarePell

namespace SigmaSquareFive

open OMA.S_oeis_a066919 (sigma)
open scoped BigOperators

private def phi (p : ℕ) : ℕ := p^2+p+1
private def support (r : ℕ) := ∀ p ∈ r.primeFactors, p=3 ∨ p%3=1
private def nonThree (r : ℕ) := r.primeFactors.filter (· ≠ 3)

private theorem phi_mod9 {p : ℕ} (hp : p%3=1) : phi p %9=3 := by
  have e : p ≡ p%9 [MOD 9] := (Nat.mod_modEq p 9).symm
  have h := ((e.pow 2).add e).add_right 1
  have c : p%9=1 ∨ p%9=4 ∨ p%9=7 := by omega
  unfold phi
  have h₂ : (p%9)^2+(p%9)+1 ≡ 3 [MOD 9] := by
    rcases c with c|c|c <;> rw [c] <;> decide
  exact h.trans h₂

private theorem phi_three_dvd {p : ℕ} (hp : p%3=1) : 3 ∣ phi p := by
  have h := phi_mod9 hp
  omega

private theorem valuation_phi {p : ℕ} (hp : p%3=1) : (phi p).factorization 3=1 := by
  have hf : phi p ≠ 0 := by unfold phi; omega
  have h₁ : 1 ≤ (phi p).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) hf).mp (by simpa using phi_three_dvd hp)
  have h₂ : ¬ 2 ≤ (phi p).factorization 3 := by
    intro hh
    have hd := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hf).mpr hh
    have hz := Nat.mod_eq_zero_of_dvd (show 9 ∣ phi p by simpa using hd)
    have hm := phi_mod9 hp
    omega
  omega

private theorem val_sigma {r : ℕ} (hr : Squarefree r) (hs : support r) :
    (sigma (r^2)).factorization 3 = (nonThree r).card := by
  rw [OmaSigmaSquarefree.sigma_sq_eq_prod hr]
  change (∏ p ∈ r.primeFactors, phi p).factorization 3 = (nonThree r).card
  rw [Nat.factorization_prod_apply (fun p hp => by unfold phi; omega)]
  have term (p) (hp : p ∈ r.primeFactors) :
      (phi p).factorization 3 = if p ≠ 3 then 1 else 0 := by
    rcases hs p hp with rfl | mod
    · rw [if_neg (by decide : ¬ (3:ℕ) ≠ 3)]
      apply Nat.factorization_eq_zero_of_not_dvd
      change ¬ 3 ∣ 13
      decide
    · have hne : p ≠ 3 := by omega
      rw [if_pos hne]
      exact valuation_phi mod
  calc
    _ = (∑ p ∈ r.primeFactors, if p ≠ 3 then (1 : ℕ) else 0) := Finset.sum_congr rfl term
    _ = ∑ _p ∈ nonThree r, (1 : ℕ) := by unfold nonThree; rw [Finset.sum_filter]
    _ = _ := (Finset.card_eq_sum_ones _).symm

private theorem support_transfer {r s : ℕ} (hr : Squarefree r)
    (h : sigma (r^2)=s^2) : support s := by
  intro p hp
  apply OmaSigmaSquarefree.sigma_sq_prime_support hr (Nat.prime_of_mem_primeFactors hp)
  rw [h]
  exact dvd_pow (Nat.dvd_of_mem_primeFactors hp) (by decide)

private theorem sigma_grows_root {r s : ℕ} (hr : 1<r) (h : sigma (r^2)=s^2) : r<s := by
  have r2 : 1<r^2 := lt_of_lt_of_le (by decide : 1<2^2)
      (pow_le_pow_left' (by omega : 2≤r) 2)
  have hp := OMA.R_oeis_a066919_R1.succ_le_sigma r2
  rw [h] at hp
  exact lt_of_not_ge fun hb => by
    have := pow_le_pow_left' hb 2
    omega

private theorem enters_three {r s : ℕ} (hr : Squarefree r) (hR : 3<r)
    (hSupp : support r) (h : sigma (r^2)=s^2) : 3 ∣ s := by
  have hex : ∃ p ∈ r.primeFactors, p≠3 := by
    by_contra! habs
    have hsub : r.primeFactors ⊆ ({3} : Finset ℕ) := by
      intro p hp
      exact Finset.mem_singleton.mpr (habs p hp)
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hr, Finset.prod_singleton] at hd
    exact (not_le_of_gt hR) (Nat.le_of_dvd (by decide) hd)
  obtain ⟨p,hp,hp3⟩ := hex
  have dv : 3 ∣ sigma (r^2) :=
    (phi_three_dvd ((hSupp p hp).resolve_left hp3)).trans (OmaSigmaSquarefree.sigma_component_dvd hr hp)
  rw [h] at dv
  exact Nat.prime_three.dvd_of_dvd_pow dv

private theorem nonThree_eq_two {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s)
    (hp : support r) (h3 : 3 ∣ s) (h : sigma (r^2)=s^2) : (nonThree r).card=2 := by
  have e := val_sigma hr hp
  have one := Nat.factorization_eq_one_of_squarefree hs Nat.prime_three h3
  rw [h, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, one, mul_one] at e
  exact e.symm

private theorem factors_three_two (r m : ℕ) (hm : m.Prime)
    (hr : Squarefree r) (hmem : m ∣ r) (hcard : (r.primeFactors.erase m).card=2) :
    ∃ p q : ℕ, p≠q ∧ p≠m ∧ q≠m ∧ p ∈ r.primeFactors ∧ q ∈ r.primeFactors ∧
      r.primeFactors={m,p,q} := by
  obtain ⟨p,q,hpq,e⟩ := Finset.card_eq_two.mp hcard
  have hmp : m ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hm,hmem,hr.ne_zero⟩
  have a : p ∈ r.primeFactors.erase m := by rw [e]; simp
  have b : q ∈ r.primeFactors.erase m := by rw [e]; simp
  obtain ⟨pm,pr⟩ := Finset.mem_erase.mp a
  obtain ⟨qm,qr⟩ := Finset.mem_erase.mp b
  have hset := Finset.insert_erase hmp
  rw [e] at hset
  exact ⟨p,q,hpq,pm,qm,pr,qr,hset.symm⟩

private theorem factor_split {u v t : ℕ} (ht : Nat.Prime t) (hu : 13<u) (hv : 13<v)
    (h : u*v=13*t^2) : u=13*v ∨ v=13*u := by
  have dv1 : u ∣ 13*t^2 := ⟨v,h.symm⟩
  have dv2 : v ∣ 13*t^2 := ⟨u,by rw [mul_comm v u,h]⟩
  have tU : t∣u := by
    by_contra hN
    have hc := ((ht.coprime_iff_not_dvd.mpr hN).pow_left 2).symm
    have q := hc.dvd_of_dvd_mul_right dv1
    exact (not_le_of_gt hu) (Nat.le_of_dvd (by decide) q)
  have tV : t∣v := by
    by_contra hN
    have hc := ((ht.coprime_iff_not_dvd.mpr hN).pow_left 2).symm
    have q := hc.dvd_of_dvd_mul_right dv2
    exact (not_le_of_gt hv) (Nat.le_of_dvd (by decide) q)
  obtain ⟨a,ha⟩ := tU
  obtain ⟨b,hb⟩ := tV
  have ht2 : 0<t^2 := pow_pos ht.pos _
  have hab : a*b=13 := by
    apply Nat.eq_of_mul_eq_mul_left ht2
    calc
      t^2*(a*b)=(t*a)*(t*b) := by ring
      _=13*t^2 := by rw [← ha,← hb,h]
      _=t^2*13 := by ring
  have d : a ∣ 13 := ⟨b,hab.symm⟩
  have h13 : Nat.Prime 13 := by decide
  rcases (Nat.dvd_prime h13).mp d with a1|a13
  · have b13 : b=13 := by rw [a1,one_mul] at hab; exact hab
    right
    rw [ha,hb,a1,b13]
    ring
  · have b1 : b=1 := by rw [a13] at hab; omega
    left
    rw [ha,hb,a13,b1]
    ring

private theorem two_nonThree_cannot_stay_two {r s : ℕ}
    (hr : Squarefree r) (hs : Squarefree s) (hRs : support r)
    (hSr : 3 ∣ r) (hSs : 3 ∣ s)
    (countR : (nonThree r).card=2) (countS : (nonThree s).card=2)
    (h : sigma (r^2)=s^2) : False := by
  have countR' : (r.primeFactors.erase 3).card=2 := by simpa [nonThree,Finset.filter_ne'] using countR
  obtain ⟨p,q,hpq,hp3,hq3,hpr,hqr,hset⟩ :=
    factors_three_two r 3 Nat.prime_three hr hSr countR'
  have h13d : 13 ∣ s := by
    have D : 13 ∣ sigma (r^2) :=
      (show 13 ∣ 3^2+3+1 by decide).trans (OmaSigmaSquarefree.sigma_component_dvd hr
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hSr,hr.ne_zero⟩))
    rw [h] at D
    exact (show Nat.Prime 13 by decide).dvd_of_dvd_pow D
  have countS' : (s.primeFactors.erase 3).card=2 := by simpa [nonThree,Finset.filter_ne'] using countS
  obtain ⟨m,t,hmt,hm3,ht3,hms,hts,hsset⟩ :=
    factors_three_two s 3 Nat.prime_three hs hSs countS'
  have h13m : 13=m ∨ 13=t := by
    have aa : 13 ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h13d,hs.ne_zero⟩
    rw [hsset] at aa
    simpa using aa
  obtain ⟨t,ht3,ht13,ht,hsset⟩ : ∃ t : ℕ, t≠3 ∧ t≠13 ∧ Nat.Prime t ∧
      s.primeFactors={3,13,t} := by
    rcases h13m with rfl|rfl
    · exact ⟨t,ht3,hmt.symm,Nat.prime_of_mem_primeFactors hts,hsset⟩
    · refine ⟨m,hm3,hmt,Nat.prime_of_mem_primeFactors hms,?_⟩
      rwa [show ({3,m,13} : Finset ℕ) = {3,13,m} by ext z; simp [or_comm,or_left_comm]] at hsset
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpr
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqr
  have hpmod := (hRs p hpr).resolve_left hp3
  have hqmod := (hRs q hqr).resolve_left hq3
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  let u := phi p/3
  let v := phi q/3
  have hu : 3*u=phi p := by simpa [u,mul_comm] using Nat.div_mul_cancel (phi_three_dvd hpmod)
  have hv : 3*v=phi q := by simpa [v,mul_comm] using Nat.div_mul_cancel (phi_three_dvd hqmod)
  have hu₁ : 13<u := by
    have a := hp.two_le
    have p7 : 7≤p := by omega
    have b := pow_le_pow_left' p7 2
    unfold phi at hu
    norm_num at b
    omega
  have hv₁ : 13<v := by
    have a := hq.two_le
    have q7 : 7≤q := by omega
    have b := pow_le_pow_left' q7 2
    unfold phi at hv
    norm_num at b
    omega
  have hrval : sigma (r^2) = 13*phi p*phi q := by
    rw [OmaSigmaSquarefree.sigma_sq_eq_prod hr,hset]
    change (∏ k ∈ ({3,p,q} : Finset ℕ), phi k) = _
    have e₁ : (3:ℕ) ∉ ({p,q} : Finset ℕ) := by simp [hp3.symm,hq3.symm]
    norm_num [Finset.prod_insert e₁, Finset.prod_pair hpq, phi, mul_assoc]
  have hsval : s=3*13*t := by
    have hs₁ := Nat.prod_primeFactors_of_squarefree hs
    rw [hsset] at hs₁
    have e₁ : (3:ℕ) ∉ ({13,t} : Finset ℕ) := by simp [ht3.symm]
    norm_num [Finset.prod_insert e₁, Finset.prod_pair ht13.symm] at hs₁ ⊢
    omega
  have huv : u*v=13*t^2 := by
    have e : 117*(u*v) = 117*(13*t^2) := by
      calc
        117*(u*v) = 13*(3*u)*(3*v) := by ring
        _ = sigma (r^2) := by rw [hu,hv,hrval]
        _ = (3*13*t)^2 := by rw [h,hsval]
        _ = 117*(13*t^2) := by ring
    omega
  have hpZ : (p:ℤ)%3=1 := by omega
  have hqZ : (q:ℤ)%3=1 := by omega
  have hpoZ : (p:ℤ)%2=1 := by omega
  have hqoZ : (q:ℤ)%2=1 := by omega
  rcases factor_split ht hu₁ hv₁ huv with eq | eq
  · apply SigmaSquarePell.cyclo3_ratio_thirteen_impossible (p:=(q:ℤ)) (q:=(p:ℤ))
      (by omega) (by omega) hqZ hpZ hpoZ
    unfold SigmaSquarePell.cyclo3
    have H : phi p=13*phi q := by rw [← hu,← hv,eq]; ring
    unfold phi at H
    exact_mod_cast H
  · apply SigmaSquarePell.cyclo3_ratio_thirteen_impossible (p:=(p:ℤ)) (q:=(q:ℤ))
      (by omega) (by omega) hpZ hqZ hqoZ
    unfold SigmaSquarePell.cyclo3
    have H : phi q=13*phi p := by rw [← hu,← hv,eq]; ring
    unfold phi at H
    exact_mod_cast H

theorem nine_dvd_after_four_squarefree_roots {r0 r1 r2 r3 r4 : ℕ}
    (h0 : 3≤r0) (s0 : Squarefree r0) (s1 : Squarefree r1) (s2 : Squarefree r2)
    (s3 : Squarefree r3)
    (h01 : sigma (r0^2)=r1^2) (h12 : sigma (r1^2)=r2^2)
    (h23 : sigma (r2^2)=r3^2) (h34 : sigma (r3^2)=r4^2) : 9 ∣ r4 := by
  have g1 := sigma_grows_root (by omega) h01
  have g2 := sigma_grows_root (by omega) h12
  have g3 := sigma_grows_root (by omega) h23
  have g4 := sigma_grows_root (by omega) h34
  have H3r2 := enters_three s1 (by omega) (support_transfer s0 h01) h12
  have H3r3 := enters_three s2 (by omega) (support_transfer s1 h12) h23
  have H3r4 := enters_three s3 (by omega) (support_transfer s2 h23) h34
  have f0 : r4 ≠ 0 := by omega
  change 3^2 ∣ r4
  apply (Nat.prime_three.pow_dvd_iff_le_factorization f0).mpr
  by_contra! hlt
  have hge := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) f0).mp
    (by simpa using H3r4)
  have one : r4.factorization 3 = 1 := by omega
  have e := val_sigma s3 (support_transfer s2 h23)
  rw [h34, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, one, mul_one] at e
  exact two_nonThree_cannot_stay_two s2 s3 (support_transfer s1 h12) H3r2 H3r3
    (nonThree_eq_two s2 s3 (support_transfer s1 h12) H3r3 h23) e.symm h23

theorem no_five_squarefree_roots {r0 r1 r2 r3 r4 : ℕ}
    (h0 : 3≤r0) (s0 : Squarefree r0) (s1 : Squarefree r1) (s2 : Squarefree r2)
    (s3 : Squarefree r3) (s4 : Squarefree r4)
    (h01 : sigma (r0^2)=r1^2) (h12 : sigma (r1^2)=r2^2)
    (h23 : sigma (r2^2)=r3^2) (h34 : sigma (r3^2)=r4^2) : False := by
  have h9 := nine_dvd_after_four_squarefree_roots h0 s0 s1 s2 s3 h01 h12 h23 h34
  exact Nat.squarefree_iff_prime_squarefree.mp s4 3 Nat.prime_three (by simpa [pow_two] using h9)

#print axioms nine_dvd_after_four_squarefree_roots
#print axioms no_five_squarefree_roots

end SigmaSquareFive
