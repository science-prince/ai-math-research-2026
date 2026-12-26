import WiderGlobalUnsignedRankGateV1
import WiderFibNeighborByEulerV4Draft
import WiderFibEvenRankCongruenceV2Draft
import WiderFibFiveCyclotomicV3Draft

/-! Glue the separately checked sign classifier and neighboring Fibonacci scalar
lemmas to the refined signed progressions. No finite rows asserted. -/
namespace WiderFibMod3RefinedShapeV2
open WiderGlobalUnsignedRankGateV1 WiderRankPositiveAP

private theorem not_both {r p : ℕ} (hr : 2<r) (hp : 1<p)
    (hM : r∣p-1) (hP : r∣p+1) : False := by
  have hEq : (p+1)-(p-1)=2 := by omega
  have h : r∣2 := by simpa only [hEq] using Nat.dvd_sub hP hM
  have := Nat.le_of_dvd (by decide : 0<2) h
  omega

private theorem div_from_odd_plus {r p : ℕ} (h : ∃ j : ℕ, p=1+(4*r)*j) : r∣p-1 := by
  obtain ⟨j,hj⟩ := h
  have hval : p-1=(4*r)*j := by omega
  rw [hval]
  exact (Nat.dvd_mul_left r 4).trans (Nat.dvd_mul_right (4*r) j)

private theorem div_from_odd_minus {r p : ℕ} (hr : 0<r)
    (h : ∃ j : ℕ, p=2*r-1+(4*r)*j) : r∣p+1 := by
  obtain ⟨j,hj⟩ := h
  have hval : p+1=2*r+(4*r)*j := by omega
  rw [hval]
  exact Nat.dvd_add (Nat.dvd_mul_left r 2) ((Nat.dvd_mul_left r 4).trans (Nat.dvd_mul_right (4*r) j))

private theorem odd_candidates {p m : ℕ} (hp : p.Prime) (hbig : 5<p) (hm : Hit p m)
    (ho : rank p % 2=1) (hN : rank p∣p-1 ∨ rank p∣p+1) :
    (∃ j : ℕ, p=1+(4*rank p)*j) ∨ (∃ j : ℕ, p=2*rank p-1+(4*rank p)*j) := by
  have hr := hitRank hm
  have h2 : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h4 : rank p%2=1 → p%4=1 :=
    WiderFibNeighborByEulerV4Draft.large_prime_fib_mod4 (rank p) p hp hr.2 hbig
  simpa only [step,minusAnchor,if_pos ho] using
    (in_two_APs (m:=rank p) hr.1 (dvd_refl _) (by omega) h2 h4 hN)

/-- Certified split sign, then the split progressions of the exact finite paper route. -/
theorem refined_split {p m : ℕ} (hp : p.Prime) (hbig : 5<p) (hm : Hit p m)
    (hr3 : 2<rank p) (hc : (5:ZMod p)^(p/2)=1) :
    let r := rank p
    (r%2=1 ∧ ∃ j : ℕ,p=1+(4*r)*j) ∨
      (r%4=2 ∧ ∃ j : ℕ,p=1+r*j) ∨
      (r%4=0 ∧ ∃ j : ℕ,p=1+(2*r)*j) := by
  let r := rank p
  change (r%2=1 ∧ ∃ j : ℕ,p=1+(4*r)*j) ∨
    (r%4=2 ∧ ∃ j : ℕ,p=1+r*j) ∨ (r%4=0 ∧ ∃ j : ℕ,p=1+(2*r)*j)
  change 2<r at hr3
  have hr : Hit p r := hitRank hm
  have hd := (WiderFibNeighborByEulerV4Draft.neighborDataEuler p hp hbig).1 hc
  have hpM : r∣p-1 := rankDivides hm ⟨by omega,hd.1⟩
  by_cases ho : r%2=1
  · rcases odd_candidates hp hbig hm ho (Or.inl hpM) with ht | hf
    · exact Or.inl ⟨ho,ht⟩
    · exact False.elim (not_both hr3 hp.one_lt hpM (div_from_odd_minus hr.1 hf))
  · let k := r/2
    have hrEq : r=2*k := by dsimp only [k]; omega
    have hkp : 0<k := by omega
    have hkl : k<rank p := by change k<r; omega
    have hw : p∣Nat.fib (2*k) := hrEq ▸ hr.2
    have hh := rankNoSmaller hm hkp hkl
    have hv : 2*k∣p-1 := hrEq ▸ hpM
    have hs := WiderFibEvenRankCongruenceV2Draft.splitShape hp hbig hw hh hv hd.2
    by_cases hk : k%2=1
    · have h4 : r%4=2 := by omega
      exact Or.inr (Or.inl ⟨h4,by simpa only [←hrEq] using hs.1 hk⟩)
    · have ke : k%2=0 := by omega
      have h4 : r%4=0 := by omega
      have hrr : 4*k=2*r := by omega
      exact Or.inr (Or.inr ⟨h4,by simpa only [hrr] using hs.2 ke⟩)

/-- Certified nonsplit sign, then the nonsplit progressions of the finite paper route. -/
theorem refined_nonsplit {p m : ℕ} (hp : p.Prime) (hbig : 5<p) (hm : Hit p m)
    (hr3 : 2<rank p) (hc : (5:ZMod p)^(p/2)= -1) :
    let r := rank p
    (r%2=1 ∧ ∃ j : ℕ,p=2*r-1+(4*r)*j) ∨
    (r%4=0 ∧ ∃ j : ℕ,p=r-1+(2*r)*j) := by
  let r := rank p
  change (r%2=1 ∧ ∃ j : ℕ,p=2*r-1+(4*r)*j) ∨
    (r%4=0 ∧ ∃ j : ℕ,p=r-1+(2*r)*j)
  change 2<r at hr3
  have hr : Hit p r := hitRank hm
  have hd := (WiderFibNeighborByEulerV4Draft.neighborDataEuler p hp hbig).2 hc
  have hpP : r∣p+1 := rankDivides hm ⟨by omega,hd.1⟩
  by_cases ho : r%2=1
  · rcases odd_candidates hp hbig hm ho (Or.inr hpP) with ht | hf
    · exact False.elim (not_both hr3 hp.one_lt (div_from_odd_plus ht) hpP)
    · exact Or.inl ⟨ho,hf⟩
  · let k := r/2
    have hrEq : r=2*k := by dsimp only [k]; omega
    have hkp : 0<k := by omega
    have hkl : k<rank p := by change k<r; omega
    have hw : p∣Nat.fib (2*k) := hrEq ▸ hr.2
    have hh := rankNoSmaller hm hkp hkl
    have hv : 2*k∣p+1 := hrEq ▸ hpP
    obtain ⟨hk,hs⟩ := WiderFibEvenRankCongruenceV2Draft.nonsplitShape hp hbig hkp hw hh hv hd.2
    have h4 : r%4=0 := by omega
    have hrr : 4*k=2*r := by omega
    exact Or.inr ⟨h4,by simpa only [←hrEq,hrr] using hs⟩

/-- Complete signed finite-progression shape at ranks above two. -/
theorem refined_from_prime_residue {p m : ℕ} (hp : p.Prime) (hbig : 5<p)
    (hm : Hit p m) (hr3 : 2<rank p) :
    let r := rank p
    let plus := WiderFibFiveCyclotomicV3Draft.positive p
    (plus ∧ ((r%2=1 ∧ ∃ j : ℕ,p=1+(4*r)*j) ∨
      (r%4=2 ∧ ∃ j : ℕ,p=1+r*j) ∨ (r%4=0 ∧ ∃ j : ℕ,p=1+(2*r)*j))) ∨
    (¬plus ∧ ((r%2=1 ∧ ∃ j : ℕ,p=2*r-1+(4*r)*j) ∨
      (r%4=0 ∧ ∃ j : ℕ,p=r-1+(2*r)*j))) := by
  have hc := WiderFibFiveCyclotomicV3Draft.eulerFiveWithoutReciprocity hp hbig
  by_cases ht : WiderFibFiveCyclotomicV3Draft.positive p
  · rw [if_pos ht] at hc
    exact Or.inl ⟨ht,refined_split hp hbig hm hr3 hc⟩
  · rw [if_neg ht] at hc
    exact Or.inr ⟨ht,refined_nonsplit hp hbig hm hr3 hc⟩

#print axioms refined_split
#print axioms refined_nonsplit
#print axioms refined_from_prime_residue
end WiderFibMod3RefinedShapeV2
