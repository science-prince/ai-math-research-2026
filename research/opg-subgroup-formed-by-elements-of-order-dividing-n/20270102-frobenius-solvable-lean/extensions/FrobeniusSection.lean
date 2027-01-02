import FrobeniusElementary

namespace FrobeniusSection
open FrobeniusElementary

private theorem gcd_pos_and_quotient_dvd {n a b : ℕ} (hn : 0<n) (h : n ∣ a*b) :
    0 < n.gcd a ∧ n / n.gcd a ∣ b := by
  let d := n.gcd a
  have hd : 0<d := Nat.gcd_pos_of_pos_left a hn
  have hn' : d * (n/d)=n := by simpa [mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left n a)
  have ha' : d * (a/d)=a := by simpa [mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right n a)
  have e : d * (n/d).gcd (a/d) = d*1 := by
    rw [← Nat.gcd_mul_left, hn', ha', mul_one]
  have cop : Nat.Coprime (n/d) (a/d) := Nat.eq_of_mul_eq_mul_left hd e
  have hdvd : d*(n/d) ∣ d*((a/d)*b) := by
    rw [hn', ← mul_assoc, ha']
    exact h
  exact ⟨hd, cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd hdvd)⟩

private theorem quotient_preimage_card {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (S : Set (G ⧸ A)) :
    ((QuotientGroup.mk' A) ⁻¹' S).ncard = Nat.card A * S.ncard := by
  change Nat.card (QuotientGroup.mk ⁻¹' S : Set G) = Nat.card A * Nat.card S
  rw [Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet A S), Nat.card_prod]

private theorem card_comap_quotient {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (H : Subgroup (G ⧸ A)) :
    Nat.card (H.comap (QuotientGroup.mk' A)) = Nat.card A * Nat.card H :=
  quotient_preimage_card A (H : Set (G ⧸ A))

private theorem lifts_coprime_root {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {n : ℕ}
    (hc : Nat.Coprime (Nat.card A) n) (b : roots (G ⧸ A) n) :
    ∃ g : G, g ^ n=1 ∧ (QuotientGroup.mk' A) g = b := by
  let f := QuotientGroup.mk' A
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective A (b : G ⧸ A)
  have hgm : g^n ∈ A := (QuotientGroup.eq_one_iff _).mp
    (show f (g^n)=1 by rw [map_pow,hg]; exact b.2)
  have hpow : (g^n)^(Nat.card A) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (A.orderOf_dvd_natCard hgm)
  have hb : orderOf (b : G ⧸ A) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr b.2
  have hc' : Nat.Coprime (Nat.card A) (orderOf (b : G ⧸ A)) := hc.coprime_dvd_right hb
  obtain ⟨j,hj⟩ := exists_pow_eq_self_of_coprime hc'
  refine ⟨(g^(Nat.card A))^j, ?_, ?_⟩
  · rw [pow_right_comm _ j n, pow_right_comm g (Nat.card A) n, hpow,one_pow]
  · rw [map_pow, map_pow, hg]
    exact hj


/-- No solvability assumption is needed when the normal section order is coprime to n. -/
theorem of_coprime_normal {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {n : ℕ}
    (cop : Nat.Coprime (Nat.card A) n)
    (low : Lower (G ⧸ A)) (quo : Equality (G ⧸ A))
    (hn : 0 < n) (hd : n ∣ Nat.card G) (hr : (roots G n).ncard = n) :
    ∃ H : Subgroup G, Nat.card H = n := by
  have hcard : Nat.card G = Nat.card A * Nat.card (G ⧸ A) := by
    rw [mul_comm, ← A.card_eq_card_quotient_mul_card_subgroup]
  rw [hcard] at hd
  have ha₀ : 0 < Nat.card A := Nat.card_pos
  have hroot := hr
  have hqdiv : n ∣ Nat.card (G ⧸ A) := cop.symm.dvd_of_dvd_mul_left hd
  let f : roots G n → roots (G ⧸ A) n := fun g =>
    ⟨(QuotientGroup.mk' A) g, by
        change ((QuotientGroup.mk' A) (g:G))^n=1
        have hg : (g:G)^n=1 := g.2
        rw [← map_pow,hg,map_one]⟩
  have fs : Function.Surjective f := by
    intro q
    obtain ⟨g,hg,hq⟩ := lifts_coprime_root A cop q
    exact ⟨⟨g,hg⟩,Subtype.ext hq⟩
  have hi : (roots (G ⧸ A) n).ncard ≤ (roots G n).ncard :=
    Nat.card_le_card_of_surjective f fs
  obtain ⟨H,hH⟩ := quo n hn hqdiv (le_antisymm (by omega) (low n hn hqdiv))
  let B := H.comap (QuotientGroup.mk' A)
  have hAB : A≤B := by
    intro x hx
    change (QuotientGroup.mk' A) x ∈ H
    have h1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [show (QuotientGroup.mk' A) x = 1 from h1]
    exact H.one_mem
  let A' := A.subgroupOf B
  have hN : A'.Normal := inferInstance
  letI : A'.Normal := hN
  have hsame : Nat.card A' = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv
  have hB : Nat.card B = Nat.card A * n := by
    change Nat.card (H.comap (QuotientGroup.mk' A)) = _
    rw [card_comap_quotient,hH]
  have indexA' : A'.index = n := by
    apply Nat.eq_of_mul_eq_mul_left ha₀
    rw [← hsame,A'.card_mul_index,hB,hsame]
  obtain ⟨K,hK⟩ := Subgroup.exists_right_complement'_of_coprime (N:=A')
    (by simpa only [hsame,indexA'] using cop)
  exact ⟨K.map B.subtype,(B.card_subtype K).trans (hK.symm.index_eq_card.symm.trans indexA')⟩

/-- At equality, an arbitrary normal subgroup consisting of n-roots has order
    dividing n, and can be removed provided the quotient obeys equality. -/
theorem of_normal_in_roots {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {n : ℕ}
    (hexp : ∀ a : A, a^n=1)
    (low : Lower (G ⧸ A)) (quo : Equality (G ⧸ A))
    (hn : 0 < n) (hd : n ∣ Nat.card G) (hr : (roots G n).ncard = n) :
    Nat.card A ∣ n ∧ ∃ H : Subgroup G, Nat.card H = n := by
  have hcard : Nat.card G = Nat.card A * Nat.card (G ⧸ A) := by
    rw [mul_comm, ← A.card_eq_card_quotient_mul_card_subgroup]
  rw [hcard] at hd
  let d := n.gcd (Nat.card A)
  let m := n/d
  have da : d ∣ Nat.card A := Nat.gcd_dvd_right n _
  have dn : d ∣ n := Nat.gcd_dvd_left n _
  have muldm : d*m=n := by simpa [m,mul_comm] using Nat.div_mul_cancel dn
  obtain ⟨dpos,mdvd⟩ := gcd_pos_and_quotient_dvd hn hd
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at muldm
    omega
  have droot (a : A) : a^d=1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (hexp a)) (orderOf_dvd_natCard a))
  have incl : (QuotientGroup.mk' A) ⁻¹' roots (G ⧸ A) m ⊆ roots G n := by
    intro x hx
    have hx' : ((QuotientGroup.mk' A) x)^m=1 := hx
    have gx : x^m∈A := (QuotientGroup.eq_one_iff _).mp
      (show (QuotientGroup.mk' A) (x^m)=1 by rw [map_pow,hx'])
    have dPow : (x^m)^d=1 := congrArg Subtype.val (droot ⟨x^m,gx⟩)
    change x^n=1
    rw [← muldm,mul_comm d m,pow_mul,dPow]
  have big : Nat.card A * (roots (G ⧸ A) m).ncard ≤ n := by
    rw [← quotient_preimage_card A,← hr]
    exact Set.ncard_le_ncard incl
  have L := low m hm mdvd
  have eqA : Nat.card A = d := by
    apply le_antisymm _ (Nat.le_of_dvd Nat.card_pos da)
    apply Nat.le_of_mul_le_mul_right (c := m) _ hm
    rw [muldm]
    exact (Nat.mul_le_mul_left _ L).trans big
  have C : (roots (G ⧸ A) m).ncard=m := by
    apply le_antisymm _ L
    apply Nat.le_of_mul_le_mul_left (c := d) _ dpos
    rw [muldm]
    simpa only [← eqA] using big
  obtain ⟨H,hH⟩ := quo m hm mdvd C
  exact ⟨by rwa [eqA],H.comap (QuotientGroup.mk' A),
    by rw [card_comap_quotient,hH,eqA,muldm]⟩

#print axioms of_coprime_normal
#print axioms of_normal_in_roots

end FrobeniusSection
