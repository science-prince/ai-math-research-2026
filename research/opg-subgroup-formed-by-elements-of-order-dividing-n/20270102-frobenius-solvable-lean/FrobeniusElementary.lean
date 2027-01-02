import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card

namespace FrobeniusElementary

def roots (G : Type) [Group G] (n : ℕ) : Set G := {x | x^n = 1}

def Lower (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, 0<n → n ∣ Nat.card G → n ≤ (roots G n).ncard

def Equality (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, 0<n → n ∣ Nat.card G → (roots G n).ncard=n →
    ∃ H : Subgroup G, Nat.card H = n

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

/-- The extremal root-count theorem lifts through an elementary abelian normal section,
    assuming the classical divisibility lower bound and the conclusion in the quotient. -/
theorem lift_elementary {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {p k : ℕ} (hp : p.Prime)
    (hA : Nat.card A = p^k) (hexp : ∀ a : A, a^p=1)
    (low : Lower (G ⧸ A)) (quo : Equality (G ⧸ A)) : Equality G := by
  intro n hn hd hroot
  have hcard : Nat.card G = Nat.card A * Nat.card (G ⧸ A) := by
    rw [mul_comm, ← A.card_eq_card_quotient_mul_card_subgroup]
  rw [hcard] at hd
  have ha₀ : 0 < Nat.card A := Nat.card_pos
  by_cases hpn : p ∣ n
  · by_cases k0 : k=0
    · have hcardA1 : Nat.card A=1 := by rw [hA,k0,pow_zero]
      have cop : Nat.Coprime (Nat.card A) n := by rw [hcardA1]; simp
      have hqdiv : n ∣ Nat.card (G ⧸ A) := by rwa [hcardA1,one_mul] at hd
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
      exact ⟨H.comap (QuotientGroup.mk' A),by rw [card_comap_quotient,hH,hcardA1,one_mul]⟩
    · let d := n.gcd (Nat.card A)
      let m := n/d
      have da : d ∣ Nat.card A := Nat.gcd_dvd_right n _
      have dn : d ∣ n := Nat.gcd_dvd_left n _
      have muldm : d*m=n := by simpa [m,mul_comm] using Nat.div_mul_cancel dn
      obtain ⟨dpos,mdvd⟩ := gcd_pos_and_quotient_dvd hn hd
      have hm : 0<m := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz,mul_zero] at muldm
        omega
      have pd : p∣d := Nat.dvd_gcd hpn (by rw [hA]; exact dvd_pow_self _ k0)
      have incl : (QuotientGroup.mk' A) ⁻¹' roots (G ⧸ A) m ⊆ roots G n := by
        intro x hx
        have hx' : ((QuotientGroup.mk' A) x)^m=1 := hx
        have gx : x^m∈A := (QuotientGroup.eq_one_iff _).mp
          (show (QuotientGroup.mk' A) (x^m)=1 by rw [map_pow,hx'])
        have powp : (x^m)^p=1 := congrArg Subtype.val (hexp ⟨x^m,gx⟩)
        obtain ⟨j,hj⟩ := pd
        change x^n=1
        rw [← muldm,mul_comm d m,pow_mul,hj,pow_mul,powp,one_pow]
      have big : Nat.card A * (roots (G ⧸ A) m).ncard ≤ n := by
        rw [← quotient_preimage_card A,← hroot]
        exact Set.ncard_le_ncard incl
      have L := low m hm mdvd
      have eqA : Nat.card A = d := by
        apply le_antisymm _ (Nat.le_of_dvd ha₀ da)
        apply Nat.le_of_mul_le_mul_right (c := m) _ hm
        rw [muldm]
        exact (Nat.mul_le_mul_left _ L).trans big
      have C : (roots (G ⧸ A) m).ncard=m := by
        apply le_antisymm _ L
        apply Nat.le_of_mul_le_mul_left (c := d) _ dpos
        rw [muldm]
        simpa only [← eqA] using big
      obtain ⟨H,hH⟩ := quo m hm mdvd C
      exact ⟨H.comap (QuotientGroup.mk' A),by rw [card_comap_quotient,hH,eqA,muldm]⟩
  · have cop : Nat.Coprime (Nat.card A) n := by
      rw [hA]
      exact (hp.coprime_iff_not_dvd.mpr hpn).pow_left _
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

#print axioms lift_elementary

/-- A nontrivial finite solvable group has a nontrivial elementary-abelian normal
    subgroup, using prime torsion in its last nontrivial derived subgroup. -/
theorem exists_elementary_normal (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ∃ (A : Subgroup G) (p k : ℕ), A.Normal ∧ A≠⊥ ∧ p.Prime ∧ Nat.card A=p^k ∧
      ∀ a : A, a^p=1 := by
  classical
  let ex := Group.IsSolvable.solvable (G:=G)
  let j := Nat.find ex
  have hj : derivedSeries G j=⊥ := Nat.find_spec ex
  have jpos : 0<j := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,derivedSeries_zero] at hj
    exact top_ne_bot hj
  let k := j-1
  have hk : k+1=j := by omega
  let D := derivedSeries G k
  have dn : D.Normal := derivedSeries_normal G _
  letI : D.Normal := dn
  have hD : D≠⊥ := by
    intro hh
    have minimal := Nat.find_min' ex hh
    omega
  have cD : ⁅D,D⁆=⊥ := by
    change derivedSeries G (k+1)=⊥
    rw [hk]; exact hj
  have comm {a b : G} (ha : a∈D) (hb : b∈D) : Commute a b := by
    have e := Subgroup.commutator_mem_commutator ha hb
    rw [cD] at e
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp e)
  have hDcard : 1<Nat.card D :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot D).mpr hD)
  let p := (Nat.card D).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : Nat.card D ≠ 1)
  letI : Fact p.Prime := ⟨pp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=D) p (Nat.minFac_dvd (Nat.card D))
  let A : Subgroup G :=
    { carrier := {a | a∈D ∧ a^p=1}
      one_mem' := ⟨D.one_mem,one_pow _⟩
      mul_mem' := fun ha hb => ⟨D.mul_mem ha.1 hb.1,by
        rw [(comm ha.1 hb.1).mul_pow,ha.2,hb.2,mul_one]⟩
      inv_mem' := fun ha => ⟨D.inv_mem ha.1, by rw [inv_pow,ha.2,inv_one]⟩ }
  have An : A.Normal := ⟨fun x hx g => by
    change g*x*g⁻¹∈D ∧ (g*x*g⁻¹)^p=1
    refine ⟨dn.conj_mem x hx.1 g,?_⟩
    change (MulAut.conj g x)^p=1
    rw [← map_pow,hx.2,map_one]⟩
  have hzp : z^p=1 := by rw [← hz,pow_orderOf_eq_one]
  have hz' : (z:G)∈A := ⟨z.2, congrArg Subtype.val hzp⟩
  have Anz : A≠⊥ := by
    intro ha
    rw [ha] at hz'
    have zz : z=1 := Subtype.ext (Subgroup.mem_bot.mp hz')
    exact pp.ne_one (by rw [← hz,zz,orderOf_one])
  have hexp (a : A) : a^p=1 := Subtype.ext a.2.2
  have pg : IsPGroup p A := fun g => ⟨1,by simpa using hexp g⟩
  obtain ⟨m,hm⟩ := pg.exists_card_eq
  exact ⟨A,p,m,An,Anz,pp,hm,hexp⟩

/-- Hall's solvable case, conditional only on the classical root-count lower bound. -/
theorem solvable_of_lower
    (lower : ∀ (G : Type) [Group G] [Finite G], Lower G)
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : Equality G := by
  have H : ∀ k : ℕ, ∀ (W : Type) [Group W] [Finite W] [Group.IsSolvable W],
      Nat.card W=k → Equality W := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W _ _ _ hw
      by_cases subs : Subsingleton W
      · letI := subs
        intro n hn hd hr
        have hcardW : Nat.card W=1 := Nat.card_eq_one_iff_unique.mpr ⟨subs,⟨1⟩⟩
        have hn1 : n=1 := Nat.dvd_one.mp (hcardW ▸ hd)
        exact ⟨⊥,by rw [hn1];simp⟩
      · letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp subs
        obtain ⟨A,p,t,hN,hA,hp,hAcard,hexp⟩ := exists_elementary_normal W
        letI : A.Normal := hN
        have hA1 : 1<Nat.card A :=
          Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot A).mpr hA)
        have hlt : Nat.card (W ⧸ A)<k := by
          have HH := Nat.mul_lt_mul_of_pos_right hA1 (Nat.card_pos (α:=W ⧸ A))
          rw [one_mul,mul_comm,← A.card_eq_card_quotient_mul_card_subgroup,hw] at HH
          exact HH
        exact lift_elementary A hp hAcard hexp (lower _) (ih _ hlt _ rfl)
  exact H (Nat.card G) G rfl

theorem solvable_root_set_is_subgroup
    (lower : ∀ (G : Type) [Group G] [Finite G], Lower G)
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (hn : 0<n) (hd : n∣Nat.card G) (hr : (roots G n).ncard=n) :
    ∃ H : Subgroup G, ∀ g : G, g∈H ↔ g^n=1 := by
  obtain ⟨H,hH⟩ := solvable_of_lower lower G n hn hd hr
  have hsub : (H : Set G) ⊆ roots G n := by
    intro g hg
    change g^n=1
    rw [← hH]
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hg)
  have eq : (H : Set G)=roots G n :=
    Set.eq_of_subset_of_ncard_le hsub (by change _ ≤ Nat.card H; rw [hr,hH])
  exact ⟨H,fun g => Set.ext_iff.mp eq g⟩

#print axioms exists_elementary_normal
#print axioms solvable_of_lower
#print axioms solvable_root_set_is_subgroup

end FrobeniusElementary
