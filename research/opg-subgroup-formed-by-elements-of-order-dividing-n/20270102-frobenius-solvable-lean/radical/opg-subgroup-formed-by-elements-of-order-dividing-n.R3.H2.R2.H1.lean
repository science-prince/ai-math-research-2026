import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2
import Mathlib

/-! Solvable-normal transport. The lower-count component is adapted, only in its exported
signature, from @ordinarybob's accepted R3.H2.R1.H1 proof (Speyer's Burnside counting),
Git blob bd900c8fb20363d0126ba2123d7ee55ce95ed0a5. See the personal draft for the local receipts. -/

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
      have hm : 0 < m := by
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


end FrobeniusElementary

namespace FrobeniusSolvableNormal

open FrobeniusElementary

theorem exists_elementary_characteristic (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] :
    ∃ (A : Subgroup G) (p k : ℕ), A.Characteristic ∧ A≠⊥ ∧ p.Prime ∧ Nat.card A=p^k ∧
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
  have An : A.Characteristic := Subgroup.characteristic_iff_le_comap.mpr
    fun e x hx => by
      change e x ∈ D ∧ (e x)^p=1
      have eD : D ≤ D.comap e.toMonoidHom := Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : D.Characteristic) e
      refine ⟨eD hx.1,?_⟩
      change (e.toMonoidHom x)^p=1
      rw [← map_pow,hx.2,map_one]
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


private theorem transfer_eq {G W : Type} [Group G] [Finite G] [Group W] [Finite W]
    (e : G ≃* W) : Equality G → Equality W := by
  intro eq n hn hd hc
  let R : roots G n ≃ roots W n :=
    { toFun := fun x => ⟨e x,by
        change (e.toMonoidHom (x:G))^n=1
        have hx : (x:G)^n=1 := x.2
        rw [← map_pow,hx,map_one]⟩
      invFun := fun x => ⟨e.symm x,by
        change (e.symm.toMonoidHom (x:W))^n=1
        have hx : (x:W)^n=1 := x.2
        rw [← map_pow,hx,map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
  have hdiv : n∣Nat.card G := by rw [Nat.card_congr e.toEquiv]; exact hd
  have hcount : (roots G n).ncard=n := (Nat.card_congr R).trans hc
  obtain ⟨H,hH⟩ := eq n hn hdiv hcount
  exact ⟨e.mapSubgroup H,(H.card_mapSubgroup e).trans hH⟩

/-- The Frobenius equality property lifts through any solvable normal subgroup,
    conditional only on the general classical lower-count theorem. -/
theorem of_solvable_normal
    (lower : ∀ (G : Type) [Group G] [Finite G], Lower G)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (qeq : Equality (G ⧸ N)) : Equality G := by
  have all : ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G)
      [N.Normal] [Group.IsSolvable N], Nat.card N=k → Equality (G ⧸ N) → Equality G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W _ _ N hnormal _ hN hquot
      by_cases hb : N=⊥
      · exact transfer_eq ((QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot)
          hquot
      · letI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hb
        obtain ⟨D,p,t,Dchar,Dnz,pp,Dcard,Dexp⟩ := exists_elementary_characteristic N
        letI : D.Characteristic := Dchar
        let A := D.map N.subtype
        letI : A.Normal := inferInstanceAs (D.map N.subtype).Normal
        have A_sub : A≤N := Subgroup.map_subtype_le D
        let F := QuotientGroup.mk' A
        let Q := N.map F
        letI : Q.Normal := hnormal.map F (QuotientGroup.mk'_surjective A)
        let P := F.subgroupMap N
        have ps : Function.Surjective P := F.subgroupMap_surjective N
        letI : Group.IsSolvable Q := Group.isSolvable_of_surjective ps
        have hker : P.ker=D := by
          rw [N.ker_subgroupMap F,QuotientGroup.ker_mk']
          change (D.map N.subtype).subgroupOf N = D
          exact Subgroup.comap_map_eq_self_of_injective N.subtype_injective D
        have iCard : Nat.card Q = Nat.card (N ⧸ D) :=
          (Nat.card_congr (((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective P ps)).toEquiv)).symm
        have ho : Nat.card Q < k := by
          have hD1 := (D.one_lt_card_iff_ne_bot).mpr Dnz
          have m := Nat.mul_lt_mul_of_pos_left hD1 (Nat.card_pos (α:=N ⧸ D))
          rw [mul_one,← D.card_eq_card_quotient_mul_card_subgroup,hN,← iCard] at m
          exact m
        have Qeq : Equality ((W ⧸ A) ⧸ Q) :=
          transfer_eq (QuotientGroup.quotientQuotientEquivQuotient A N A_sub).symm hquot
        have rest := ih _ ho (W ⧸ A) Q rfl Qeq
        have ak : Nat.card A = p^t := (N.card_subtype D).trans Dcard
        have ae (z : A) : z^p=1 := by
          have zmem := z.2
          obtain ⟨x,hx,he⟩ := zmem
          apply Subtype.ext
          change (z:W)^p=1
          rw [← he,← map_pow]
          exact congrArg N.subtype (congrArg Subtype.val (Dexp ⟨x,hx⟩))
        exact lift_elementary A pp ak ae (lower _) rest
  exact all (Nat.card N) G N rfl qeq


end FrobeniusSolvableNormal

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R1.H1: hypothesis H1 of reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R3.H2.R1
-- Credit: @ordinarybob
-- Proof of Frobenius theorem (n divides |{x : G | x^n = 1}| for n | |G|) via David Speyer's
-- Burnside counting method.

namespace FrobeniusCount

open Finset

private structure CardSubset (H : Type*) (d : ℕ) where
  val : Finset H
  card_eq : val.card = d

private lemma CardSubset.ext {H : Type*} {d : ℕ} {a b : CardSubset H d} (h : a.val = b.val) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private def cardSubsetEquiv (H : Type*) (d : ℕ) :
    CardSubset H d ≃ { s : Finset H // s.card = d } where
  toFun s := ⟨s.val, s.card_eq⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instFintypeCardSubset {H : Type*} [Fintype H] {d : ℕ} :
    Fintype (CardSubset H d) :=
  Fintype.ofEquiv _ (cardSubsetEquiv H d).symm

private local instance instDecidableEqCardSubset {H : Type*} [DecidableEq H] {d : ℕ} :
    DecidableEq (CardSubset H d) :=
  (cardSubsetEquiv H d).decidableEq

private local instance instMulActionCardSubset {H : Type*} [Group H] [DecidableEq H] {d : ℕ} :
    MulAction H (CardSubset H d) where
  smul h s := ⟨s.val.image (h * ·), by
    rw [Finset.card_image_of_injective _ (mul_right_injective h)]
    exact s.card_eq⟩
  one_smul s := by
    apply CardSubset.ext
    change s.val.image ((1 : H) * ·) = s.val
    ext x
    simp
  mul_smul a b s := by
    apply CardSubset.ext
    change s.val.image ((a * b) * ·) = (s.val.image (b * ·)).image (a * ·)
    rw [Finset.image_image]
    congr 1
    funext y
    exact mul_assoc a b y

private lemma card_fixedBy_cardSubset {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (d : ℕ) (h : H) :
    Fintype.card (MulAction.fixedBy (CardSubset H d) h) =
      if orderOf h ∣ d then (Fintype.card H / orderOf h).choose (d / orderOf h) else 0 := by
  classical
  let K : Subgroup H := Subgroup.zpowers h
  let Q := MulAction.orbitRel.Quotient K H
  let q : H → Q := Quotient.mk (MulAction.orbitRel K H)
  have hK_card : Fintype.card K = orderOf h := Fintype.card_zpowers
  have hk_pos : 0 < orderOf h := orderOf_pos h
  have hq_smul : ∀ (a : K) (x : H), q ((a : H) * x) = q x := by
    intro a x
    exact Quotient.sound ⟨a, rfl⟩
  have hq_h : ∀ x : H, q (h * x) = q x := fun x =>
    hq_smul ⟨h, Subgroup.mem_zpowers h⟩ x
  have hq_fiber : ∀ c : Q, (Finset.univ.filter (fun x : H => q x = c)).card = orderOf h := by
    intro c
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c
    rw [← hK_card]
    symm
    refine Finset.card_bij (fun (a : K) _ => (a : H) * x₀) ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hq_smul a x₀
    · intro a _ b _ hab
      exact Subtype.ext (mul_right_cancel hab)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨a, ha⟩ := Quotient.exact hy
      exact ⟨a, Finset.mem_univ a, ha⟩
  have hQ_mul : Fintype.card Q * orderOf h = Fintype.card H := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := (Finset.univ : Finset H)) (t := (Finset.univ : Finset Q))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, hq_fiber, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm
  have hQ_card : Fintype.card Q = Fintype.card H / orderOf h :=
    Nat.eq_div_of_mul_eq_left hk_pos.ne' hQ_mul
  let pull : Finset Q → Finset H := fun t => Finset.univ.filter (fun x : H => q x ∈ t)
  have hpull_card : ∀ t : Finset Q, (pull t).card = t.card * orderOf h := by
    intro t
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := q) (s := pull t) (t := t)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hsum]
    have hfib : ∀ c ∈ t, (Finset.filter (fun x => q x = c) (pull t)).card = orderOf h := by
      intro c hc
      rw [← hq_fiber c]
      congr 1
      ext x
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1; exact h1.2
      · intro h1; exact ⟨h1 ▸ hc, h1⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpull_fixed : ∀ t : Finset Q, (pull t).image (h * ·) = pull t := by
    intro t
    ext y
    simp only [Finset.mem_image, pull, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hq_h]
    · intro hy
      refine ⟨h⁻¹ * y, ?_, mul_inv_cancel_left h y⟩
      have hq_inv : q (h⁻¹ * y) = q y := by
        simpa [mul_inv_cancel_left] using (hq_h (h⁻¹ * y)).symm
      rwa [hq_inv]
  have hfixed_iff : ∀ s : Finset H, s.image (h * ·) = s →
      ∀ x y : H, q x = q y → (x ∈ s ↔ y ∈ s) := by
    intro s hs
    have hstep : ∀ x : H, x ∈ s ↔ h * x ∈ s := by
      intro x
      constructor
      · intro hx
        rw [← hs]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · intro hx
        rw [← hs] at hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
        rwa [mul_right_injective h hyx] at hy
    have hstep_inv : ∀ x : H, x ∈ s ↔ h⁻¹ * x ∈ s := by
      intro x
      simpa [mul_inv_cancel_left] using (hstep (h⁻¹ * x)).symm
    have hpow : ∀ n : ℕ, ∀ x : H, x ∈ s ↔ h ^ n * x ∈ s := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', mul_assoc, ← hstep, ih]
    have hzpow : ∀ m : ℤ, ∀ x : H, x ∈ s ↔ h ^ m * x ∈ s := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have hadd : h ^ ((n : ℤ) + 1) = h * h ^ (n : ℤ) := by
          rw [add_comm, zpow_add, zpow_one]
        rw [hadd, mul_assoc, ← hstep, ih]
      | pred n ih =>
        intro x
        have hsub : h ^ (- (n : ℤ) - 1) = h⁻¹ * h ^ (- (n : ℤ)) := by
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add, zpow_neg_one]
        rw [hsub, mul_assoc, ← hstep_inv, ih]
    intro x y hxy
    obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exact hxy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (hzpow m y).symm
  have hpull_image : ∀ s : Finset H, s.image (h * ·) = s → pull (s.image q) = s := by
    intro s hs
    ext x
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (hfixed_iff s hs y x hyx).mp hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hpull_inj : Function.Injective pull := by
    intro t₁ t₂ h12
    ext c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx := Finset.ext_iff.mp h12 x
    simpa only [pull, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  split_ifs with hdvd
  · let P := (Finset.univ : Finset Q).powersetCard (d / orderOf h)
    have hcard_P : Fintype.card P = (Fintype.card Q).choose (d / orderOf h) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
    rw [← hQ_card, ← hcard_P]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun s =>
          ⟨s.1.val.image q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
        invFun := fun t =>
          ⟨⟨pull t.1, by
            rw [hpull_card, (Finset.mem_powersetCard.mp t.2).2, Nat.div_mul_cancel hdvd]⟩,
            by
              rw [MulAction.mem_fixedBy]
              apply CardSubset.ext
              exact hpull_fixed t.1⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply CardSubset.ext
          have hs : s.1.val.image (h * ·) = s.1.val := by
            have hf := MulAction.mem_fixedBy.mp s.2
            exact congrArg CardSubset.val hf
          exact hpull_image s.1.val hs
        right_inv := fun t => by
          apply Subtype.ext
          apply hpull_inj
          exact hpull_image (pull t.1) (hpull_fixed t.1) }
    have hs : s.1.val.image (h * ·) = s.1.val := congrArg CardSubset.val (MulAction.mem_fixedBy.mp s.2)
    have hEq : (s.1.val.image q).card * orderOf h = d := by
      rw [← hpull_card, hpull_image s.1.val hs, s.1.card_eq]
    exact Nat.eq_div_of_mul_eq_left hk_pos.ne' hEq
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun s => ?_⟩
    have hs : s.1.val.image (h * ·) = s.1.val :=
      congrArg CardSubset.val (MulAction.mem_fixedBy.mp s.2)
    have hEq : (s.1.val.image q).card * orderOf h = d := by
      rw [← hpull_card, hpull_image s.1.val hs, s.1.card_eq]
    exact hdvd ⟨(s.1.val.image q).card, by linarith⟩

private lemma burnside_powersetCard (H : Type*) [Group H] [Fintype H] [DecidableEq H] (d : ℕ) :
    Fintype.card H ∣
      ∑ h : H, if orderOf h ∣ d then (Fintype.card H / orderOf h).choose (d / orderOf h) else 0 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (CardSubset H d)
  refine ⟨Fintype.card (MulAction.orbitRel.Quotient H (CardSubset H d)), ?_⟩
  rw [mul_comm, ← hburn]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact (card_fixedBy_cardSubset d h).symm

private lemma cyclic_totient_choose_dvd {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) :
    M ∣ ∑ j ∈ d.divisors, j.totient * (M / j).choose (d / j) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let H := Multiplicative (ZMod M)
  have hcardH : Fintype.card H = M := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have : IsCyclic H :=
    ⟨⟨Multiplicative.ofAdd (1 : ZMod M), fun x => ⟨((Multiplicative.toAdd x).val : ℤ), by
      change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod M)) = x
      simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, ZMod.natCast_zmod_val]
      rfl⟩⟩⟩
  have hburn := burnside_powersetCard H d
  rw [hcardH] at hburn
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdM
    exact hM.ne' hdM
  have hsum_eq :
      (∑ h : H, if orderOf h ∣ d then (M / orderOf h).choose (d / orderOf h) else 0) =
        ∑ j ∈ d.divisors, j.totient * (M / j).choose (d / j) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun h : H => orderOf h) (t := d.divisors)
      (fun h hh => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hh).2, hd0⟩)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_dvd_d : j ∣ d := (Nat.mem_divisors.mp hj).1
    have hj_dvd_H : j ∣ Fintype.card H := by
      rw [hcardH]
      exact hj_dvd_d.trans hdM
    have hfilt_eq :
        Finset.filter (fun h : H => orderOf h = j) (Finset.filter (fun h : H => orderOf h ∣ d) Finset.univ) =
          Finset.filter (fun h : H => orderOf h = j) Finset.univ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨h1 ▸ hj_dvd_d, h1⟩⟩
    rw [hfilt_eq]
    have hconst : ∀ h ∈ Finset.filter (fun h : H => orderOf h = j) Finset.univ,
        (M / orderOf h).choose (d / orderOf h) = (M / j).choose (d / j) := by
      intro h hh
      rw [(Finset.mem_filter.mp hh).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    exact IsCyclic.card_orderOf_eq_totient hj_dvd_H
  rwa [hsum_eq] at hburn

private lemma exists_int_coeff_upto {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (hmn : m ∣ N) :
    ∀ B : ℕ, ∃ c : ℕ → ℤ, ∀ k ∈ m.divisors, m / k ≤ B →
      ∑ d ∈ m.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) = (N / m : ℤ) := by
  intro B
  induction B with
  | zero =>
    refine ⟨fun _ => 0, fun k hk hle => ?_⟩
    have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm hm
    have hk_le : k ≤ m := Nat.le_of_dvd hm hkm
    have h1 : 1 ≤ m / k := Nat.div_pos hk_le hk_pos
    omega
  | succ B ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hB : B + 1 ∣ m
    · let k₀ := m / (B + 1)
      have hk₀_mul : k₀ * (B + 1) = m := Nat.div_mul_cancel hB
      have hk₀_dvd_m : k₀ ∣ m := ⟨B + 1, hk₀_mul.symm⟩
      have hk₀_pos : 0 < k₀ := Nat.pos_of_dvd_of_pos hk₀_dvd_m hm
      have hk₀_mem : k₀ ∈ m.divisors := Nat.mem_divisors.mpr ⟨hk₀_dvd_m, hm.ne'⟩
      have hmk₀ : m / k₀ = B + 1 := by
        rw [← hk₀_mul, Nat.mul_div_cancel_left (B + 1) hk₀_pos]
      have hk₀_dvd_N : k₀ ∣ N := hk₀_dvd_m.trans hmn
      have hNk₀_pos : 0 < N / k₀ := Nat.div_pos (Nat.le_of_dvd hN hk₀_dvd_N) hk₀_pos
      let D := (m.divisors.filter (k₀ ∣ ·)).erase k₀
      let S : ℤ := ∑ d ∈ D, c d * ((N / k₀).choose (d / k₀) : ℤ)
      let J := (m / k₀).divisors.erase 1
      have hdouble_dvd :
          ((N / k₀ : ℕ) : ℤ) ∣
            ∑ d ∈ D, ∑ j ∈ (d / k₀).divisors,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
        refine Finset.dvd_sum fun d hd => ?_
        have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
        have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
        have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
        have hd'_dvd_Nk₀ : d / k₀ ∣ N / k₀ := by
          have hd_dvd_N : d ∣ N := hd_dvd_m.trans hmn
          have hmul : k₀ * (d / k₀) ∣ k₀ * (N / k₀) := by
            rwa [Nat.mul_div_cancel' hk₀_dvd_d, Nat.mul_div_cancel' hk₀_dvd_N]
          exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
        have hcyc : ((N / k₀ : ℕ) : ℤ) ∣
            ∑ j ∈ (d / k₀).divisors, (j.totient : ℤ) * (((N / k₀) / j).choose ((d / k₀) / j) : ℤ) := by
          have hnat := cyclic_totient_choose_dvd hNk₀_pos hd'_dvd_Nk₀
          exact_mod_cast hnat
        have hmul_dvd := dvd_mul_of_dvd_right hcyc (c d)
        rw [Finset.mul_sum] at hmul_dvd
        have hsum_rew :
            (∑ j ∈ (d / k₀).divisors,
                c d * ((j.totient : ℤ) * (((N / k₀) / j).choose ((d / k₀) / j) : ℤ))) =
              ∑ j ∈ (d / k₀).divisors,
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_assoc]
        rwa [← hsum_rew]
      have hsplit :
          (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
            S + ∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
        have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
        have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
        have hd'_ne0 : d / k₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd_pos hk₀_dvd_d) hk₀_pos).ne'
        have h1_mem : 1 ∈ (d / k₀).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hd'_ne0⟩
        rw [← Finset.add_sum_erase _ _ h1_mem]
        simp
      have hT_eq :
          (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
              c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
            ((N / k₀ : ℕ) : ℤ) - (N / m : ℤ) := by
        have hrewrite :
            (∑ d ∈ D, ∑ j ∈ (d / k₀).divisors.erase 1,
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
              ∑ d ∈ D, ∑ j ∈ J,
                if k₀ * j ∣ d then
                  c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)
                else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_filt : d ∈ m.divisors.filter (k₀ ∣ ·) := Finset.mem_of_mem_erase hd
          have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd_filt).1).1
          have hk₀_dvd_d : k₀ ∣ d := (Finset.mem_filter.mp hd_filt).2
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
          have hd'_ne0 : d / k₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd_pos hk₀_dvd_d) hk₀_pos).ne'
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [J, Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
          constructor
          · rintro ⟨hj1, hjd, _⟩
            have hjd_mul : k₀ * j ∣ d := by
              rw [← Nat.mul_div_cancel' hk₀_dvd_d]
              exact mul_dvd_mul_left k₀ hjd
            have hjm : j ∣ m / k₀ := by
              have hmul : k₀ * j ∣ k₀ * (m / k₀) := by
                rw [Nat.mul_div_cancel' hk₀_dvd_m]
                exact hjd_mul.trans hd_dvd_m
              exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
            exact ⟨⟨hj1, hjm, by rw [hmk₀]; exact Nat.succ_ne_zero B⟩, hjd_mul⟩
          · rintro ⟨⟨hj1, _, _⟩, hkj_dvd_d⟩
            have hjd : j ∣ d / k₀ := by
              have hmul : k₀ * j ∣ k₀ * (d / k₀) := by
                rwa [Nat.mul_div_cancel' hk₀_dvd_d]
              exact (mul_dvd_mul_iff_left hk₀_pos.ne').mp hmul
            exact ⟨hj1, hjd, hd'_ne0⟩
        rw [hrewrite, Finset.sum_comm]
        have hinner : ∀ j ∈ J,
            (∑ d ∈ D, if k₀ * j ∣ d then
                c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) else 0) =
              (j.totient : ℤ) * (N / m : ℤ) := by
          intro j hj
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj_dvd_mk₀ : j ∣ m / k₀ := (Nat.mem_divisors.mp (Finset.mem_erase.mp hj).2).1
          have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hj_dvd_mk₀ (by rw [hmk₀]; exact Nat.succ_pos B)
          have hkj_dvd_m : k₀ * j ∣ m := by
            rw [← Nat.mul_div_cancel' hk₀_dvd_m]
            exact mul_dvd_mul_left k₀ hj_dvd_mk₀
          have hkj_mem : k₀ * j ∈ m.divisors := Nat.mem_divisors.mpr ⟨hkj_dvd_m, hm.ne'⟩
          have hkj_le : m / (k₀ * j) ≤ B := by
            rw [← Nat.div_div_eq_div_mul, hmk₀]
            have hlt : (B + 1) / j < B + 1 := Nat.div_lt_self (Nat.succ_pos B) (by omega)
            omega
          rw [← Finset.sum_filter]
          have hD_filt : D.filter (k₀ * j ∣ ·) = m.divisors.filter (k₀ * j ∣ ·) := by
            ext d
            simp only [D, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hd_m, _⟩, hkj_d⟩
              exact ⟨hd_m, hkj_d⟩
            · rintro ⟨hd_m, hkj_d⟩
              have hk₀_d : k₀ ∣ d := (dvd_mul_right k₀ j).trans hkj_d
              have hd_ne : d ≠ k₀ := by
                intro heq
                rw [heq] at hkj_d
                have : j ∣ 1 := (mul_dvd_mul_iff_left hk₀_pos.ne').mp (by simpa using hkj_d)
                exact hj1 (Nat.dvd_one.mp this)
              exact ⟨⟨hd_ne, hd_m, hk₀_d⟩, hkj_d⟩
          rw [hD_filt]
          have hpull_tot :
              (∑ d ∈ m.divisors.filter (k₀ * j ∣ ·),
                  c d * (j.totient : ℤ) * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ)) =
                (j.totient : ℤ) *
                  ∑ d ∈ m.divisors.filter (k₀ * j ∣ ·),
                    c d * ((N / (k₀ * j)).choose (d / (k₀ * j)) : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          rw [hpull_tot, hc (k₀ * j) hkj_mem hkj_le]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        have h1_mem_mk₀ : 1 ∈ (m / k₀).divisors :=
          Nat.mem_divisors.mpr ⟨one_dvd _, by rw [hmk₀]; exact Nat.succ_ne_zero B⟩
        have htot_nat : 1 + ∑ j ∈ J, j.totient = m / k₀ := by
          have hst := Nat.sum_totient (m / k₀)
          rw [← Finset.add_sum_erase _ _ h1_mem_mk₀] at hst
          simpa [J, Nat.totient_one] using hst
        have htot_int : (∑ j ∈ J, (j.totient : ℤ)) = ((m / k₀ : ℕ) : ℤ) - 1 := by
          have hcast : (1 : ℤ) + ∑ j ∈ J, (j.totient : ℤ) = ((m / k₀ : ℕ) : ℤ) := by
            exact_mod_cast htot_nat
          linarith
        have hprod_nat : (m / k₀) * (N / m) = N / k₀ := by
          apply Nat.eq_of_mul_eq_mul_left hk₀_pos
          calc
            k₀ * ((m / k₀) * (N / m)) = (k₀ * (m / k₀)) * (N / m) := by ring
            _ = m * (N / m) := by rw [Nat.mul_div_cancel' hk₀_dvd_m]
            _ = N := Nat.mul_div_cancel' hmn
            _ = k₀ * (N / k₀) := (Nat.mul_div_cancel' hk₀_dvd_N).symm
        have hprod_int : ((m / k₀ : ℕ) : ℤ) * (N / m : ℤ) = ((N / k₀ : ℕ) : ℤ) := by
          exact_mod_cast hprod_nat
        rw [htot_int]
        linarith
      rw [hsplit, hT_eq] at hdouble_dvd
      have hdvd_diff : ((N / k₀ : ℕ) : ℤ) ∣ (N / m : ℤ) - S := by
        have hsub := dvd_sub (dvd_refl ((N / k₀ : ℕ) : ℤ)) hdouble_dvd
        have heq : ((N / k₀ : ℕ) : ℤ) - (S + (((N / k₀ : ℕ) : ℤ) - (N / m : ℤ))) = (N / m : ℤ) - S := by
          ring
        rwa [heq] at hsub
      obtain ⟨v, hv⟩ := hdvd_diff
      let c' : ℕ → ℤ := fun d => if d = k₀ then v else c d
      refine ⟨c', fun k hk hle => ?_⟩
      by_cases hleB : m / k ≤ B
      · have hk_dvd_m : k ∣ m := (Nat.mem_divisors.mp hk).1
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd_m hm
        have hk₀_not_mem : ∀ d ∈ m.divisors.filter (k ∣ ·), d ≠ k₀ := by
          intro d hd heq
          subst heq
          have hk_dvd_k₀ : k ∣ k₀ := (Finset.mem_filter.mp hd).2
          have hk_le_k₀ : k ≤ k₀ := Nat.le_of_dvd hk₀_pos hk_dvd_k₀
          have hdiv_le : m / k₀ ≤ m / k := Nat.div_le_div_left hk_le_k₀ hk_pos
          omega
        have hsame :
            (∑ d ∈ m.divisors.filter (k ∣ ·), c' d * ((N / k).choose (d / k) : ℤ)) =
              ∑ d ∈ m.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          simp [c', hk₀_not_mem d hd]
        rw [hsame]
        exact hc k hk hleB
      · have hmk_eq : m / k = B + 1 := by omega
        have hk_dvd_m : k ∣ m := (Nat.mem_divisors.mp hk).1
        have hk_eq : k = k₀ := by
          have h1 : k * (B + 1) = m := by rw [← hmk_eq, Nat.mul_div_cancel' hk_dvd_m]
          have h2 : k * (B + 1) = k₀ * (B + 1) := h1.trans hk₀_mul.symm
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos B) h2
        subst hk_eq
        have hk₀_in_filt : k₀ ∈ m.divisors.filter (k₀ ∣ ·) :=
          Finset.mem_filter.mpr ⟨hk₀_mem, dvd_refl k₀⟩
        rw [← Finset.add_sum_erase _ _ hk₀_in_filt]
        have hhead : c' k₀ * ((N / k₀).choose (k₀ / k₀) : ℤ) = (N / m : ℤ) - S := by
          simp only [c', if_true, Nat.div_self hk₀_pos, Nat.choose_one_right]
          linarith
        have htail :
            (∑ d ∈ D, c' d * ((N / k₀).choose (d / k₀) : ℤ)) = S := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : d ≠ k₀ := (Finset.mem_erase.mp hd).1
          simp [c', hne]
        change c' k₀ * ((N / k₀).choose (k₀ / k₀) : ℤ) +
          (∑ d ∈ D, c' d * ((N / k₀).choose (d / k₀) : ℤ)) = (N / m : ℤ)
        rw [hhead, htail]
        ring
    · refine ⟨c, fun k hk hle => ?_⟩
      have hlt : m / k ≤ B := by
        by_contra hnot
        have hmk : m / k = B + 1 := by omega
        have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1
        exact hB ⟨k, by rw [← hmk, Nat.div_mul_cancel hkm]⟩
      exact hc k hk hlt

private lemma frobenius_dvd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 0 < n) (hd : n ∣ Fintype.card G) :
    n ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card := by
  let N := Fintype.card G
  have hN : 0 < N := Fintype.card_pos
  obtain ⟨c, hc⟩ := exists_int_coeff_upto hN hn hd n
  have hc' : ∀ k ∈ n.divisors,
      ∑ d ∈ n.divisors.filter (k ∣ ·), c d * ((N / k).choose (d / k) : ℤ) = (N / n : ℤ) :=
    fun k hk => hc k hk (Nat.div_le_self n k)
  have hN_dvd_double :
      (N : ℤ) ∣
        ∑ d ∈ n.divisors, ∑ g : G,
          if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
    refine Finset.dvd_sum fun d _ => ?_
    have hburn_int : (N : ℤ) ∣
        ∑ g : G, if orderOf g ∣ d then ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
      have hnat := burnside_powersetCard G d
      have hcast : (N : ℤ) ∣
          ((∑ g : G, if orderOf g ∣ d then (N / orderOf g).choose (d / orderOf g) else 0 : ℕ) : ℤ) :=
        Int.ofNat_dvd.mpr hnat
      simpa [Nat.cast_sum] using hcast
    have hmul := dvd_mul_of_dvd_right hburn_int (c d)
    rw [Finset.mul_sum] at hmul
    have hsum_rew :
        (∑ g : G, c d * (if orderOf g ∣ d then ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0)) =
          ∑ g : G, if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    rwa [← hsum_rew]
  rw [Finset.sum_comm] at hN_dvd_double
  have hinner_eq : ∀ g : G,
      (∑ d ∈ n.divisors,
          if orderOf g ∣ d then c d * ((N / orderOf g).choose (d / orderOf g) : ℤ) else 0) =
        if g ^ n = 1 then (N / n : ℤ) else 0 := by
    intro g
    rw [← Finset.sum_filter]
    by_cases hgn : g ^ n = 1
    · rw [if_pos hgn]
      have hord : orderOf g ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hgn
      exact hc' (orderOf g) (Nat.mem_divisors.mpr ⟨hord, hn.ne'⟩)
    · rw [if_neg hgn]
      have hnot : ¬ orderOf g ∣ n := fun h => hgn (orderOf_dvd_iff_pow_eq_one.mp h)
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      have hd_dvd_n : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hord_dvd_d : orderOf g ∣ d := (Finset.mem_filter.mp hd).2
      exact hnot (hord_dvd_d.trans hd_dvd_n)
  rw [Finset.sum_congr rfl fun g _ => hinner_eq g] at hN_dvd_double
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hN_dvd_double
  have hnat_dvd : N ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) := by
    have hcast : (N : ℤ) ∣ (((Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) : ℕ) : ℤ) := by
      simpa [Nat.cast_mul] using hN_dvd_double
    exact Int.ofNat_dvd.mp hcast
  have hNn_pos : 0 < N / n := Nat.div_pos (Nat.le_of_dvd hN hd) hn
  have hdN : n ∣ N := hd
  have hnat_dvd' : n * (N / n) ∣ (Finset.univ.filter (fun g : G => g ^ n = 1)).card * (N / n) := by
    rwa [Nat.mul_div_cancel' hdN]
  exact (mul_dvd_mul_iff_right hNn_pos.ne').mp hnat_dvd'

end FrobeniusCount

namespace FrobeniusStockBridge

theorem lower (G : Type) [Group G] [Finite G] : FrobeniusElementary.Lower G := by
  intro n hn hd
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hd
  have hdvd := FrobeniusCount.frobenius_dvd (G := G) n hn hd
  have hpos : 0 < (Finset.univ.filter (fun g : G => g ^ n = 1)).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow n⟩⟩
  have hle : n ≤ (Finset.univ.filter (fun g : G => g ^ n = 1)).card :=
    Nat.le_of_dvd hpos hdvd
  rw [← Set.ncard_coe_finset] at hle
  have hset : ((Finset.univ.filter (fun g : G => g ^ n = 1) : Finset G) : Set G) =
      {x : G | x ^ n = 1} := by
    ext x
    simp
  rwa [hset] at hle

end FrobeniusStockBridge

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2.H1 := by
  intro G _ _ N _ _ quotientCase
  exact FrobeniusSolvableNormal.of_solvable_normal FrobeniusStockBridge.lower N quotientCase
